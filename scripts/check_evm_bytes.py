#!/usr/bin/env python3
"""Run the Sharing and Storage encodings in an independent byte interpreter."""

import json
import random
import subprocess
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent
MOD = 1 << 256


class Result(NamedTuple):
    word: int
    storage: dict[int, int]
    accesses: list[tuple[str, int, int]]
    peak: int
    gas: int


def jump_targets(code: bytes) -> set[int]:
    """Scan instruction boundaries, skipping immediate data."""
    targets = set()
    pc = 0
    while pc < len(code):
        op = code[pc]
        if op == 0x5B:
            targets.add(pc)
        pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    if pc != len(code):
        raise ValueError("truncated PUSH")
    return targets


def execute(code: bytes, args: tuple[int, ...], initial: dict[int, int]) -> Result:
    targets = jump_targets(code)
    calldata = b"".join(x.to_bytes(32, "big") for x in args)
    storage = initial.copy()
    accesses = []
    pc = peak = gas = 0
    stack = []
    memory = None
    # Every path in these examples is acyclic.
    for _ in range(len(code)):
        op = code[pc]
        pc += 1
        if op == 0x5F:  # PUSH0
            stack.append(0)
            gas += 2
        elif 0x60 <= op <= 0x7F:  # PUSH1 .. PUSH32
            width = op - 0x5F
            stack.append(int.from_bytes(code[pc : pc + width], "big"))
            pc += width
            gas += 3
        elif op == 0x01:  # ADD
            stack.append((stack.pop() + stack.pop()) % MOD)
            gas += 3
        elif op == 0x02:  # MUL
            stack.append((stack.pop() * stack.pop()) % MOD)
            gas += 5
        elif op == 0x15:  # ISZERO
            stack.append(int(stack.pop() == 0))
            gas += 3
        elif op == 0x35:  # CALLDATALOAD
            offset = stack.pop()
            stack.append(int.from_bytes(calldata[offset : offset + 32].ljust(32, b"\0"), "big"))
            gas += 3
        elif op == 0x52:  # MSTORE
            if stack.pop() != 0 or memory is not None:
                raise ValueError("expected one store at offset zero")
            memory = stack.pop()
            gas += 6  # Includes expansion to one word.
        elif op == 0x54:  # SLOAD
            key = stack.pop()
            stack.append(storage.get(key, 0))
            accesses.append(("read", key, stack[-1]))
            gas += 2100  # Fixed charges in the compiler's machine model.
        elif op == 0x55:  # SSTORE
            key = stack.pop()
            storage[key] = stack.pop()
            accesses.append(("write", key, storage[key]))
            gas += 22100
        elif op in (0x56, 0x57):  # JUMP, JUMPI
            target = stack.pop()
            gas += 8 if op == 0x56 else 10
            if op == 0x56 or stack.pop():
                if target not in targets:
                    raise ValueError(f"invalid jump to {target}")
                pc = target
        elif op == 0x5B:  # JUMPDEST
            gas += 1
        elif 0x80 <= op <= 0x8F:  # DUP1 .. DUP16
            stack.append(stack[-(op - 0x7F)])
            gas += 3
        elif 0x90 <= op <= 0x9F:  # SWAP1 .. SWAP16
            i = -(op - 0x90 + 2)
            stack[-1], stack[i] = stack[i], stack[-1]
            gas += 3
        elif op == 0xF3:  # RETURN
            if (stack.pop(), stack.pop()) != (0, 32) or stack or memory is None:
                raise ValueError("expected a one-word return at offset zero")
            return Result(memory, storage, accesses, peak, gas)
        else:
            raise ValueError(f"unexpected opcode {op:#x}")
        peak = max(peak, len(stack))
    raise ValueError("exceeded acyclic step bound")


def check_sharing(programs: list[bytes]) -> None:
    rng = random.Random(56)
    words = [0, 1, 41, MOD - 1, MOD - 2, MOD // 2, 2**128, 2**64 - 1]
    words.extend(rng.randrange(MOD) for _ in range(1024 - len(words)))
    flags = (0, 1, 2**255, MOD - 1)
    metrics = [(3, 86, 89), (4, 86, 89), (3, 98, 90), (4, 98, 90)]
    for index, code in enumerate(programs):
        peak, gas0, gas1 = metrics[index]
        for x in words:
            h = (x * x + x + 17) % MOD
            for flag in flags:
                answer = ((h * 7 if flag else h + 9) * (2**56 + 1) + 6) % MOD
                expected = Result(answer, {}, [], peak, gas1 if flag else gas0)
                got = execute(code, (x, flag), {})
                if got != expected:
                    raise ValueError(f"Sharing {len(code)} bytes, {x=}, {flag=}: {got} != {expected}")
        print(f"Sharing {len(code)} bytes, peak {peak}, gas {gas0}/{gas1}, {len(words) * len(flags)} runs")


def check_storage(programs: list[bytes]) -> None:
    rng = random.Random(12016)
    for n in range(4096):
        i, j, frame = rng.getrandbits(256), rng.getrandbits(256), rng.getrandbits(256)
        if n < 2:
            i, j = [(0, MOD - 1), (MOD - 1, 0)][n]
        if len({i, j, frame}) != 3:
            raise ValueError("test requires three distinct slots")
        st = {q: rng.randrange(MOD) for q in (i, j, frame)}
        if n < 3:
            st[i] = (0, 1, MOD - 1)[n]
        tail = [("read", j, st[j]), ("write", i, 0)]
        final = {**st, i: 0}
        results = [
            Result(st[j], final, [("write", i, 1)] + tail, 4, 46344),
            Result(st[j], final, tail, 3, 24233),
        ]
        for index, code in enumerate(programs):
            expected = results[index]
            got = execute(code, (i, j, i), st)
            if got != expected:
                raise ValueError(f"Storage {len(code)} bytes, case {n}: {got} != {expected}")
    print("Storage 23/17 bytes, peak 4/3, gas 46344/24233, 8192 runs")


def check(output: str) -> None:
    programs = []
    for line in output.splitlines():
        values = json.loads(line)
        if not isinstance(values, list) or not all(type(x) is int for x in values):
            raise ValueError("expected a list of byte values")
        programs.append(bytes(values))
    sizes = [len(code) for code in programs]
    if sizes != [70, 63, 55, 48, 23, 17]:
        raise ValueError(f"unexpected program lengths {sizes}")
    check_sharing(programs[:4])
    check_storage(programs[4:])


if __name__ == "__main__":
    check(subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/prototype_audit.lean", "bytes"],
        cwd=ROOT, text=True,
    ))
