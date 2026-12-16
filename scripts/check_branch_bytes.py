#!/usr/bin/env python3
"""Exercise emitted literal and runtime branches with an independent byte interpreter."""

import subprocess
from collections import Counter
from io import BytesIO
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZERO_WORD = bytes(32)
MAX_WORD = b"\xff" * 32


def jump_targets(code: bytes) -> set[int]:
    """Skip PUSH data, which can itself contain the JUMPDEST byte."""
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


def execute(code: bytes, targets: set[int], calldata: bytes) -> tuple[bytes, int, int]:
    pc = gas = jumps = 0
    stack = []
    memory = b""
    for _ in range(16):
        if len(stack) > 1024:
            raise ValueError("stack overflow")
        op = code[pc]
        pc += 1
        if op == 0x5F:  # PUSH0
            stack.append(0)
            gas += 2
        elif op == 0x60:  # PUSH1
            stack.append(code[pc])
            pc += 1
            gas += 3
        elif op == 0x35:  # CALLDATALOAD
            offset = stack.pop()
            stack.append(int.from_bytes(calldata[offset : offset + 32].ljust(32, b"\0"), "big"))
            gas += 3
        elif op == 0x52:  # MSTORE
            if stack.pop() != 0 or memory:
                raise ValueError("expected one store at offset zero")
            memory = stack.pop().to_bytes(32, "big")
            gas += 6  # Includes expansion to one word.
        elif op in (0x56, 0x57):  # JUMP, JUMPI
            target = stack.pop()
            gas += 8 if op == 0x56 else 10
            if op == 0x56 or stack.pop():
                if target not in targets:
                    raise ValueError(f"invalid jump to {target}")
                jumps += 1
                pc = target
        elif op == 0x5B:  # JUMPDEST
            gas += 1
        elif op == 0xF3:  # RETURN
            if (stack.pop(), stack.pop(), len(memory)) != (0, 32, 32) or stack:
                raise ValueError("expected a one-word return at offset zero")
            return memory, gas, jumps
        else:
            raise ValueError(f"unexpected opcode {op:#x}")
    raise ValueError("exceeded 16 steps")


def record(records: BytesIO, size: int) -> tuple[bytes, int, int]:
    length, gas0, gas1 = records.read(3)
    code = records.read(length)
    if length != size or len(code) != length:
        raise ValueError(f"expected {size} bytes, declared {length}, read {len(code)}")
    return code, gas0, gas1


def check(records: BytesIO) -> None:
    counts = Counter()
    jumps = 0
    for lo in range(256):
        for hi in range(256):
            for objective, size in (("bytes", 20), ("gas", 22)):
                try:
                    code, gas0, gas1 = record(records, 8 if lo == hi else size)
                    targets = jump_targets(code)
                    for word, expected, bound in ((ZERO_WORD, lo, gas0), (MAX_WORD, hi, gas1)):
                        result, gas, taken = execute(code, targets, word)
                        if result != expected.to_bytes(32, "big") or gas != bound:
                            raise ValueError(
                                f"got {int.from_bytes(result, 'big')} at gas {gas}, "
                                f"expected {expected} at gas {bound}"
                            )
                        counts[len(code), gas] += 1
                        jumps += taken
                except (ValueError, IndexError) as error:
                    raise ValueError(f"pair ({lo}, {hi}), objective {objective}") from error
    for (length, gas), count in sorted(counts.items()):
        print(f"{length:2} bytes  gas {gas:2}  {count:6} runs")
    print(f"{256**2} pairs, 2 objectives, {sum(counts.values())} runs, {jumps} valid taken jumps")


def check_runtime(records: BytesIO) -> None:
    words = (ZERO_WORD, MAX_WORD, bytes(range(32))) + tuple(
        n.to_bytes(32, "big") for n in (1, 7, 263, 1 << 255)
    )
    runs = jumps = 0
    for lo, hi in ((32, 64), (64, 32), (32, 32), (64, 64)):
        for objective, size, destinations in (("bytes", 22, {11, 15}), ("gas", 24, {14})):
            code, gas0, gas1 = record(records, 9 if lo == hi else size)
            targets = jump_targets(code)
            if targets != (set() if lo == hi else destinations):
                raise ValueError(f"unexpected JUMPDEST offsets {targets}")
            for flag, x, y in product(words, repeat=3):
                offset, bound = (lo, gas0) if flag == ZERO_WORD else (hi, gas1)
                expected = x if offset == 32 else y
                result, gas, taken = execute(code, targets, flag + x + y)
                if result != expected or gas != bound:
                    raise ValueError(
                        f"runtime ({lo}, {hi}), {objective}, calldata {(flag + x + y).hex()} "
                        f"gave {result.hex()} at gas {gas}, expected {expected.hex()} at {bound}"
                    )
                runs += 1
                jumps += taken
            # A swap and a fold to x must both fail the (32, 64) contract
            # even when the two operands agree in the low byte.
            if (lo, hi) in ((64, 32), (32, 32)):
                x, y = (n.to_bytes(32, "big") for n in (7, 263))
                if execute(code, targets, MAX_WORD + x + y)[0] == y:
                    raise ValueError("undetected misroute or fold on distinct words")
    print(f"4 runtime routes, 2 objectives, {runs} runs, {jumps} valid taken jumps")


if __name__ == "__main__":
    for mode, sweep in (("bytes", check), ("runtime", check_runtime)):
        data = subprocess.check_output(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/prototype_audit.lean", mode],
            cwd=ROOT,
        )
        stream = BytesIO(data)
        sweep(stream)
        if stream.read(1):
            raise ValueError(f"trailing data after final {mode} record")
