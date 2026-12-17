#!/usr/bin/env python3
"""Check the emitted EVM bytes, including loop back-edges and storage rollback."""

import json
import random
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple, Optional

ROOT = Path(__file__).resolve().parent.parent
MOD = 1 << 256
# Pinned Ethereum.KEC vectors for address || zero, each a big-endian word.
# Unexpected mapping keys and preimages fail the check.
SLOTS = {
    0: 0xAD3228B676F7D3CD4284A5443F17F1962B36E491B30A40B2405849E597BA5FB5,
    10: 0x3E9ABACA0AAD9EDE81F4474766C846D8539F70688E1C8F521BBE1597874E3DC4,
    20: 0x9998FE8C12A1A1395171FC2449145BB1F0C273BFC80AB4EA62EB7A9CB439450C,
}
TRANSFER = 0xDDF252AD1BE2C89B69C2B068FC378DAA952BA7F163C4A11628F55A4DF523B3EF


class Result(NamedTuple):
    data: Optional[bytes]  # None means REVERT. An empty byte string is a successful void return.
    storage: dict[int, int]
    accesses: list[tuple[str, int, int]]
    peak: int
    gas: int
    logs: tuple[tuple[tuple[int, ...], bytes], ...] = ()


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


def execute(code: bytes, args: tuple[int, ...], initial: dict[int, int], *, rounds: int = 0,
            calldata: Optional[bytes] = None, caller: int = 0, callvalue: int = 0) -> Result:
    targets = jump_targets(code)
    if calldata is None:
        calldata = b"".join(x.to_bytes(32, "big") for x in args)
    storage = initial.copy()
    accesses = []
    pc = peak = gas = 0
    stack = []
    logs = []
    memory = bytearray()

    def expand(off: int, size: int) -> int:
        if size == 0 or off + size <= len(memory):
            return 0
        if off + size > 64:
            raise ValueError("unexpected access beyond the two scratch words")
        before = len(memory) // 32
        after = (off + size + 31) // 32
        memory.extend(bytes(32 * (after - before)))
        return 3 * (after - before) + after**2 // 512 - before**2 // 512

    # Each countdown traverses at most one back-edge per round.
    for _ in range(len(code) * (1 + rounds)):
        op = code[pc]
        pc += 1
        if op == 0x00:  # STOP, the scalar dispatcher's successful void return
            if stack:
                raise ValueError("expected an empty stack at STOP")
            return Result(b"", storage, accesses, peak, gas, tuple(logs))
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
        elif op == 0x03:  # SUB
            stack.append((stack.pop() - stack.pop()) % MOD)
            gas += 3
        elif op == 0x04:  # DIV
            a, b = stack.pop(), stack.pop()
            stack.append(a // b if b else 0)
            gas += 5
        elif op in (0x10, 0x14):  # LT, EQ
            a, b = stack.pop(), stack.pop()
            stack.append(int(a < b if op == 0x10 else a == b))
            gas += 3
        elif op == 0x15:  # ISZERO
            stack.append(int(stack.pop() == 0))
            gas += 3
        elif op == 0x20:  # KECCAK256
            off, size = stack.pop(), stack.pop()
            gas += 30 + 6 * ((size + 31) // 32) + expand(off, size)
            if (off, size) != (0, 64) or memory[32:] != bytes(32):
                raise ValueError("invalid mapping preimage")
            stack.append(SLOTS[int.from_bytes(memory[:32], "big")])
        elif op in (0x33, 0x34, 0x36):  # CALLER, CALLVALUE, CALLDATASIZE
            stack.append({0x33: caller, 0x34: callvalue, 0x36: len(calldata)}[op])
            gas += 2
        elif op == 0x35:  # CALLDATALOAD
            offset = stack.pop()
            stack.append(int.from_bytes(calldata[offset : offset + 32].ljust(32, b"\0"), "big"))
            gas += 3
        elif op == 0x50:  # POP
            stack.pop()
            gas += 2
        elif op == 0x52:  # MSTORE
            off = stack.pop()
            gas += 3 + expand(off, 32)
            memory[off : off + 32] = stack.pop().to_bytes(32, "big")
        elif op == 0x54:  # SLOAD
            key = stack.pop()
            stack.append(storage.get(key, 0) % MOD)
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
        elif op == 0xA3:  # LOG3
            off, size = stack.pop(), stack.pop()
            gas += 375 + 3 * 375 + size * 8 + expand(off, size)
            logs.append((tuple(stack.pop() for _ in range(3)), bytes(memory[off : off + size])))
        elif op == 0xF3:  # RETURN
            if (stack.pop(), stack.pop()) != (0, 32) or stack or len(memory) < 32:
                raise ValueError("expected a one-word return at offset zero")
            return Result(bytes(memory[:32]), storage, accesses, peak, gas, tuple(logs))
        elif op == 0xFD:  # REVERT
            if (stack.pop(), stack.pop()) != (0, 0):
                raise ValueError("expected an empty revert")
            return Result(None, initial.copy(), accesses, peak, gas)
        else:
            raise ValueError(f"unexpected opcode {op:#x}")
        peak = max(peak, len(stack))
    raise ValueError(f"exceeded step bound for {rounds} rounds")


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
                expected = Result(answer.to_bytes(32, "big"), {}, [], peak, gas1 if flag else gas0)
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
            Result(st[j].to_bytes(32, "big"), final, [("write", i, 1)] + tail, 4, 46344),
            Result(st[j].to_bytes(32, "big"), final, tail, 3, 24233),
        ]
        for index, code in enumerate(programs):
            expected = results[index]
            got = execute(code, (i, j, i), st)
            if got != expected:
                raise ValueError(f"Storage {len(code)} bytes, case {n}: {got} != {expected}")
    print("Storage 23/17 bytes, peak 4/3, gas 46344/24233, 8192 runs")


def check_triangle(original: bytes, unrolled: bytes) -> None:
    st = {0: 99, 1: 77}
    for paired, code in enumerate((original, unrolled)):
        gas = []
        for n in range(65):
            result = execute(code, (n, 0), st, rounds=n)
            # The first step of each pair falls through, saving PUSH/JUMP/JUMPDEST.
            expected = 76 + 56 * n - paired * 12 * ((n + 1) // 2)
            if result != Result((n * (n + 1) // 2).to_bytes(32, "big"), st, [], 4, expected):
                raise ValueError(f"triangle {len(code)} bytes, {n=}: {result}")
            gas.append(result.gas)
        for n, flag in [(0, 1), (3, 1 << 255), (MOD - 1, MOD - 1)]:
            # No rounds allowed. A failed guard must bypass the entire loop.
            abort = execute(code, (n, flag), st)
            if abort != Result(None, st, [], 3, 40):
                raise ValueError(f"triangle guard {n=}, {flag=}: {abort}")
        print(f"Triangle {len(code)} bytes, peak {result.peak}, gas(0/5/10) "
              f"{gas[0]}/{gas[5]}/{gas[10]}, revert {abort.gas}, 68 runs")


def check_storage_loop(loop: bytes) -> None:
    st = {0: 99, 1: 77, MOD - 1: 12}
    gas = []
    for n in range(65):
        trace = [("write", 0, k) for k in reversed(range(n))]
        for flag in (0, 1, MOD - 1):
            result = execute(loop, (n, flag), st, rounds=n)
            data = None if flag else bytes(32)
            final = st if flag or not n else {**st, 0: 0}
            # Both layouts jump after every write, including within an unrolled pair.
            expected = (76 if flag else 86) + 22151 * n
            if result != Result(data, final, trace, 4, expected):
                raise ValueError(f"storage loop {n=}, {flag=}: {result}")
            if n in (0, 5, 10) and flag != MOD - 1:
                gas.append(result.gas)
    print(f"Storage loop {len(loop)} bytes, peak {result.peak}, gas(0/5/10) "
          f"{gas[0]}/{gas[2]}/{gas[4]}, revert {gas[1]}/{gas[3]}/{gas[5]}, 195 runs")


def check_rollback(rollback: bytes, dead: bytes, unsafe: bytes) -> None:
    st = {0: 99, 1: 77}
    # Rollback hides the final mutation. The access sequence must still
    # distinguish the unauthorized write to the frame at slot 1.
    before, after, bad = (execute(code, (), st) for code in (rollback, dead, unsafe))
    for run, trace, gas in [(before, [("write", 0, 1)], 22109), (after, [], 4), (bad, [("write", 1, 1)], 22110)]:
        if run != Result(None, st, trace, 2, gas):
            raise ValueError(f"invalid rollback or pre-revert trace: {run}")
    print(f"Pre-revert store {len(rollback)}/{len(dead)} bytes, gas {before.gas}/{after.gas}")


def check_transfer(code: bytes) -> None:
    selector = bytes.fromhex("a9059cbb")
    rng = random.Random(0xA9059CBB)
    peak = 0
    count = 0

    def transfer(caller: int, dest: int, amount: int, a: int, b: int) -> None:
        nonlocal peak, count
        arg = amount.to_bytes(32, "big")
        data = selector + dest.to_bytes(32, "big") + arg
        i, j = SLOTS[caller], SLOTS[dest]
        initial = {j: b, i: a, 7: 999}
        result = execute(code, (), initial, caller=caller, calldata=data)
        trace = [("read", i, a)]
        expected = initial.copy()
        if a < amount:
            cost = 2342
        elif caller == dest:
            cost = 4179
        else:
            trace.append(("read", j, b))
            if b + amount >= MOD:
                cost = 4570
            else:
                cost = 50606
                expected[i], expected[j] = a - amount, b + amount
                trace.extend([("write", i, expected[i]), ("write", j, expected[j])])
        ok = a >= amount and (caller == dest or b + amount < MOD)
        event = ((TRANSFER, caller, dest), arg)
        if result != Result((1).to_bytes(32, "big") if ok else None, expected, trace,
                            result.peak, cost, (event,) if ok else ()):
            raise ValueError(f"transfer mismatch {caller=} {dest=} {amount=} {a=} {b=} {result}")
        peak = max(peak, result.peak)
        count += 1

    for args in [(10, 20, 30, 100, 5), (10, 10, 30, 100, 5), (10, 20, 101, 100, 5),
                 (10, 20, 30, 100, MOD - 1), (10, 10, 101, 100, 5), (20, 0, 0, 0, 0),
                 (20, 10, MOD - 1, MOD - 1, 0), (10, 10, MOD - 1, MOD - 1, 0)]:
        transfer(*args)
    for _ in range(1024):
        transfer(10, rng.choice(list(SLOTS)), *(rng.randrange(MOD) for _ in range(3)))
    for data, value, cost in [(bytes(68), 0, 90), (selector + bytes(63), 0, 29),
                              (selector + bytes(64), 1, 51),
                              (selector + (1 << 160).to_bytes(32, "big") + bytes(32), 0, 129)]:
        result = execute(code, (), {7: 999}, caller=10, calldata=data, callvalue=value)
        if result != Result(None, {7: 999}, [], result.peak, cost):
            raise ValueError(f"transfer ABI rejection {result}")
        count += 1
    if peak != 10:
        raise ValueError(f"unexpected transfer peak {peak}")
    print(f"ERC-20 {len(code)} bytes, peak {peak}, gas(distinct/self/underflow/overflow/selector) "
          f"50606/4179/2342/4570/90, {count} runs")


def check_stele(truth: bytes, power: bytes, reuse: bytes) -> None:
    """Exercise the encoded ABI without using the Lean opcode interpreter."""
    initial = {0: 100, 1: 213, 37: MOD + 9}
    count = 0

    def word(n: int) -> bytes:
        return n.to_bytes(32, "big")

    def run(code: bytes, data: bytes, gas: int, ret: Optional[bytes] = None,
            slot: Optional[int] = None, value: int = 0) -> None:
        nonlocal count
        result = execute(code, (), initial, rounds=256, calldata=data, callvalue=value)
        writes = [] if slot is None else [("write", 0, slot)]
        post = initial if slot is None else {**initial, 0: slot}
        peak = result.peak if ret is None else (3 if code == truth else 5)
        if result != Result(ret, post, writes, peak, gas):
            raise ValueError(f"Stele mismatch {data.hex()=} {value=} {result=}")
        count += 1

    t, p, f, g = map(bytes.fromhex, ["9e9f51d2", "442b7ffb", "b3de648b", "e420264a"])
    run(truth, t, 103, word(1))
    for n in range(256):
        run(power, p + word(n), 254 + 85 * n, word(1 << n))
    for n in [256, 257, MOD - 1]:
        run(power, p + word(n), 166)
    rng = random.Random(67)
    for v in [0, 1, 7, MOD // 2 - 1, MOD // 2, MOD - 1] + [rng.randrange(MOD) for _ in range(512)]:
        y = 2 * v + 1
        if y < MOD:
            run(reuse, f + word(v), 276, word(y))
            run(reuse, g + word(v), 22397, b"", y)
        else:
            run(reuse, f + word(v), 193)
            run(reuse, g + word(v), 224)
    for code, sel, arg, paid, short, unknown in [
        (truth, t, b"", 90, 29, 66), (power, p, word(8), 143, 92, 68),
        (reuse, f, word(8), 170, 100, 91), (reuse, g, word(8), 201, 131, 91),
    ]:
        run(code, sel + arg, paid, value=1)
        run(code, (sel + arg)[:-1], short)
        run(code, bytes(4) + arg, unknown)
        for n in range(4):
            run(code, sel[:n], 29 if code == truth else 31)
    for tail in [bytes(1), bytes(range(65))]:
        run(truth, t + tail, 103, word(1))
        run(power, p + word(5) + tail, 679, word(32))
        run(reuse, f + word(8) + tail, 276, word(17))
        run(reuse, g + word(8) + tail, 22397, b"", 17)
    print(f"Stele Truth/Pow/Reuse {len(truth)}/{len(power)}/{len(reuse)} bytes, {count} runs")


def probe(command: str) -> list[bytes]:
    output = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/prototype_audit.lean", command],
        cwd=ROOT, text=True,
    )
    if len(sys.argv) == 2 and subprocess.check_output([sys.argv[1], command], cwd=ROOT, text=True) != output:
        raise ValueError(f"native and interpreted probe bytes disagree for {command}")
    programs = []
    for line in output.splitlines():
        values = json.loads(line)
        if not isinstance(values, list) or not all(type(x) is int for x in values):
            raise ValueError("expected a list of byte values")
        programs.append(bytes(values))
    return programs


def check(programs: list[bytes]) -> None:
    sizes = [len(code) for code in programs]
    if sizes != [70, 63, 55, 48, 23, 17, 44, 66, 47, 70, 7, 3, 8, 313]:
        raise ValueError(f"unexpected program lengths {sizes}")
    check_sharing(programs[:4])
    check_storage(programs[4:6])
    check_triangle(*programs[6:8])
    for code in programs[8:10]:
        check_storage_loop(code)
    check_rollback(*programs[10:13])
    check_transfer(programs[13])


if __name__ == "__main__":
    check(probe("bytes"))
    check_stele(*probe("stele"))
