#!/usr/bin/env python3
"""Check emitted branch bytes with a small interpreter for the three return layouts."""

import subprocess
from collections import Counter
from io import BytesIO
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


def execute(code: bytes, targets: set[int], word: bytes) -> tuple[bytes, int, int]:
    pc = gas = jumps = 0
    stack = []
    memory = b""
    for _ in range(16):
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
            stack.append(int.from_bytes(word[offset : offset + 32].ljust(32, b"\0"), "big"))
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
            if (stack.pop(), stack.pop(), len(memory)) != (0, 32, 32):
                raise ValueError("expected a one-word return at offset zero")
            return memory, gas, jumps
        else:
            raise ValueError(f"unexpected opcode {op:#x}")
    raise ValueError("exceeded 16 steps")


def check(records: BytesIO) -> None:
    counts = Counter()
    jumps = 0
    for lo in range(256):
        for hi in range(256):
            for objective, size in (("bytes", 20), ("gas", 22)):
                try:
                    length, gas0, gas1 = records.read(3)
                    code = records.read(length)
                    if length != (8 if lo == hi else size) or len(code) != length:
                        raise ValueError(f"unexpected code length {length}, read {len(code)}")
                    targets = jump_targets(code)
                    for word, expected, bound in ((ZERO_WORD, lo, gas0), (MAX_WORD, hi, gas1)):
                        result, gas, taken = execute(code, targets, word)
                        if result != expected.to_bytes(32, "big") or gas != bound:
                            raise ValueError(
                                f"got {int.from_bytes(result, 'big')} at gas {gas}, "
                                f"expected {expected} at gas {bound}"
                            )
                        counts[length, gas] += 1
                        jumps += taken
                except (ValueError, IndexError) as error:
                    raise ValueError(f"pair ({lo}, {hi}), objective {objective}") from error
    if records.read(1):
        raise ValueError("trailing data after final record")
    for (length, gas), count in sorted(counts.items()):
        print(f"{length:2} bytes  gas {gas:2}  {count:6} runs")
    print(f"{256**2} pairs, 2 objectives, {sum(counts.values())} runs, {jumps} valid taken jumps")


if __name__ == "__main__":
    data = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/prototype_audit.lean", "bytes"], cwd=ROOT
    )
    check(BytesIO(data))
