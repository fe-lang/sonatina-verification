#!/usr/bin/env python3
"""Static constructivity, import-boundary, and hygiene audit for the repository.

Checks all Lean sources in Prelude, PreludeTests, Sonatina, Frontend, and EvmBridge:
  1. Hard bans everywhere: sorry, admit, native_decide, maxHeartbeats, maxRecDepth,
     kernel-disable options, implemented_by, @[extern].
  2. Constructivity bans in Prelude (excluding Prelude/Axiom.lean, Prelude/Eq.lean),
     Sonatina, and Frontend: unsafe, partial, opaque, noncomputable.
  3. Library import boundaries:
     - Prelude imports only Prelude.* (and Init).
     - Sonatina imports only Prelude.*, Sonatina.* (plus Lean.Elab.Tactic in KernelCompare).
     - Frontend imports only Prelude.*, Sonatina.*, Frontend.*, Stele.*.
  4. `set_option autoImplicit false` present on all non-root modules.
  5. No orphan modules under Prelude/, Sonatina/, Frontend/, EvmBridge/ outside their roots.
  6. Every `#print axioms` is the command of a `#guard_msgs in`, so its output is compared.
  7. Every module of Prelude, Sonatina, and Frontend is in the import closure of a check
     module of its library (PreludeTests.*, Sonatina.Checks.*, Frontend.Checks.*).

It also reports the number of guards whose expected output lists axioms.

Exit code 0 on clean pass, 1 if any violation is found.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

LIBS = ["Prelude", "PreludeTests", "Sonatina", "Frontend", "EvmBridge"]
CONSTRUCTIVE_DIRS = ["Prelude", "Sonatina", "Frontend"]

# Explicitly opt-in Prelude modules documented in README.md and docs/API.md.
PRELUDE_OPT_IN = {
    "Prelude/Axiom.lean",
    "Prelude/Eq.lean",
}

# Only Sonatina/KernelCompare.lean is allowed to import Lean's tactic elaborator.
SONATINA_ALLOWED_LEAN_IMPORTS = {
    "Sonatina/KernelCompare.lean": {"Lean.Elab.Tactic"},
}

# Root aggregator modules and tactic helper modules exempt from autoImplicit check.
AUTO_IMPLICIT_EXEMPT = {
    "Prelude.lean",
    "Sonatina.lean",
    "Frontend.lean",
    "EvmBridge.lean",
    "Sonatina/KernelCompare.lean",
    "Prelude/Container.lean",
}

HARD_BAN_PATTERNS = [
    (re.compile(r"(?<!\.)\bsorry\b"), "sorry"),
    (re.compile(r"(?<!\.)\badmit\b"), "admit"),
    (re.compile(r"(?<!\.)\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bmaxHeartbeats\b"), "raised maxHeartbeats"),
    (re.compile(r"\bmaxRecDepth\b"), "raised maxRecDepth"),
    (re.compile(r"\bset_option\s+debug\.skipKernelTC\b"), "disabled kernel TC"),
    (re.compile(r"\bimplemented_by\b"), "implemented_by"),
    (re.compile(r"@\[[^\]]*\bextern\b"), "@[extern]"),
]

CONSTRUCTIVE_BAN_PATTERNS = [
    (re.compile(r"^\s*(?:private\s+|protected\s+|@\[[^\]]*\]\s*)*axiom\b"), "axiom"),
    (re.compile(r"^\s*(?:private\s+|protected\s+|@\[[^\]]*\]\s*)*unsafe\b"), "unsafe"),
    (re.compile(r"^\s*(?:private\s+|protected\s+|@\[[^\]]*\]\s*)*partial\b"), "partial"),
    (re.compile(r"^\s*(?:private\s+|protected\s+|@\[[^\]]*\]\s*)*opaque\b"), "opaque"),
    (re.compile(r"^\s*(?:private\s+|protected\s+|@\[[^\]]*\]\s*)*noncomputable\b"), "noncomputable"),
]

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)")
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\b")
GUARD_MSGS_RE = re.compile(r"^\s*#guard_msgs\b")
AUTO_IMPLICIT_RE = re.compile(r"^\s*set_option\s+autoImplicit\s+false\b")

# The check modules of each library: a prefix of their module names.
CHECK_MODULE_PREFIXES = {
    "Prelude": "PreludeTests.",
    "Sonatina": "Sonatina.Checks.",
    "Frontend": "Frontend.Checks.",
}


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments (`-- ...`, `/- ... -/` nested) and string literals
    with spaces while preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" " if nxt != "\n" else "\n")
                out.append(" ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def rel_str(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def module_name(path: Path) -> str:
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def collect_lean_files() -> list[Path]:
    files: list[Path] = []
    for lib in LIBS:
        root_file = ROOT / f"{lib}.lean"
        if root_file.is_file():
            files.append(root_file)
        lib_dir = ROOT / lib
        if lib_dir.is_dir():
            files.extend(sorted(lib_dir.rglob("*.lean")))
    return files


def check_imports(rel: str, top_lib: str, imports: list[tuple[int, str]], errors: list[str]) -> None:
    for lineno, mod in imports:
        prefix = mod.split(".", 1)[0]
        if top_lib == "Prelude":
            if prefix not in {"Prelude", "Init"}:
                errors.append(f"{rel}:{lineno}: Prelude import violation: `import {mod}`")
        elif top_lib == "Sonatina":
            allowed_extra = SONATINA_ALLOWED_LEAN_IMPORTS.get(rel, set())
            if prefix not in {"Prelude", "Sonatina", "Init"} and mod not in allowed_extra:
                errors.append(f"{rel}:{lineno}: Sonatina import violation (must stay Mathlib/EquiVM/EVMLean-free): `import {mod}`")
        elif top_lib == "Frontend":
            if prefix not in {"Prelude", "Sonatina", "Frontend", "Stele", "Init"}:
                errors.append(f"{rel}:{lineno}: Frontend import violation: `import {mod}`")


def guard_of_print(lines: list[str], raw_lines: list[str], idx: int) -> tuple[bool, bool]:
    """For the `#print axioms` at the 0-based line `idx`: whether a `#guard_msgs` is the
    command before it, and whether the expected output of that guard lists axioms."""
    j = idx - 1
    while j >= 0 and lines[j].strip() == "":
        j -= 1
    if j < 0 or not GUARD_MSGS_RE.match(lines[j]):
        return False, False
    # The expected output is the doc comment that ends before the guard.
    k = j - 1
    expected: list[str] = []
    while k >= 0 and lines[k].strip() == "":
        expected.append(raw_lines[k])
        if "/--" in raw_lines[k]:
            break
        k -= 1
    return True, any("depends on axioms" in line for line in expected)


def find_reachable(root_mod: str, graph: dict[str, list[str]]) -> set[str]:
    seen: set[str] = set()
    stack = [root_mod]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        for dep in graph.get(cur, []):
            if dep not in seen:
                stack.append(dep)
    return seen


def main() -> int:
    files = collect_lean_files()
    errors: list[str] = []
    warnings: list[str] = []
    import_graph: dict[str, list[str]] = {}
    axiom_guard_count = 0
    axiom_listing_guard_count = 0

    for path in files:
        rel = rel_str(path)
        top_lib = rel.split("/", 1)[0].removesuffix(".lean")
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        lines = cleaned.splitlines()
        raw_lines = raw.splitlines()

        imports: list[tuple[int, str]] = []
        has_auto_implicit = False

        for idx, line in enumerate(lines, start=1):
            m = IMPORT_RE.match(line)
            if m:
                imports.append((idx, m.group(1)))
            if AUTO_IMPLICIT_RE.match(line):
                has_auto_implicit = True
            if PRINT_AXIOMS_RE.match(line):
                guarded, lists_axioms = guard_of_print(lines, raw_lines, idx - 1)
                if guarded:
                    axiom_guard_count += 1
                    if lists_axioms:
                        axiom_listing_guard_count += 1
                else:
                    errors.append(f"{rel}:{idx}: `#print axioms` with no `#guard_msgs in`")

            for pat, label in HARD_BAN_PATTERNS:
                if pat.search(line):
                    errors.append(f"{rel}:{idx}: forbidden `{label}`")

            if top_lib in CONSTRUCTIVE_DIRS and rel not in PRELUDE_OPT_IN:
                for pat, label in CONSTRUCTIVE_BAN_PATTERNS:
                    if pat.search(line):
                        errors.append(f"{rel}:{idx}: non-constructive `{label}` in {top_lib}")

        check_imports(rel, top_lib, imports, errors)
        import_graph[module_name(path)] = [mod for _, mod in imports]

        if rel not in AUTO_IMPLICIT_EXEMPT and top_lib != "PreludeTests" and not has_auto_implicit:
            warnings.append(f"{rel}: missing `set_option autoImplicit false`")

    # Orphan check: every module under Prelude/, Sonatina/, Frontend/, EvmBridge/
    # must be reachable from its library root (except opt-in Prelude modules).
    for lib in ["Prelude", "Sonatina", "Frontend", "EvmBridge"]:
        if (ROOT / f"{lib}.lean").is_file():
            reachable = find_reachable(lib, import_graph)
            lib_dir = ROOT / lib
            if lib_dir.is_dir():
                for path in sorted(lib_dir.rglob("*.lean")):
                    rel = rel_str(path)
                    if rel in PRELUDE_OPT_IN:
                        continue
                    mod = module_name(path)
                    if mod not in reachable:
                        errors.append(f"{rel}: orphan module not reachable from {lib}.lean")

    # Coverage check: every module of a library is imported, directly or through other
    # modules, by a check module of the library.
    for lib, prefix in CHECK_MODULE_PREFIXES.items():
        covered: set[str] = set()
        for mod in import_graph:
            if mod.startswith(prefix):
                covered |= find_reachable(mod, import_graph)
        lib_dir = ROOT / lib
        if lib_dir.is_dir():
            for path in sorted(lib_dir.rglob("*.lean")):
                rel = rel_str(path)
                mod = module_name(path)
                if rel in PRELUDE_OPT_IN or mod.startswith(prefix):
                    continue
                if mod not in covered:
                    errors.append(f"{rel}: no check module ({prefix}*) imports it")

    print(
        f"Audited {len(files)} Lean files ({axiom_guard_count} `#print axioms` guards, "
        f"{axiom_listing_guard_count} of them with axioms in the expected output)."
    )
    if warnings:
        print(f"Warnings ({len(warnings)}):")
        for w in warnings:
            print(f"  WARN: {w}")
    if errors:
        print(f"Violations ({len(errors)}):")
        for e in errors:
            print(f"  FAIL: {e}")
        return 1
    print("Audit passed: 0 violations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
