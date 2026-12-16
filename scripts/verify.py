#!/usr/bin/env python3
"""Standardized verification entrypoint for sonatina-verification.

Modes:
  python3 scripts/verify.py --fast          # git hygiene + lakefile + doc links + elaborator flags (<2s)
  python3 scripts/verify.py --file PATH     # fast checks + `lake lean PATH` (strict repo flags)
  python3 scripts/verify.py                 # full gate: fast + `lake build` + `check_axioms` + `leanchecker`
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import time
import urllib.parse
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

ARTIFACT_SUFFIXES = (
    ".olean.private.hash",
    ".olean.server.hash",
    ".olean.private",
    ".olean.server",
    ".olean.hash",
    ".ilean.hash",
    ".ir.hash",
    ".c.hash",
    ".setup.json",
    ".olean",
    ".ilean",
    ".trace",
    ".ir",
    ".c",
)

STALE_MTIME_SUFFIXES = (
    ".olean.private",
    ".olean.server",
    ".olean",
    ".ilean",
    ".ir",
    ".c",
)

_TOML_OPT_PRE = r"(?:\b|(?<=-D))"

FORBIDDEN_TOML_TEXT_RES = [
    (re.compile(_TOML_OPT_PRE + r"debug\.(?:skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry)\b"), "debug kernel/sorry override"),
    (re.compile(_TOML_OPT_PRE + r"maxHeartbeats\b"), "maxHeartbeats override"),
    (re.compile(_TOML_OPT_PRE + r"maxRecDepth\b"), "maxRecDepth override"),
    (re.compile(_TOML_OPT_PRE + r"smartUnfolding\b"), "smartUnfolding override"),
    (re.compile(_TOML_OPT_PRE + r"warn\.sorry\s*=\s*false\b"), "warn.sorry = false"),
    (re.compile(_TOML_OPT_PRE + r"warningAsError\s*=\s*false\b"), "warningAsError = false"),
    (re.compile(_TOML_OPT_PRE + r"(?:autoImplicit|relaxedAutoImplicit)\s*=\s*true\b"), "autoImplicit = true"),
    (re.compile(_TOML_OPT_PRE + r"linter\.[A-Za-z0-9_.]+\s*=\s*false\b"), "disabled linter"),
    (re.compile(r"(?:^|\s|\"|')(?:--trust(?:\s|=|\"|'|$)|-t(?:\s|\d|\"|'|$))"), "lean --trust/-t flag"),
    (re.compile(r"--(?:plugin|load-dynlib|setup)(?:=|\s|\"|'|$)"), "lean --plugin/--load-dynlib/--setup flag"),
]


def _seg(name: str) -> str:
    return f"(?:{name}|«{name}»)"


_ELAB_DEBUG_SUBS = "|".join(_seg(s) for s in ("skipKernelTC", "byAsSorry", "proofAsSorry", "terminalTacticsAsSorry"))

ELAB_FLAG_RES = [
    (re.compile(r"(?<![\w.'?!»])set_option\s+" + _seg("smartUnfolding") + r"\s+false\b"), "set_option smartUnfolding false"),
    (re.compile(r"(?<![\w.'?!»])set_option\s+" + _seg("maxHeartbeats") + r"(?:\b|(?<=»))"), "set_option maxHeartbeats"),
    (re.compile(r"(?<![\w.'?!»])set_option\s+" + _seg("maxRecDepth") + r"(?:\b|(?<=»))"), "set_option maxRecDepth"),
    (
        re.compile(r"(?<![\w.'?!»])set_option\s+" + _seg("debug") + r"\.(?:" + _ELAB_DEBUG_SUBS + r")(?:\b|(?<=»))"),
        "set_option debug.* bypass",
    ),
    (re.compile(r"(?<![\w.'?!»])set_option\s+" + _seg("warn") + r"\." + _seg("sorry") + r"\s+false\b"), "set_option warn.sorry false"),
    (re.compile(r"(?<![\w.'?!»])set_option\s+" + _seg("warningAsError") + r"\s+false\b"), "set_option warningAsError false"),
    (
        re.compile(r"(?<![\w.'?!»])set_option\s+(?:" + _seg("autoImplicit") + r"|" + _seg("relaxedAutoImplicit") + r")\s+true\b"),
        "enabled autoImplicit",
    ),
    (
        re.compile(r"(?<![\w.'?!»])set_option\s+" + _seg("linter") + r"\.(?:[A-Za-z0-9_.]+|«[^«»\n]+»)+\s+false\b"),
        "disabled linter",
    ),
]


def _strip_toml_comments(raw: str) -> str:
    out: list[str] = []
    i, n = 0, len(raw)
    in_s: str | None = None
    while i < n:
        ch = raw[i]
        if in_s is not None:
            if in_s in ('"', '"""') and ch == "\\" and i + 1 < n:
                out.append(raw[i : i + 2])
                i += 2
                continue
            if len(in_s) == 3 and raw.startswith(in_s, i):
                out.append(in_s)
                in_s = None
                i += 3
                continue
            out.append(ch)
            if len(in_s) == 1 and ch == in_s:
                in_s = None
            i += 1
        elif raw.startswith('"""', i) or raw.startswith("'''", i):
            in_s = raw[i : i + 3]
            out.append(in_s)
            i += 3
        elif ch in ('"', "'"):
            in_s = ch
            out.append(ch)
            i += 1
        elif ch == "#":
            while i < n and raw[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def check_lakefile() -> dict[str, list[str]]:
    """Validate `lakefile.toml` options/flags/active libs and return library roots."""
    if (ROOT / "lakefile.lean").is_file():
        print("FAIL [lakefile] `lakefile.lean` shadows `lakefile.toml`", file=sys.stderr)
        sys.exit(1)
    lf = ROOT / "lakefile.toml"
    if not lf.is_file():
        print("FAIL [lakefile] missing `lakefile.toml`", file=sys.stderr)
        sys.exit(1)

    cleaned = _strip_toml_comments(lf.read_text(encoding="utf-8"))
    errors: list[str] = []
    for pat, label in FORBIDDEN_TOML_TEXT_RES:
        if pat.search(cleaned):
            errors.append(f"forbidden `{label}`")

    if re.search(r"^\s*(?:plugins|dynlibs)\s*=", cleaned, re.MULTILINE):
        errors.append("forbidden `plugins` or `dynlibs` field")

    lines = cleaned.splitlines()
    top_opts: dict[str, str] = {}
    default_targets: list[str] = []
    libs: list[dict[str, object]] = []
    cur_sec = ""
    cur_lib: dict[str, object] | None = None
    idx = 0
    while idx < len(lines):
        s = lines[idx].strip()
        idx += 1
        if not s:
            continue
        if s.startswith("[[") and s.endswith("]]"):
            cur_sec = s[2:-2].strip()
            cur_lib = {"roots": []} if cur_sec == "lean_lib" else None
            if cur_lib is not None:
                libs.append(cur_lib)
            continue
        if s.startswith("[") and s.endswith("]"):
            cur_sec = s[1:-1].strip()
            cur_lib = None
            continue
        if "=" not in s:
            continue
        lhs, rhs = s.split("=", 1)
        key = lhs.strip().strip('"').strip("'")
        val = rhs.strip()

        def _toml_bal(chunk: str) -> tuple[int, int]:
            sq = br = 0
            in_q: str | None = None
            j = 0
            while j < len(chunk):
                ch = chunk[j]
                if in_q is not None:
                    if in_q == '"' and ch == "\\" and j + 1 < len(chunk):
                        j += 2
                        continue
                    if ch == in_q:
                        in_q = None
                else:
                    if ch in ('"', "'"):
                        in_q = ch
                    elif ch == "[":
                        sq += 1
                    elif ch == "]":
                        sq -= 1
                    elif ch == "{":
                        br += 1
                    elif ch == "}":
                        br -= 1
                j += 1
            return sq, br

        sq_bal, br_bal = _toml_bal(val)
        while (sq_bal > 0 or br_bal > 0) and idx < len(lines):
            nxt_line = lines[idx].strip()
            val += " " + nxt_line
            ds, db = _toml_bal(nxt_line)
            sq_bal += ds
            br_bal += db
            idx += 1
        strs = [a if b == "" and a != "" else b for a, b in re.findall(r'"((?:\\.|[^"\\])*)"|\'([^\']*)\'', val)]
        if cur_sec == "" and key == "defaultTargets":
            default_targets = strs
        elif cur_sec in ("", "leanOptions") and key == "leanOptions":
            for m in re.finditer(r'([A-Za-z0-9_.]+)\s*=\s*(true|false)', val):
                top_opts[m.group(1)] = m.group(2)
        elif cur_sec == "leanOptions":
            top_opts[key] = val.lower()
        elif cur_sec == "lean_lib" and cur_lib is not None:
            if key == "name" and strs:
                cur_lib["name"] = strs[0]
            elif key == "roots":
                cur_lib["roots"] = strs

    for req_k, req_v in [("autoImplicit", "false"), ("relaxedAutoImplicit", "false"), ("warningAsError", "true")]:
        if top_opts.get(req_k) != req_v:
            errors.append(f"missing top-level `leanOptions.{req_k} = {req_v}`")

    active_roots: dict[str, list[str]] = {}
    if not libs:
        errors.append("no `[[lean_lib]]` entries found")
    for lib in libs:
        name = str(lib.get("name") or "")
        if not name:
            errors.append("unnamed `[[lean_lib]]`")
            continue
        if name in active_roots:
            errors.append(f"duplicate `[[lean_lib]]` `{name}`")
            continue
        roots = [str(r) for r in (lib.get("roots") or [])]
        active_roots[name] = roots if roots else [name]
        if name not in default_targets:
            errors.append(f"missing `{name}` in `defaultTargets`")

    if errors:
        for e in errors:
            print(f"FAIL [lakefile] {e}", file=sys.stderr)
        sys.exit(1)
    print("OK   [lakefile] options, flags, and active library roots valid")
    return active_roots


def _strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    block = 0
    in_str = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block > 0:
            if c == "/" and nxt == "-":
                block += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                block -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                out.append("\n " if nxt == "\n" else "  ")
                i += 2
            elif c == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c == "/" and nxt == "-":
            block = 1
            out.append("  ")
            i += 2
        elif c == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif c == '"':
            in_str = True
            out.append(" ")
            i += 1
        elif c == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_?!'»")):
            if i + 2 < n and text[i + 1] not in ("\\", "\n", "'") and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
            if i + 3 < n and text[i + 1] == "\\":
                end_idx = text.find("'", i + 3, min(n, i + 10))
                if end_idx != -1 and "\n" not in text[i:end_idx]:
                    out.append(" " * (end_idx - i + 1))
                    i = end_idx + 1
                    continue
            out.append(c)
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def check_elab_options(active_roots: dict[str, list[str]]) -> int:
    lean_files: list[Path] = []
    seen_files: set[Path] = set()
    scan_prefixes: list[str] = []
    for lib_name, lib_roots in active_roots.items():
        for cand in [lib_name.replace(".", "/"), *[r.split(".")[0] for r in lib_roots]]:
            if cand and cand not in scan_prefixes:
                scan_prefixes.append(cand)
    for rel_dir in scan_prefixes:
        rf = ROOT / f"{rel_dir}.lean"
        if rf.is_file() and rf not in seen_files:
            seen_files.add(rf)
            lean_files.append(rf)
        ld = ROOT / rel_dir
        if ld.is_dir():
            for path in sorted(ld.rglob("*.lean")):
                if path not in seen_files:
                    seen_files.add(path)
                    lean_files.append(path)

    hits: list[str] = []
    for path in lean_files:
        cleaned = _strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        rel = path.relative_to(ROOT).as_posix()
        for pat, label in ELAB_FLAG_RES:
            for m in pat.finditer(cleaned):
                lineno = cleaned.count("\n", 0, m.start()) + 1
                hits.append(f"{rel}:{lineno}: forbidden `{label}`")
    if hits:
        for h in hits:
            print(f"FAIL [elab-flags] {h}", file=sys.stderr)
        return 1
    print(f"OK   [elab-flags] 0 forbidden elaborator options across {len(lean_files)} Lean files")
    return 0


def compute_dynamic_groups_and_roots(active_roots: dict[str, list[str]]) -> tuple[list[tuple[str, list[str]]], list[str]]:
    groups: list[tuple[str, list[str]]] = []
    all_roots: list[str] = []

    if "Prelude" in active_roots or "PreludeTests" in active_roots:
        prelude_mods: list[str] = []
        if "Prelude" in active_roots:
            prelude_mods.extend(active_roots["Prelude"])
            for opt_in in ("Prelude.Axiom",):
                if (ROOT / (opt_in.replace(".", "/") + ".lean")).is_file() and opt_in not in prelude_mods:
                    prelude_mods.append(opt_in)
        if "PreludeTests" in active_roots:
            for m in active_roots["PreludeTests"]:
                if m not in prelude_mods:
                    prelude_mods.append(m)
        if prelude_mods:
            groups.append(("leanchecker-prelude", prelude_mods))
            for m in prelude_mods:
                if m not in all_roots:
                    all_roots.append(m)

    for lib_name, lib_roots in active_roots.items():
        if lib_name in ("Prelude", "PreludeTests") or not lib_roots:
            continue
        groups.append((f"leanchecker-{lib_name.lower()}", list(lib_roots)))
        for m in lib_roots:
            if m not in all_roots:
                all_roots.append(m)

    return groups, all_roots


def run_step(label: str, cmd: list[str]) -> int:
    started = time.monotonic()
    print(f"==> [{label}] {' '.join(cmd)}", flush=True)
    proc = subprocess.run(cmd, cwd=ROOT)
    elapsed = time.monotonic() - started
    if proc.returncode != 0:
        print(f"FAIL [{label}] (exit {proc.returncode}, {elapsed:.1f}s)", file=sys.stderr)
        return proc.returncode
    print(f"OK   [{label}] ({elapsed:.1f}s)")
    return 0


def _is_forbidden_path(line: str) -> bool:
    norm = line.strip().replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    norm = norm.rstrip("/")
    if not norm:
        return False
    parts = Path(norm).parts
    return (
        "resources" in parts
        or ".DS_Store" in parts
        or norm == ".claude/settings.local.json"
        or norm.endswith("/.claude/settings.local.json")
    )


def check_git_hygiene() -> int:
    for label, git_cmd in [
        ("staged", ["git", "diff", "--cached", "--name-only", "-z"]),
        ("tracked", ["git", "ls-files", "-z"]),
    ]:
        proc = subprocess.run(git_cmd, cwd=ROOT, capture_output=True)
        if proc.returncode != 0:
            print(
                f"FAIL [git-hygiene] `{' '.join(git_cmd)}` failed (exit {proc.returncode}): "
                f"{proc.stderr.decode('utf-8', errors='replace').strip()}",
                file=sys.stderr,
            )
            return 1
        entries = [raw.decode("utf-8", errors="replace") for raw in proc.stdout.split(b"\x00") if raw]
        bad = [line for line in entries if _is_forbidden_path(line)]
        if bad:
            print(f"FAIL [git-hygiene] forbidden {label} paths: {bad}", file=sys.stderr)
            return 1
    print("OK   [git-hygiene] no forbidden staged or tracked files")
    return 0


def _strip_artifact_stem(rel: Path) -> str | None:
    s = rel.as_posix()
    for suf in ARTIFACT_SUFFIXES:
        if s.endswith(suf):
            return s[: -len(suf)]
    return None


def check_stale_oleans(*, check_mtime: bool = False, skip_files: set[Path] | None = None) -> int:
    orphaned: list[str] = []
    stale_mtime: list[str] = []
    for scan_root in (ROOT / ".lake" / "build" / "lib" / "lean", ROOT / ".lake" / "build" / "ir"):
        if not scan_root.is_dir():
            continue
        for art in sorted(scan_root.rglob("*")):
            if not art.is_file():
                continue
            rel = art.relative_to(scan_root)
            stem = _strip_artifact_stem(rel)
            if stem is None:
                continue
            src = ROOT / f"{stem}.lean"
            if not src.is_file():
                orphaned.append(rel.as_posix())
            elif check_mtime and (skip_files is None or src.resolve() not in skip_files):
                rel_s = rel.as_posix()
                if any(rel_s.endswith(suf) for suf in STALE_MTIME_SUFFIXES):
                    if art.stat().st_mtime + 1e-6 < src.stat().st_mtime:
                        stale_mtime.append(rel_s)
    if orphaned:
        print(
            f"FAIL [stale-oleans] orphaned build artifacts without matching .lean source: {orphaned}. "
            "Run `lake clean` and rebuild.",
            file=sys.stderr,
        )
        return 1
    if stale_mtime:
        print(
            f"FAIL [stale-oleans] artifact older than .lean source: {stale_mtime}. "
            "Run `lake build` before verifying.",
            file=sys.stderr,
        )
        return 1
    return 0


def run_leanchecker_groups(active_roots: dict[str, list[str]]) -> int:
    if rc := check_stale_oleans(check_mtime=True):
        return rc
    if rc := run_step("build-up-to-date", ["lake", "--no-build", "build"]):
        return rc
    groups, _ = compute_dynamic_groups_and_roots(active_roots)
    for label, mods in groups:
        if rc := run_step(label, ["lake", "env", "leanchecker", *mods]):
            return rc
    return 0


def _is_external_url(target: str) -> bool:
    return bool(re.match(r"^[A-Za-z][A-Za-z0-9+.-]*:", target))


def _iter_markdown_links(text: str) -> list[tuple[int, str, str]]:
    """Extract inline and reference-definition Markdown links outside fenced/inline code."""
    links: list[tuple[int, str, str]] = []
    fence_char: str | None = None
    fence_len = 0
    ref_re = re.compile(r"^ {0,3}\[([^\]]+)\]:\s*(\S+)")

    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.lstrip(" ")
        indent = len(line) - len(stripped)
        if fence_char is not None:
            if indent <= 3 and stripped.startswith(fence_char * fence_len):
                rest = stripped.lstrip(fence_char)
                if not rest.strip():
                    fence_char = None
                    fence_len = 0
            continue
        if indent <= 3 and len(stripped) >= 3 and stripped[0] in ("`", "~"):
            ch = stripped[0]
            run = len(stripped) - len(stripped.lstrip(ch))
            if run >= 3 and (ch == "~" or "`" not in stripped[run:]):
                fence_char = ch
                fence_len = run
                continue

        rm = ref_re.match(line)
        if rm:
            dest = rm.group(2).strip()
            if dest.startswith("<") and dest.endswith(">"):
                dest = dest[1:-1]
            links.append((lineno, rm.group(1), dest))
            continue

        i, n = 0, len(line)
        while i < n:
            c = line[i]
            if c == "\\" and i + 1 < n:
                i += 2
                continue
            if c == "`":
                j = i
                while j < n and line[j] == "`":
                    j += 1
                ticks = j - i
                # Match the next exact run of `ticks` backticks on this line.
                k = j
                closed = False
                while k < n:
                    if line[k] == "`":
                        m = k
                        while m < n and line[m] == "`":
                            m += 1
                        if m - k == ticks:
                            i = m
                            closed = True
                            break
                        k = m
                    else:
                        k += 1
                if not closed:
                    i = j
                continue
            if c == "[":
                # Parse label up to matching ']', respecting inline code spans and escapes.
                j = i + 1
                depth = 1
                while j < n and depth > 0:
                    ch = line[j]
                    if ch == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if ch == "`":
                        t0 = j
                        while j < n and line[j] == "`":
                            j += 1
                        ticks = j - t0
                        k = j
                        while k < n:
                            if line[k] == "`":
                                m = k
                                while m < n and line[m] == "`":
                                    m += 1
                                if m - k == ticks:
                                    j = m
                                    break
                                k = m
                            else:
                                k += 1
                        continue
                    if ch == "[":
                        depth += 1
                    elif ch == "]":
                        depth -= 1
                        if depth == 0:
                            break
                    j += 1
                if depth == 0 and j + 1 < n and line[j + 1] == "(":
                    label = line[i + 1 : j]
                    p = j + 2
                    while p < n and line[p] in " \t":
                        p += 1
                    if p < n and line[p] == "<":
                        end_a = line.find(">", p + 1)
                        if end_a != -1:
                            dest = line[p + 1 : end_a].strip()
                            close_p = line.find(")", end_a + 1)
                            if close_p != -1:
                                links.append((lineno, label, dest))
                                i = close_p + 1
                                continue
                    p_depth = 1
                    q = p
                    while q < n and p_depth > 0:
                        ch = line[q]
                        if ch == "\\" and q + 1 < n:
                            q += 2
                            continue
                        if ch == "(":
                            p_depth += 1
                        elif ch == ")":
                            p_depth -= 1
                            if p_depth == 0:
                                break
                        q += 1
                    if p_depth == 0:
                        raw_dest = line[p:q].strip()
                        # Strip optional link title separated by whitespace.
                        dest = raw_dest.split(None, 1)[0] if raw_dest else ""
                        links.append((lineno, label, dest))
                        i = q + 1
                        continue
                i += 1
                continue
            i += 1
    return links


def _github_heading_slug(raw: str) -> str:
    h = raw.strip()
    h = re.sub(r"\s+#+$", "", h)
    h = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", h)
    h = h.replace("`", "")
    h = h.lower()
    h = re.sub(r"[^\w\s-]", "", h)
    return h.replace(" ", "-")


def _markdown_heading_anchors(path: Path) -> set[str]:
    text = path.read_text(encoding="utf-8")
    fence_char: str | None = None
    fence_len = 0
    counts: dict[str, int] = {}
    anchors: set[str] = set()
    for line in text.splitlines():
        stripped = line.lstrip(" ")
        indent = len(line) - len(stripped)
        if fence_char is not None:
            if indent <= 3 and stripped.startswith(fence_char * fence_len):
                if not stripped.lstrip(fence_char).strip():
                    fence_char = None
                    fence_len = 0
            continue
        if indent <= 3 and len(stripped) >= 3 and stripped[0] in ("`", "~"):
            ch = stripped[0]
            run = len(stripped) - len(stripped.lstrip(ch))
            if run >= 3 and (ch == "~" or "`" not in stripped[run:]):
                fence_char = ch
                fence_len = run
                continue
        m = re.match(r"^ {0,3}#{1,6}\s+(.*)$", line)
        if m:
            slug = _github_heading_slug(m.group(1))
            n = counts.get(slug, 0)
            counts[slug] = n + 1
            anchors.add(slug if n == 0 else f"{slug}-{n}")
    return anchors


def check_doc_links() -> int:
    """Reject line-pinned #L<n> links and verify local Markdown links & heading anchors."""
    proc = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True)
    if proc.returncode != 0:
        print(
            f"FAIL [doc-links] `git ls-files -z` failed (exit {proc.returncode}): "
            f"{proc.stderr.decode('utf-8', errors='replace').strip()}",
            file=sys.stderr,
        )
        return 1

    md_files = [
        ROOT / raw.decode("utf-8", errors="replace")
        for raw in proc.stdout.split(b"\x00")
        if raw.endswith(b".md")
    ]
    anchor_cache: dict[Path, set[str]] = {}
    errors: list[str] = []
    checked_links = 0

    for md_path in sorted(md_files):
        if not md_path.is_file():
            continue
        rel_md = md_path.relative_to(ROOT).as_posix()
        text = md_path.read_text(encoding="utf-8")
        for lineno, _label, raw_target in _iter_markdown_links(text):
            if not raw_target:
                errors.append(f"{rel_md}:{lineno}: empty link target")
                continue
            if _is_external_url(raw_target):
                continue
            checked_links += 1
            path_part, has_hash, frag = raw_target.partition("#")
            decoded_path = urllib.parse.unquote(path_part)
            target_path = (md_path.parent / decoded_path).resolve() if decoded_path else md_path.resolve()

            if has_hash:
                if re.match(r"^L\d+", frag) or (target_path.suffix != ".md" and re.match(r"^[Ll]\d+", frag)):
                    errors.append(
                        f"{rel_md}:{lineno}: forbidden line-pinned fragment `#{frag}` in `{raw_target}`"
                    )
                    continue

            if not target_path.exists():
                errors.append(f"{rel_md}:{lineno}: broken local link `{raw_target}`")
                continue

            if has_hash:
                if target_path.is_file() and target_path.suffix == ".md":
                    anchors = anchor_cache.get(target_path)
                    if anchors is None:
                        anchors = _markdown_heading_anchors(target_path)
                        anchor_cache[target_path] = anchors
                    decoded_frag = urllib.parse.unquote(frag)
                    if frag not in anchors and decoded_frag not in anchors:
                        target_rel = target_path.relative_to(ROOT).as_posix()
                        errors.append(
                            f"{rel_md}:{lineno}: broken heading anchor `#{frag}` in `{target_rel}`"
                        )
                else:
                    errors.append(
                        f"{rel_md}:{lineno}: unsupported fragment `#{frag}` on non-Markdown link `{raw_target}`"
                    )

    if errors:
        for e in errors:
            print(f"FAIL [doc-links] {e}", file=sys.stderr)
        return 1
    print(f"OK   [doc-links] {checked_links} local links valid across {len(md_files)} Markdown files (0 `#L<n>` links)")
    return 0


def run_fast_checks() -> dict[str, list[str]]:
    if rc := check_git_hygiene():
        sys.exit(rc)
    active_roots = check_lakefile()
    if rc := check_doc_links():
        sys.exit(rc)
    if rc := check_elab_options(active_roots):
        sys.exit(rc)
    return active_roots


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="Run git hygiene, lakefile, doc-link, and elaborator-flag checks only (<2s).")
    parser.add_argument("--file", metavar="PATH", help="Run fast checks plus `lake lean PATH` with strict repo flags.")
    parser.add_argument("--leanchecker-only", action="store_true", help="Run only `lake env leanchecker` across all workspace libraries.")
    parser.add_argument("--skip-leanchecker", action="store_true", help="Skip the final `leanchecker` pass in full mode.")
    args = parser.parse_args()

    if sum([args.fast, args.file is not None, args.leanchecker_only]) > 1:
        parser.error("choose at most one of --fast, --file, or --leanchecker-only")

    if args.leanchecker_only:
        active_roots = check_lakefile()
        return run_leanchecker_groups(active_roots)

    active_roots = run_fast_checks()
    if args.fast:
        return 0

    if args.file is not None:
        if not args.file.strip():
            parser.error("--file requires a non-empty Lean file path")
        resolved_path = Path(args.file).resolve()
        if rc := check_stale_oleans(check_mtime=True, skip_files={resolved_path}):
            return rc
        try:
            rel_posix = resolved_path.relative_to(ROOT.resolve()).as_posix()
        except ValueError:
            rel_posix = None
        if rel_posix is not None and not rel_posix.startswith("scripts/"):
            if rc := run_step("deps-up-to-date", ["lake", "--no-build", "build", f"{rel_posix}:deps"]):
                return rc
        return run_step(
            "lake-lean",
            [
                "lake",
                "lean",
                str(resolved_path),
                "--",
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                "-DwarningAsError=true",
            ],
        )

    if rc := run_step("lake-build", ["lake", "build"]):
        return rc
    if rc := check_stale_oleans(check_mtime=True):
        return rc

    _, dynamic_roots = compute_dynamic_groups_and_roots(active_roots)
    ax_cmd = [
        "lake",
        "env",
        "lean",
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-DwarningAsError=true",
        "--run",
        "scripts/check_axioms.lean",
    ]
    for rmod in dynamic_roots:
        ax_cmd.extend(["--root", rmod])
    if rc := run_step("check-axioms", ax_cmd):
        return rc

    if args.skip_leanchecker:
        print("VERIFICATION PASSED (leanchecker SKIPPED).")
        return 0
    if rc := run_leanchecker_groups(active_roots):
        return rc

    print("ALL VERIFICATION GATES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
