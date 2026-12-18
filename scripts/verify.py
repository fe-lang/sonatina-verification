#!/usr/bin/env python3
"""Standardized verification entrypoint for sonatina-verification.

Modes:
  python3 scripts/verify.py --fast          # git hygiene + lakefile + doc links + elaborator flags (<2s)
  python3 scripts/verify.py --file PATH     # fast checks + `lake lean PATH` (strict repo flags)
  python3 scripts/verify.py [--profile]     # build, audit, replay, native/byte and stack checks
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse
from pathlib import Path

try:
    import tomllib
except ModuleNotFoundError:  # macOS system Python < 3.11
    try:
        import tomli as tomllib
    except ModuleNotFoundError:
        from pip._vendor import tomli as tomllib

ROOT = Path(__file__).resolve().parent.parent

# Build external verification targets separately and omit them from native
# probes. The checker derives replay partitions from its module policy.
BRIDGES = ["EvmBridge", "SteleBridge", "SteleBridgeAuto"]

# Direct Lean invocations must use the same defaults as workspace builds.
LEAN_OPTIONS = {
    "autoImplicit": False,
    "relaxedAutoImplicit": False,
    "warningAsError": True,
    "genInjectivity": False,
}
LEAN_FLAGS = [f"-D{name}={str(value).lower()}" for name, value in LEAN_OPTIONS.items()]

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


def _lake_options(value, key=""):
    """Inspect decoded TOML keys and argument values, including target overrides."""
    if isinstance(value, dict):
        for k, v in value.items():
            if k in ("plugins", "dynlibs"):
                raise ValueError(f"forbidden `{k}` field")
            yield from _lake_options(v, f"{key}.{k}" if key else k)
    elif isinstance(value, list):
        for item in value:
            yield from _lake_options(item, key)
    else:
        yield f"{key}={str(value).lower() if isinstance(value, bool) else value}"
        if isinstance(value, str):
            yield value


def check_lakefile() -> tuple[list[str], list[str]]:
    """Check build policy. The compiled audit discovers its own module set."""
    if (ROOT / "lakefile.lean").is_file():
        sys.exit("FAIL [lakefile] `lakefile.lean` shadows `lakefile.toml`")
    try:
        with (ROOT / "lakefile.toml").open("rb") as stream:
            cfg = tomllib.load(stream)
        for option in _lake_options(cfg):
            for pattern, label in FORBIDDEN_TOML_TEXT_RES:
                if pattern.search(option):
                    raise ValueError(f"forbidden `{label}` in {option}")
        opts = cfg.get("leanOptions", {})
        for key, value in LEAN_OPTIONS.items():
            if opts.get(key) is not value:
                raise ValueError(f"missing top-level `leanOptions.{key} = {str(value).lower()}`")
        libs = [lib["name"] for lib in cfg.get("lean_lib", [])]
        if not libs:
            raise ValueError("no `[[lean_lib]]` entries found")
        for bridge in BRIDGES:
            if bridge not in libs:
                raise ValueError(f"missing verification target `{bridge}`")
            if bridge in cfg.get("defaultTargets", []):
                raise ValueError(f"external bridge `{bridge}` in `defaultTargets`")
        for name in libs:
            if name not in BRIDGES and name not in cfg.get("defaultTargets", []):
                raise ValueError(f"missing `{name}` in `defaultTargets`")
        exes = [exe.get("root", exe["name"]) for exe in cfg.get("lean_exe", [])]
        if len(set(libs)) != len(libs):
            raise ValueError("duplicate library name")
        # The artifact manifest and the source links are relative to these paths.
        for key, expected in (("buildDir", ".lake/build"), ("leanLibDir", "lib/lean"), ("srcDir", ".")):
            if Path(cfg.get(key, expected)) != Path(expected):
                raise ValueError(f"workspace requires `{key} = {expected}`")
    except (OSError, ValueError, KeyError, AttributeError, TypeError) as exc:
        sys.exit(f"FAIL [lakefile] {exc}")
    print("OK   [lakefile] options, flags, and active targets valid")
    return libs, exes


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


def library_sources() -> list[Path]:
    # Include off-prefix globs, new targets and untracked additions.
    return sorted(path for item in ROOT.iterdir()
                  if not item.name.startswith(".") and item.name not in ("resources", "scripts")
                  for path in ([item] if item.is_file() else item.rglob("*.lean"))
                  if path.suffix == ".lean")


def check_elab_options(lean_files: list[Path]) -> int:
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
    # Native object variants such as Mod.c.o.export.trace belong to Mod.
    if re.search(r"\.c\.o(?:\.|$)", rel.name):
        return s.rsplit(".c.o", 1)[0]
    for suf in ARTIFACT_SUFFIXES:
        if s.endswith(suf):
            return s[: -len(suf)]
    return None


def prune_stale_artifacts() -> None:
    """Remove only recognized artifacts of deleted workspace modules from restored caches."""
    removed = 0
    for root in (ROOT / ".lake/build/lib/lean", ROOT / ".lake/build/ir"):
        if root.resolve() != root:
            raise SystemExit(f"FAIL [prune-stale] refusing redirected build directory: {root}")
        parents: set[Path] = set()
        for artifact in root.rglob("*"):
            if artifact.is_symlink() or not artifact.is_file():
                continue
            stem = _strip_artifact_stem(artifact.relative_to(root))
            if stem is None or (ROOT / f"{stem}.lean").is_file():
                continue
            artifact.unlink()
            removed += 1
            parent = artifact.parent
            while parent != root:
                parents.add(parent)
                parent = parent.parent
        for folder in sorted(parents, key=lambda p: len(p.parts), reverse=True):
            if not any(folder.iterdir()):
                folder.rmdir()
    print(f"OK   [prune-stale] removed {removed} orphaned workspace artifacts")


def check_stale_oleans() -> int:
    orphaned: list[str] = []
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
    if orphaned:
        print(
            f"FAIL [stale-oleans] orphaned build artifacts without matching .lean source: {orphaned}. "
            "Run `lake clean` and rebuild.",
            file=sys.stderr,
        )
        return 1
    return 0


def _is_external_url(target: str) -> bool:
    return bool(re.match(r"^[A-Za-z][A-Za-z0-9+.-]*:", target))


def _iter_markdown_links(text: str) -> list[tuple[int, str, str]]:
    """Extract inline and reference-definition Markdown links outside fenced/inline code."""
    links: list[tuple[int, str, str]] = []
    fence_char: str | None = None
    fence_len = 0
    ref_re = re.compile(r"^ {0,3}\[([^\]]+)\]:\s*(\S+)")

    lines = text.splitlines()
    for lineno, line in enumerate(lines, 1):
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
            if dest.partition("#")[0].endswith(".lean"):
                raise ValueError(f"{lineno}: use an inline link for a Lean declaration")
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
            if c == "<" and re.match(r"""<a\s+[^>]*href\s*=\s*["']?[^>]*?\.lean\b""", line[i:], re.I):
                raise ValueError(f"{lineno}: use Markdown for a Lean declaration link")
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
                if (depth or j + 2 == n and line.endswith("](")) and lineno < len(lines):
                    if re.search(r"\]\([^)]*\.lean\b", line[i:] + lines[lineno]):
                        raise ValueError(f"{lineno}: keep Lean declaration links on one line")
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
        try:
            links = _iter_markdown_links(text)
        except ValueError as exc:
            errors.append(f"{rel_md}:{exc}")
            continue
        for lineno, _label, raw_target in links:
            if not raw_target:
                errors.append(f"{rel_md}:{lineno}: empty link target")
                continue
            if re.search(r"#[Ll]\d+", raw_target):
                errors.append(f"{rel_md}:{lineno}: forbidden line-pinned fragment in `{raw_target}`")
                continue
            if _is_external_url(raw_target):
                continue
            checked_links += 1
            path_part, has_hash, frag = raw_target.partition("#")
            decoded_path = urllib.parse.unquote(path_part)
            target_path = (md_path.parent / decoded_path).resolve() if decoded_path else md_path.resolve()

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


def run_fast_checks() -> tuple[list[str], list[str]]:
    if rc := check_git_hygiene():
        sys.exit(rc)
    libs, exes = check_lakefile()
    if rc := check_doc_links():
        sys.exit(rc)
    if rc := check_elab_options(library_sources()):
        sys.exit(rc)
    return libs, exes


LEAN = ["lake", "env", "lean", *LEAN_FLAGS]


def check_membership(libs: list[str], exes: list[str]) -> int:
    # A leftover .olean must not make a disconnected source look reachable.
    # Query Lake's own import/glob resolution separately from the artifact audit.
    active = set(subprocess.check_output(
        ["lake", "--no-build", "query", "-q", *(f"{lib}:modules" for lib in libs)], cwd=ROOT, text=True,
    ).splitlines())
    active.update(exes)
    for module in active:
        if not (ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")).is_file():
            print(f"FAIL [missing-module] {module} has no audited .olean", file=sys.stderr)
            return 1
    for p in library_sources():
        mod = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        if mod != "Prelude.Axiom" and mod not in active:
            print(f"FAIL [orphan-module] {mod} is absent from Lake targets", file=sys.stderr)
            return 1
    return 0


def native_probe(libs: list[str]) -> int:
    """Link the probe to local archives without linking unrelated upstream FFIs."""
    archives = subprocess.check_output(
        ["lake", "query", "-q", *(f"{lib}:static" for lib in reversed(libs))], cwd=ROOT, text=True,
    ).splitlines()
    with tempfile.TemporaryDirectory() as tmp:
        c, exe = Path(tmp) / "probe.c", Path(tmp) / "probe"
        if rc := run_step("native-driver", [*LEAN, "-c", str(c), "scripts/prototype_audit.lean"]):
            return rc
        if rc := run_step("native-link", ["leanc", "-o", str(exe), str(c), *archives]):
            return rc
        if rc := run_step("hsub", [str(exe), "hsub"]):
            return rc
        if rc := run_step("discovery", [str(exe), "discover"]):
            return rc
        return run_step("evm-bytes", [sys.executable, "scripts/check_evm_bytes.py", str(exe)])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="Run git hygiene, lakefile, doc-link, and elaborator-flag checks only (<2s).")
    parser.add_argument("--file", metavar="PATH", help="Run fast checks plus `lake lean PATH` with strict repo flags.")
    parser.add_argument("--leanchecker-only", action="store_true", help="Replay all built workspace modules once.")
    parser.add_argument("--skip-leanchecker", action="store_true", help="Skip kernel replay in full mode.")
    parser.add_argument("--profile", action="store_true", help="Report per-module timings, top declarations, and isolated peak RSS during kernel replay.")
    parser.add_argument("--prune-stale", action="store_true", help="Remove orphaned workspace build artifacts before building.")
    args = parser.parse_args()

    if sum([args.fast, args.file is not None, args.leanchecker_only]) > 1:
        parser.error("choose at most one of --fast, --file, or --leanchecker-only")

    if args.skip_leanchecker and args.leanchecker_only:
        parser.error("cannot both skip and require replay")
    if args.profile and (args.fast or args.file is not None or args.skip_leanchecker):
        parser.error("--profile requires kernel replay")
    libs, exes = check_lakefile() if args.leanchecker_only else run_fast_checks()
    if args.fast:
        return 0

    if args.prune_stale:
        prune_stale_artifacts()

    if args.file is not None:
        if not args.file.strip():
            parser.error("--file requires a non-empty Lean file path")
        resolved_path = Path(args.file).resolve()
        if rc := check_stale_oleans():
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
                *LEAN_FLAGS,
            ],
        )

    # Non-default executables also need an audited .olean, even when linking
    # their native dependencies is unnecessary for the workspace checks.
    builds: list[list[str]] = [[], *([bridge] for bridge in BRIDGES)]
    if exes:
        builds.append([f"+{m}:olean" for m in exes])
    if not args.leanchecker_only:
        for targets in builds:
            if rc := run_step("lake-build", ["lake", "build", *targets]):
                return rc
    if rc := check_stale_oleans():
        return rc
    for targets in builds:
        if rc := run_step("build-up-to-date", ["lake", "--no-build", "build", *targets]):
            return rc
    checker = [*LEAN, "--run", "scripts/check_axioms.lean"]
    if not args.leanchecker_only:
        if rc := run_step("check-axioms", [*checker, "--no-replay"]):
            return rc
    if not args.skip_leanchecker:
        replay_args = ["--profile", "--replay-only"] if args.profile else ["--replay-only"]
        if rc := run_step("kernel-replay", [*checker, *replay_args]):
            return rc
    if args.leanchecker_only:
        return 0
    if rc := check_membership(libs, exes):
        return rc
    if rc := run_step("stack", [*LEAN, "--run", "scripts/prototype_audit.lean", "stack"]):
        return rc
    if rc := run_step("stele-differential", [*LEAN, "--run", "scripts/stele_diff.lean"]):
        return rc
    if rc := native_probe([lib for lib in libs if lib not in BRIDGES]):
        return rc
    print("VERIFICATION PASSED (kernel replay SKIPPED)." if args.skip_leanchecker else "ALL VERIFICATION GATES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
