#!/usr/bin/env python3
"""Run `lake build`, or the check of one file, under an aggregate memory cap and wall-clock
timeout.

Monitors the entire process group (lake + all child lean/clang processes) so a
runaway elaboration cannot OOM the machine or leave orphaned Lean processes.
On macOS, reads per-process memory via `libSystem.B.dylib`'s `proc_pid_rusage`
(which works even when `ps -o rss` reports `requires entitlement`); on Linux,
reads `/proc/<pid>/statm`.

The group is killed above the memory cap, above the timeout, when its memory cannot be read
for two seconds, and when this script receives SIGTERM, SIGHUP, or SIGINT (a caller's own
timeout). `timeout N lake env lean FILE` kills `lake` only and leaves `lean` running, and
`lean -M` and `ulimit -v` do not cap memory on macOS; Lean's heartbeat limit does not bound
memory either.

`--lean FILE` checks one file with `lake env lean FILE` (default cap 1.2 GB: a check module of
this repository takes 0.3 to 0.6 GB, so a run above the cap has a construction that explodes).

Examples:
  python3 scripts/guarded_build.py
  python3 scripts/guarded_build.py Sonatina Frontend --threads 3 --max-gb 3.5
  python3 scripts/guarded_build.py --timeout 300 Sonatina.Checks.EvmVerifiedOperations
  python3 scripts/guarded_build.py --lean Sonatina/Checks/EvmLower.lean --timeout 120
"""

from __future__ import annotations

import argparse
import ctypes
import os
import resource
import signal
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

if sys.platform == "darwin":
    _LIBSYSTEM = ctypes.CDLL("/usr/lib/libSystem.B.dylib")

    class _RUsageInfoV2(ctypes.Structure):
        _fields_ = [
            ("ri_uuid", ctypes.c_uint8 * 16),
            ("ri_user_time", ctypes.c_uint64),
            ("ri_system_time", ctypes.c_uint64),
            ("ri_pkg_idle_wkups", ctypes.c_uint64),
            ("ri_interrupt_wkups", ctypes.c_uint64),
            ("ri_pageins", ctypes.c_uint64),
            ("ri_wired_size", ctypes.c_uint64),
            ("ri_resident_size", ctypes.c_uint64),
            ("ri_phys_footprint", ctypes.c_uint64),
            ("ri_proc_start_abstime", ctypes.c_uint64),
            ("ri_proc_exit_abstime", ctypes.c_uint64),
            ("ri_child_user_time", ctypes.c_uint64),
            ("ri_child_system_time", ctypes.c_uint64),
            ("ri_child_pkg_idle_wkups", ctypes.c_uint64),
            ("ri_child_interrupt_wkups", ctypes.c_uint64),
            ("ri_child_pageins", ctypes.c_uint64),
            ("ri_child_elapsed_abstime", ctypes.c_uint64),
            ("ri_diskio_bytesread", ctypes.c_uint64),
            ("ri_diskio_byteswritten", ctypes.c_uint64),
        ]

    _RUSAGE_INFO_V2 = 2


def pid_memory_bytes(pid: int) -> int:
    """Return resident/physical memory in bytes for `pid`, or 0 if unavailable."""
    if sys.platform == "darwin":
        ru = _RUsageInfoV2()
        if _LIBSYSTEM.proc_pid_rusage(pid, _RUSAGE_INFO_V2, ctypes.byref(ru)) == 0:
            return int(ru.ri_phys_footprint or ru.ri_resident_size)
        return 0
    try:
        statm = Path(f"/proc/{pid}/statm").read_text().split()
        if len(statm) >= 2:
            return int(statm[1]) * os.sysconf("SC_PAGE_SIZE")
    except OSError:
        pass
    return 0


def process_group_stats(pgid: int) -> tuple[int, int, int]:
    """Return (total_mem_bytes, proc_count, lean_process_count) for processes in `pgid`."""
    try:
        out = subprocess.check_output(
            ["ps", "-eo", "pid=,pgid=,comm="],
            text=True,
            stderr=subprocess.DEVNULL,
        )
    except (subprocess.SubprocessError, OSError):
        return 0, 0, 0
    total_bytes = 0
    proc_count = 0
    lean_count = 0
    for line in out.splitlines():
        parts = line.strip().split(None, 2)
        if len(parts) < 3:
            continue
        try:
            pid = int(parts[0])
            proc_pgid = int(parts[1])
        except ValueError:
            continue
        if proc_pgid == pgid:
            proc_count += 1
            total_bytes += pid_memory_bytes(pid)
            if os.path.basename(parts[2]) == "lean":
                lean_count += 1
    return total_bytes, proc_count, lean_count


def kill_group(pgid: int, leader: subprocess.Popen | None = None) -> None:
    """Terminate the entire process group cleanly, escalating to SIGKILL if needed.

    `leader` is the process that leads the group; it is reaped while the group ends, so that
    it does not count as a live member. On macOS `killpg` gives `PermissionError` for a group
    whose remaining members have all exited, so that error means the group is gone."""
    try:
        os.killpg(pgid, signal.SIGTERM)
    except (ProcessLookupError, PermissionError):
        return
    deadline = time.monotonic() + 3.0
    while time.monotonic() < deadline:
        if leader is not None:
            leader.poll()
        _, procs, _ = process_group_stats(pgid)
        if procs == 0:
            return
        time.sleep(0.1)
    try:
        os.killpg(pgid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def format_bytes(num_bytes: int) -> str:
    gb = num_bytes / (1024 ** 3)
    if gb >= 1.0:
        return f"{gb:.2f} GB"
    return f"{num_bytes / (1024 ** 2):.1f} MB"


def main() -> int:
    parser = argparse.ArgumentParser(description="Memory- and time-guarded `lake build`.")
    parser.add_argument("targets", nargs="*", help="Optional Lake build targets (default: all defaultTargets).")
    parser.add_argument("--threads", "-j", type=int, default=3,
                        help="LEAN_NUM_THREADS for parallel compilation (default: 3).")
    parser.add_argument("--lean", metavar="FILE",
                        help="Check one file with `lake env lean FILE` in place of `lake build`.")
    parser.add_argument("--root", metavar="DIR",
                        help="With --lean: the package root of FILE (`lean --root=DIR`), for a "
                             "module outside the libraries; DIR/out is added to LEAN_PATH.")
    parser.add_argument("--olean", metavar="OUT",
                        help="With --lean: write the compiled module to OUT (`lean -o OUT`).")
    parser.add_argument("--max-gb", type=float, default=None,
                        help="Aggregate memory limit in GiB across the process group "
                             "(default: 3.5 for a build, 1.2 with --lean).")
    parser.add_argument("--timeout", type=int, default=600,
                        help="Wall-clock timeout in seconds (default: 600).")
    parser.add_argument("--poll", type=float, default=0.25,
                        help="Memory polling interval in seconds (default: 0.25).")
    parser.add_argument("--wfail", action="store_true",
                        help="Pass --wfail to `lake` so any warning fails the build.")
    args = parser.parse_args()

    if args.lean is not None and args.targets:
        parser.error("give build targets or --lean FILE, not both")
    if args.max_gb is None:
        args.max_gb = 1.2 if args.lean is not None else 3.5
    max_bytes = int(args.max_gb * (1024 ** 3))
    if args.lean is None and (args.root is not None or args.olean is not None):
        parser.error("--root and --olean need --lean FILE")
    if args.lean is not None:
        cmd = ["lake", "env", "lean"]
        if args.root is not None:
            cmd.append(f"--root={args.root}")
        if args.olean is not None:
            Path(args.olean).parent.mkdir(parents=True, exist_ok=True)
            cmd.extend(["-o", args.olean])
        cmd.append(args.lean)
    else:
        cmd = ["lake"]
        if args.wfail:
            cmd.append("--wfail")
        cmd.append("build")
        cmd.extend(args.targets)

    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.threads)
    if args.root is not None:
        extra = str((ROOT / args.root / "out").resolve())
        env["LEAN_PATH"] = extra + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")

    started = time.monotonic()
    peak_mem = 0
    peak_lean = 0
    killed_reason: str | None = None

    proc = subprocess.Popen(
        cmd,
        cwd=ROOT,
        env=env,
        start_new_session=True,
    )
    pgid = proc.pid

    def stop_on_signal(signum: int, _frame: object) -> None:
        kill_group(pgid, proc)
        sys.exit(128 + signum)

    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, stop_on_signal)

    unreadable_since: float | None = None

    try:
        while True:
            ret = proc.poll()
            mem, _, lean_cnt = process_group_stats(pgid)
            if mem > peak_mem:
                peak_mem = mem
            if lean_cnt > peak_lean:
                peak_lean = lean_cnt
            if ret is not None:
                break
            elapsed = time.monotonic() - started
            if mem == 0:
                if unreadable_since is None:
                    unreadable_since = time.monotonic()
                elif time.monotonic() - unreadable_since > 2.0:
                    killed_reason = "memory of the process group cannot be read"
                    kill_group(pgid, proc)
                    proc.wait()
                    break
            else:
                unreadable_since = None
            if mem > max_bytes:
                killed_reason = f"memory limit exceeded ({format_bytes(mem)} > {args.max_gb:.2f} GB)"
                kill_group(pgid, proc)
                proc.wait()
                break
            if elapsed > args.timeout:
                killed_reason = f"timeout exceeded ({elapsed:.1f}s > {args.timeout}s)"
                kill_group(pgid, proc)
                proc.wait()
                break
            time.sleep(args.poll)
    except KeyboardInterrupt:
        killed_reason = "interrupted"
        kill_group(pgid, proc)
        proc.wait()
        return 130

    # `peak_mem` is the polled sum over the group, the number the cap applies to (on macOS the
    # private memory, which leaves out the mapped `.olean` files). `max_child_rss` is the
    # largest resident size of one child, mapped files included; it is there for a run that
    # ends between two polls.
    child_ru = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    child_bytes = child_ru * (1 if sys.platform == "darwin" else 1024)
    measured = f"peak_mem={format_bytes(peak_mem)} max_child_rss={format_bytes(child_bytes)}"

    wall = time.monotonic() - started
    if killed_reason is not None:
        print(
            f"[guarded_build] KILLED: {killed_reason} | wall={wall:.1f}s {measured} peak_lean={peak_lean}",
            file=sys.stderr,
        )
        return 137 if "memory" in killed_reason else 124

    rc = proc.returncode
    status = "OK" if rc == 0 else f"FAIL (exit {rc})"
    print(
        f"[guarded_build] {status} | wall={wall:.1f}s {measured} peak_lean={peak_lean} threads={args.threads}"
    )
    return rc


if __name__ == "__main__":
    sys.exit(main())
