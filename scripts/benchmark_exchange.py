#!/usr/bin/env python3
"""Run after lake build Sonatina.Analysis.Exchange from the repository root."""

import json
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory


with TemporaryDirectory() as tmp:
    c = Path(tmp) / "probe.c"
    exe = Path(tmp) / "probe"
    run(["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DwarningAsError=true", "-c", c, "scripts/benchmark_exchange.lean"], check=True)
    ir = Path(".lake/build/ir")
    build = json.loads((ir / "Sonatina/Analysis/Exchange.setup.json").read_text())
    sources = [ir / (mod.replace(".", "/") + ".c")
               for mod in [build["name"], *build["importArts"]]]
    run(["leanc", "-O3", "-o", exe, c, *sources], check=True)

    times = {}
    for _ in range(5):
        sample = run([exe], text=True, capture_output=True)
        if sample.returncode or sample.stderr.splitlines() != ["fresh left arm"] * 6:
            raise SystemExit(f"Unexpected native diagnostics\n{sample.stderr[:500]}")
        for row in sample.stdout.splitlines()[1:]:
            depth, size, phase, count, ns, alloc = row.split()
            times.setdefault((depth, size, phase, count, alloc), []).append(int(ns))
    if len(times) != 18 or any(len(t) != 5 for t in times.values()):
        raise SystemExit("Incomplete measurements or inconsistent allocation counts")
    print("depth left_size phase iterations median_total_ns small_allocations")
    for (depth, size, phase, count, alloc), values in times.items():
        print(depth, size, phase, count, median(values), alloc)
