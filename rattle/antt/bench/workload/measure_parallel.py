#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Measure what the parallel checker's pool buys (docs/parallelism.md, stage two).
For each input file and each
thread count N it runs `antt check --timings -j N FILE` RUNS times and reports medians of: the
process's wall time (measured around the subprocess), and from the binary's own summary line the
load's wall, preparing (Phase A, one thread), checking (Phase B), threads that took part, the
summed per-item check time, the critical path, and peak RSS. Inputs are the workload files, the
generated ones (renamed copies of All.core.antt, fans, a wide data type) and two tiny fixtures.
Thread counts are interleaved within each round so that drift on a shared machine spreads evenly.

    python3 bench/workload/measure_parallel.py BIN [--runs 7] [--threads 1,2,4,8,16,32]
        [--old OLD_BIN] [--out results.tsv]

OLD_BIN, if given, is a binary without the pool (part B's): its process wall is reported under
N = 0 for the same files, the baseline for "what does having a pool at all cost a small file".
Nothing here is part of the gate.
"""

import argparse
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent  # bench/workload
ROOT = HERE.parent.parent  # the antt workspace

SUMMARY = re.compile(
    r": ([\d.]+) ms wall — prepared in ([\d.]+) ms; checked in ([\d.]+) ms by (\d+) thread\(s\) "
    r"\((\d+) of \d+ helpers started\) \(Σ check ([\d.]+) ms, ×[\d.]+ of wall; "
    r"critical path ([\d.]+) ms\); peak RSS (\d+) MB"
)


def inputs(tmp: Path) -> list[tuple[str, Path]]:
    gen = HERE / "gen"
    subprocess.run(
        [sys.executable, str(HERE / "assemble.py")], check=True, capture_output=True
    )
    allf = HERE / "All.core.antt"
    files: list[tuple[str, Path]] = []
    for name in ("Path", "Nat", "GroupoidLaws", "HLevels", "List"):
        files.append((f"workload/{name}", HERE / f"{name}.core.antt"))
    files.append(("workload/All", allf))
    for k in (2, 4, 8, 16):
        p = tmp / f"Copies{k}.core.antt"
        p.write_bytes(
            subprocess.run(
                [sys.executable, str(gen / "copies.py"), str(allf), str(k)],
                check=True,
                capture_output=True,
            ).stdout
        )
        files.append((f"All×{k}", p))
    for n in (256, 1024, 4096):
        p = tmp / f"Fan{n}.core.antt"
        p.write_bytes(
            subprocess.run(
                [sys.executable, str(gen / "fan.py"), str(n)],
                check=True,
                capture_output=True,
            ).stdout
        )
        files.append((f"Fan{n}", p))
    p = tmp / "Wide800.core.antt"
    p.write_bytes(
        subprocess.run(
            [sys.executable, str(ROOT / "bench" / "wide-data.py"), "800"],
            check=True,
            capture_output=True,
        ).stdout
    )
    files.append(("Wide800", p))
    files.append(("fixture/Nat", ROOT / "fixtures/accept/signatures/Nat.core.antt"))
    files.append(("fixture/Torus", ROOT / "fixtures/accept/hits/Torus.core.antt"))
    return files


def run_once(
    bin_: str, j: int | None, f: Path
) -> tuple[float, tuple[float, ...] | None, int]:
    cmd = [bin_, "check", "--timings"] + (["-j", str(j)] if j else []) + [str(f)]
    t0 = time.perf_counter()
    r = subprocess.run(cmd, capture_output=True, text=True)
    proc_ms = (time.perf_counter() - t0) * 1e3
    if r.returncode != 0:
        sys.exit(f"{' '.join(cmd)} exited {r.returncode}:\n{r.stderr[-2000:]}")
    items = sum(1 for line in r.stdout.splitlines()[1:] if line.strip())
    if j is None:
        return proc_ms, None, items
    m = SUMMARY.search(r.stderr)
    if m is None:
        sys.exit(f"{' '.join(cmd)}: no --timings summary line in:\n{r.stderr[-1000:]}")
    return proc_ms, tuple(float(x) for x in m.groups()), items


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("bin")
    ap.add_argument("--old")
    ap.add_argument("--runs", type=int, default=7)
    ap.add_argument("--threads", default="1,2,4,8,16,32")
    ap.add_argument("--out", default="-")
    a = ap.parse_args()
    threads = [int(x) for x in a.threads.split(",")]
    out = sys.stdout if a.out == "-" else open(a.out, "w")
    cols = "file items threads runs proc_ms wall_ms prep_ms check_ms used_threads started sum_check_ms crit_ms rss_mb"
    print("\t".join(cols.split()), file=out, flush=True)
    with tempfile.TemporaryDirectory() as td:
        for label, f in inputs(Path(td)):
            configs: list[tuple[str, int | None]] = [(a.bin, j) for j in threads]
            if a.old:
                configs.append((a.old, None))
            samples: dict[tuple[str, int | None], list] = {c: [] for c in configs}
            items = 0
            for _ in range(a.runs):
                for c in configs:
                    proc, summ, items = run_once(c[0], c[1], f)
                    samples[c].append((proc, summ))
            for (b, j), s in samples.items():

                def med(k: int, s: list = s) -> float:
                    return (
                        statistics.median(x[1][k] for x in s)
                        if s[0][1]
                        else float("nan")
                    )

                row = [
                    label,
                    items,
                    0 if b == a.old else j,
                    a.runs,
                    f"{statistics.median(x[0] for x in s):.2f}",
                    f"{med(0):.2f}",
                    f"{med(1):.2f}",
                    f"{med(2):.2f}",
                    f"{med(3):.0f}",
                    f"{med(4):.0f}",
                    f"{med(5):.2f}",
                    f"{med(6):.2f}",
                    f"{med(7):.0f}",
                ]
                print("\t".join(str(x) for x in row), file=out, flush=True)


if __name__ == "__main__":
    main()
