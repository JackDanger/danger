#!/usr/bin/env python3
"""Times `danger prove --fresh` and `danger prove --check` for the large examples, each from an empty cache.

usage: python3 scripts/bench-prove.py DANGER [OTHER_DANGER] [--rounds N] [--models M1 M2 ...]

With two binaries they take turns, so that both meet the same load. DANGER_HOME must be the tree that they were built from.
Prints the best of the rounds, the CPU time, the exit code and the length of the proof, which must not change.
"""

import argparse
import os
import resource
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODELS = ["paxos", "two_phase_commit", "mpmc_queue", "gzippy_ring", "termination"]


def timed(command, folder, env):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    code = subprocess.run(command, cwd=folder, env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=600).returncode
    wall = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return wall, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime, code


def once(danger, model):
    with tempfile.TemporaryDirectory() as folder:
        shutil.copy(ROOT / "examples" / f"{model}.dg", folder)
        found = []
        for how in ["--fresh", "--check"]:
            env = dict(os.environ, DANGER_SHARED_DIR=f"{folder}/shared{how}", DANGER_TARGET_DIR=f"{folder}/target{how}")
            env.setdefault("DANGER_HOME", str(ROOT))
            found.append(timed([danger, "prove", f"{model}.dg", how], folder, env))
        proof = Path(folder, f"{model}.proof")
        return found, proof.stat().st_size if proof.exists() else 0


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("danger", nargs="+", type=os.path.abspath)
    args.add_argument("--rounds", type=int, default=2)
    args.add_argument("--models", nargs="+", default=MODELS)
    args = args.parse_args()
    print(f"{os.cpu_count()} CPUs, load {os.getloadavg()[0]:.1f}")
    for model in args.models:
        runs = {danger: [] for danger in args.danger}
        for _ in range(args.rounds):
            for danger in args.danger:
                runs[danger].append(once(danger, model))
        for danger, all_runs in runs.items():
            (find, work, code), (check, check_work, checked) = (min(r[0][k] for r in all_runs) for k in (0, 1))
            size = {r[1] for r in all_runs}
            print(f"{model:18} find {find:5.1f} s ({work:5.1f} CPU, exit {code})  check {check:5.2f} s ({check_work:4.1f} CPU, exit {checked})  proof {size}  {danger}", flush=True)
    print(f"load {os.getloadavg()[0]:.1f} at the end")


if __name__ == "__main__":
    main()
