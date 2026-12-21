"""Stage on a checkout, then build and measure all three compilers on x86-64 Linux."""
import argparse
import csv
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
TASKS = ("counter", "peterson", "handoff", "checksum", "inbox", "stream", "ordinary_lock")
TOOLS = ("danger", "rattle", "rustc")


def stage(folder, tasks, cli):
    folder.mkdir(parents=True, exist_ok=True)
    shutil.copy2(__file__, folder / "compare.py")
    shutil.copy2(ROOT / "bench/parity.py", folder)
    shutil.copy2(ROOT / "scripts/rattle-build.sh", folder)
    for name in tasks:
        base = ROOT / "bench/agent" / name / name
        if not base.with_suffix(".rs").exists():
            base = ROOT / "bench/native" / name
        model = ROOT / "examples/peterson.dg" if name == "peterson" else base.with_suffix(".dg")
        subprocess.run([cli, "test", model], cwd=ROOT, check=True)
        # test generates the same native source alongside the model checker.
        shutil.copyfile(ROOT / "target/danger" / name / f"{name}.rs", folder / f"{name}_danger.rs")
        shutil.copyfile(base.with_suffix(".rs"), folder / f"{name}.rs")


def build(folder, tasks):
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        raise SystemExit("Rattle O3 requires an x86-64 Linux benchmark host")
    subprocess.run(["rustc", "-Vv"], check=True)
    failures = []
    for name in tasks:
        for tool in TOOLS:
            binary = f"{name}-{tool}"
            if tool == "rattle":
                cmd = ["bash", "rattle-build.sh", "--release", "--backend", "rattle-o3",
                       f"{name}.rs", binary]
            else:
                source = f"{name}_danger.rs" if tool == "danger" else f"{name}.rs"
                cmd = ["rustc", "--edition=2021", "-O", "-C", "strip=debuginfo",
                       "--crate-name", name, source, "-o", binary]
            (folder / binary).unlink(missing_ok=True)
            with (folder / f"{binary}.log").open("w") as log:
                result = subprocess.run(cmd, cwd=folder, stdout=log, stderr=log)
            if result.returncode:
                failures.append(binary)
            print(binary, result.returncode, flush=True)
    if failures:
        raise SystemExit(f"Build failures (see individual logs): {failures}")


def valid(name, lines):
    if name == "counter":
        if len(lines) != 2:
            return False
        seen = {i: int(n) for w, i, tag, n in map(str.split, lines)
                if w == "worker" and tag == "observed"}
        return set(seen) == {"0", "1"} and min(seen.values()) >= 2_000_000 and max(seen.values()) == 4_000_000
    if name == "checksum":
        if any(len(line.split()) != 6 or line.split()[4] != "observed" for line in lines):
            return False
        return (sorted(" ".join(line.split()[:4]) for line in lines) ==
                ["worker 0 digest 484845585", "worker 1 digest 963061703"]
                and max(int(line.split()[-1]) for line in lines) == 1_447_907_288)
    if name == "peterson":
        return sorted(lines) == [f"worker {i} entered the critical section 200000 times" for i in range(2)]
    return lines == [{"handoff": "sum 20000100000", "inbox": "sum 25493856",
                      "stream": "digest 9024581596163622560", "ordinary_lock": "count 2000000"}[name]]


def measure(folder, tasks, rounds, seed, csv_file, warmups):
    keys = [(name, tool) for name in tasks for tool in TOOLS]
    samples = {key: [] for key in keys}
    rng = random.Random(seed)
    for index in range(rounds + warmups):
        rng.shuffle(keys)
        for name, tool in keys:
            path = folder / f"{name}-{tool}"
            start = time.perf_counter_ns()
            out = subprocess.run([path], check=True, timeout=30, capture_output=True)
            elapsed = (time.perf_counter_ns() - start) / 1e6
            if not valid(name, out.stdout.decode().splitlines()):
                raise RuntimeError((path, out.stdout, out.stderr))
            if index >= warmups:
                samples[name, tool].append(elapsed)
    with csv_file.open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow([f"{n}-{t}" for n, t in samples])
        writer.writerows(zip(*samples.values()))
    for key, values in samples.items():
        print(*key, f"{statistics.median(values):.3f} ms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", choices=["stage", "build", "measure"])
    parser.add_argument("folder", type=Path)
    parser.add_argument("--tasks", nargs="+", choices=TASKS, default=TASKS)
    parser.add_argument("--cli", default="./danger")
    parser.add_argument("--rounds", type=int, default=100)
    parser.add_argument("--warmups", type=int, default=3)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--csv", type=Path, default=Path("comparison.csv"))
    parser.add_argument("--defer-parity", action="store_true",
                        help="collect partial rounds for an aggregate check by bench-quiet.sh")
    args = parser.parse_args()
    if args.rounds < 1 or args.warmups < 0 or len(set(args.tasks)) != len(args.tasks):
        parser.error("provide positive rounds, nonnegative warmups and distinct tasks")
    folder = args.folder.resolve()
    if args.step == "stage":
        stage(folder, args.tasks, args.cli)
    elif args.step == "build":
        build(folder, args.tasks)
    else:
        measure(folder, args.tasks, args.rounds, args.seed, args.csv, args.warmups)
        if not args.defer_parity:
            import parity
            with args.csv.open(newline="") as results:
                if not parity.check(results):
                    raise SystemExit(1)
