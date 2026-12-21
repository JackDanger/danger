"""Measure native code generation. Run from the repository root."""
import argparse
import csv
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--danger", default="./danger")
parser.add_argument("--before", help="optional older Danger executable")
parser.add_argument("--csv", type=Path, help="write all measured times in milliseconds")
parser.add_argument("--task", choices=("inbox", "ordinary_lock", "stream"), help="time only one workload")
args = parser.parse_args()
root = Path(__file__).resolve().parent
expected = {"inbox": b"sum 25493856", "ordinary_lock": b"count 2000000", "stream": b"digest 9024581596163622560"}

with tempfile.TemporaryDirectory() as tmp:
    programs = {}

    def build(task, label, command):
        name = f"{task}-{label}"
        binary = Path(tmp) / name
        subprocess.run([*command, binary], check=True)
        programs[name] = (binary, expected[task])

    for task in ([args.task] if args.task else expected):
        source = root / f"{task}.dg"
        subprocess.run([args.danger, "test", source], check=True)
        for label, compiler in [("before", args.before), ("danger", args.danger)]:
            if compiler:
                build(task, label, [compiler, "build", source, "--release", "--backend", "rustc", "--output"])
        rust = ["rustc", "-O", root / f"{task}.rs"]
        if task == "inbox":
            build(task, "channel", [*rust, "-o"])
            for mode in ("local", "direct"):
                build(task, mode, [*rust, "--cfg", mode, "-o"])
        else:
            build(task, "rust", [*rust, "-o"])
            if task == "ordinary_lock":
                build(task, "hoisted", [*rust, "--cfg", "hoisted", "-o"])

    order = list(programs)
    rng = random.Random(42)
    samples = {key: [] for key in order}
    for i in range(103):
        rng.shuffle(order)
        for name in order:
            binary, want = programs[name]
            start = time.perf_counter_ns()
            result = subprocess.run([binary], capture_output=True, check=True, timeout=15)
            ms = (time.perf_counter_ns() - start) / 1e6
            if result.stdout.strip() != want:
                raise RuntimeError((name, result.stdout, result.stderr))
            if i >= 3:
                samples[name].append(ms)
    for name, times in samples.items():
        print(f"{name}: {statistics.median(times):.3f} ms")
    if args.csv:
        with args.csv.open("w", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(samples)
            writer.writerows(zip(*samples.values()))
