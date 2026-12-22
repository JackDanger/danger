"""Check the interleaved gzippy runs and print per-workload median times."""
import csv
import math
import re
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
SOURCE = "028bd002c89c9a909ccdbc2af0a223de285348edb014ccc8e27d297f52cb410f"
CASES = ("compress-1", "compress-6", "decompress")
BUILDS = ("before", "rustc", "rattle", "danger-llvm")
PROBE_BUILDS = ("rustc", "rattle", "danger-llvm", "probe")
LEVEL6_ONE = "febbcf23e7d3425352f210b60f8d7753394606118eb018d6c2ceaba5cf8bde4c"


def read_samples(path, workers, *, probe=False):
    labels = BUILDS + (("previous-llvm", "main") if workers == 8 else ())
    cases = CASES
    if probe:
        labels, cases = PROBE_BUILDS, ("compress-6",)
    rounds = 24 if workers == 8 else 8
    samples = defaultdict(dict)
    positions = Counter()
    occupied = set()
    hashes = {}
    with path.open(newline="") as data:
        for row in csv.DictReader(data):
            case, label = row["workload"], row["build"]
            i, j = int(row["round"]), int(row["position"])
            ms, cpu = float(row["wall_ms"]), float(row["cpu_ms"])
            key = case, label
            slot = case, i, j
            if (int(row["workers"]) != workers or case not in cases or label not in labels
                    or not 1 <= i <= rounds or not 1 <= j <= len(labels)
                    or i in samples[key] or slot in occupied
                    or not all(math.isfinite(t) and t > 0 for t in (ms, cpu))):
                raise ValueError(f"Invalid or duplicate run in {path}: {row}")
            digest = row["validated_sha256"]
            if not re.fullmatch("[a-f0-9]{64}", digest) or hashes.setdefault(case, digest) != digest:
                raise ValueError(f"Inconsistent output for {case} in {path}")
            occupied.add(slot)
            positions[case, label, j] += 1
            samples[key][i] = ms
    if "decompress" in cases and hashes.get("decompress") != SOURCE:
        raise ValueError(f"Missing or incorrect decoded bytes in {path}")
    if workers == 1 and hashes.get("compress-6") != LEVEL6_ONE:
        raise ValueError(f"Different level 6 gzip stream in {path}")
    for case in cases:
        for label in labels:
            if any(positions[case, label, j] != rounds // len(labels)
                   for j in range(1, len(labels) + 1)):
                raise ValueError(f"Incomplete or unbalanced order for {case} {label} in {path}")
    return samples, labels


def report(workers):
    samples, labels = read_samples(HERE / f"workers-{workers}.csv", workers)
    for case in CASES:
        times = {b: median(samples[case, b].values()) for b in labels}
        print(f"{workers} {'worker' if workers == 1 else 'workers'}, {case}, median ms")
        print("  " + "  ".join(f"{b} {v:,.2f}" for b, v in times.items()))
        for baseline in ("before", "rustc", "rattle", "previous-llvm", "main"):
            if baseline not in labels:
                continue
            ratios = [samples[case, "danger-llvm"][i] / ms
                      for i, ms in samples[case, baseline].items()]
            ratio = times["danger-llvm"] / times[baseline]
            wins = sum(r < 1 for r in ratios)
            print(f"  LLVM vs {baseline}: time {ratio - 1:+.1%}, throughput {1/ratio:.3f}x, "
                  f"paired {median(ratios)-1:+.1%}, {wins}/{len(ratios)} wins")


def counters(filename="level6-one.csv", labels=BUILDS):
    columns = ("instructions:u", "cycles:u", "branches:u", "branch-misses:u", "cache-misses:u")
    samples = defaultdict(dict)
    positions = defaultdict(set)
    occupied = set()
    with (HERE / filename).open(newline="") as data:
        for row in csv.DictReader(data):
            i, j, label = int(row["round"]), int(row["position"]), row["build"]
            counts = [int(row[key]) for key in columns]
            if (label not in labels or i not in range(1, 5) or j not in range(1, 5)
                    or (i, j) in occupied or i in samples[label] or j in positions[label]
                    or min(counts) <= 0):
                raise ValueError(f"Invalid counter run: {row}")
            samples[label][i] = counts
            occupied.add((i, j))
            positions[label].add(j)
    if len(occupied) != 16:
        raise ValueError("Incomplete performance counters")
    print("Level 6, one worker, median user-space counts")
    print(*columns)
    for label in labels:
        print(label, *(f"{median(v):,.0f}" for v in zip(*samples[label].values())))


def pointer_probe():
    samples, labels = read_samples(HERE / "pointer-times.csv", 1, probe=True)
    runs = {label: samples["compress-6", label] for label in labels}
    times = {label: median(run.values()) for label, run in runs.items()}
    print("Level 6 pointer experiment, one worker, median ms")
    print("  ".join(f"{b} {ms:,.2f}" for b, ms in times.items()))
    ratios = [runs["probe"][i] / ms for i, ms in runs["danger-llvm"].items()]
    print(f"Direct vs delta: time {times['probe']/times['danger-llvm']-1:+.2%}, "
          f"paired {median(ratios)-1:+.2%}, {sum(r < 1 for r in ratios)}/{len(ratios)} wins")
    counters("pointer-counts.csv", labels)


def profiles():
    expected = {(n, b) for n in (1, 8) for b in BUILDS if b != "before"}
    print("Level 6, share of user-space cycle samples in the hot function")
    with (HERE / "level6-samples.csv").open(newline="") as data:
        for row in csv.DictReader(data):
            key = int(row["workers"]), row["build"]
            address, length = int(row["address"], 16), int(row["code_bytes"])
            hits, total = int(row["samples_in_function"]), int(row["all_samples"])
            if (key not in expected or not row["symbol"] or not 0 < hits <= total
                    or not 0 < address < address + length <= 2**64):
                raise ValueError(f"Invalid or duplicate cycle profile: {row}")
            expected.remove(key)
            print(*key, row["symbol"], f"{hits / total:.1%}")
    if expected:
        raise ValueError(f"Missing cycle profiles: {sorted(expected)}")


def build_times(path):
    """Validate the alternating pairs and the executable from every invocation."""
    tools = ("cargo", "danger")
    rounds = {"clean": 4, "steady": 60}
    samples = defaultdict(dict)
    binaries = set()
    with path.open(newline="") as data:
        for row in csv.DictReader(data):
            kind, tool = row["kind"], row["tool"]
            i, pos = int(row["round"]), int(row["position"])
            ms, size = float(row["wall_ms"]), int(row["size"])
            order = tools if i % 2 else tools[::-1]
            if (kind not in rounds or not 1 <= i <= rounds[kind] or pos not in (1, 2)
                    or order[pos - 1] != tool or i in samples[kind, tool]
                    or not math.isfinite(ms) or ms <= 0 or size <= 0
                    or not re.fullmatch("[a-f0-9]{64}", row["sha256"])):
                raise ValueError(f"Invalid or duplicate build: {row}")
            samples[kind, tool][i] = ms
            binaries.add((row["sha256"], size))
    if len(binaries) != 1:
        raise ValueError("Expected a single executable hash and size across builds")
    print("M1 Pro executable SHA-256 and bytes", *binaries.pop())
    for kind, count in rounds.items():
        cargo, danger = (samples[kind, t] for t in tools)
        if len(cargo) != count or len(danger) != count:
            raise ValueError(f"Incomplete {kind} build comparison")
        diff = median(danger[i] - cargo[i] for i in cargo)
        print(f"{kind}, {count} pairs, median ms: Cargo {median(cargo.values()):,.2f}, "
              f"Danger {median(danger.values()):,.2f}, paired difference {diff:+,.2f}")


if __name__ == "__main__":
    for n in (1, 4, 8):
        report(n)
    counters()
    profiles()
    pointer_probe()
    build_times(HERE / "build-macos.csv")
