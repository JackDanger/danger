"""Check the samples, then report per-build medians in milliseconds."""
import csv
import math
import re
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
CASES = ("compress-1", "compress-6", "decompress")
STREAMS = ("silesia-alt", "logs", "mixed", "floats", "columnar")
LINUX = ("main", "stock", "rattle", "llvm")
MAC = ("cargo+danger", "rattle")


def report(file, workers, rounds, labels, cases):
    with (HERE / file).open(newline="") as source:
        rows = list(csv.DictReader(source))
    assert len(rows) == len(cases) * rounds * len(labels), file
    assert {row["workers"] for row in rows} == {str(workers)}, file
    print(file, *labels)
    for case in cases:
        selected = [row for row in rows if row["workload"] == case]
        digests = {row["validated_sha256"] for row in selected}
        assert len(digests) == 1 and re.fullmatch("[a-f0-9]{64}", digests.pop()), case
        for number in range(1, rounds + 1):
            sample = [row for row in selected if int(row["round"]) == number]
            assert sorted(row["build"] for row in sample) == sorted(labels), (case, number)
            assert sorted(int(row["position"]) for row in sample) == list(range(1, len(labels) + 1))
        times = {}
        for label in labels:
            samples = [float(row["wall_ms"]) for row in selected if row["build"] == label]
            assert len(samples) == rounds and all(math.isfinite(t) and t > 0 for t in samples)
            times[label] = median(samples)
        comparison = ""
        if "llvm" in times:
            comparison = f"{100 * (times['llvm'] / times['stock'] - 1):+.2f}% LLVM vs stock"
        print(f"  {case:12}", *(f"{t:8.2f}" for t in times.values()), comparison)


if __name__ == "__main__":
    for n, count in ((8, 25), (4, 15), (1, 13)):
        report(f"linux-{n}.csv", n, count, LINUX, CASES)
    for n, count in ((8, 19), (1, 13)):
        report(f"linux-streams{n}.csv", n, count, LINUX, STREAMS)
    for n, count in ((8, 13), (4, 7), (1, 7)):
        report(f"mac-{n}.csv", n, count, MAC, CASES)
