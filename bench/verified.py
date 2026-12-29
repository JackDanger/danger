"""Compare whole-program LLVM verdicts and rustc on the same release inputs."""

import csv
import re
import sys
from decimal import Decimal
from pathlib import Path
from statistics import median

BUILDS = ("llvm-verified", "rustc")
SCALE = {"s": 1000, "ms": 1, "µs": Decimal("0.001"), "ns": Decimal("0.000001")}


def sample(base):
    if Path(f"{base}.status").read_text().strip() != "0":
        raise ValueError(f"{base.name} did not exit successfully")
    stdout = Path(f"{base}.out").read_bytes()
    if not stdout:
        raise ValueError(f"{base.name} reported no result")
    stderr = Path(f"{base}.err").read_text()
    matches = re.findall(r"finished in ([0-9]+(?:\.[0-9]+)?)(µs|ms|s|ns)$", stderr, re.M)
    if len(matches) != 1:
        raise ValueError(f"{base.name} needs exactly one finishing time")
    duration, unit = matches[0]
    elapsed = Decimal(duration) * SCALE[unit]
    if elapsed <= 0:
        raise ValueError(f"{base.name} has an invalid finishing time")
    return stdout, elapsed


def report(work, rounds, names):
    if rounds < 1 or not names or len(set(names)) != len(names):
        raise ValueError("need a positive round count and distinct benchmark names")
    rows = []
    passed = True
    print(f"{'benchmark':20} {'verified ms':>12} {'rustc ms':>12} {'ratio':>9}")
    for name in names:
        provenance = (work / "out" / f"{name}.provenance").read_text().splitlines()
        if [line for line in provenance if line.startswith("axioms ")] != ["axioms none"]:
            raise ValueError(f"{name} needs a verdict with no axioms")
        reference = None
        times = []
        for i in range(1, rounds + 1):
            pair = []
            for build in BUILDS:
                base = work / "out" / f"{name}.{build}.{i}"
                output, elapsed = sample(base)
                if reference is None:
                    reference = output
                if output != reference:
                    raise ValueError(f"{base.name} printed a different result")
                pair.append(elapsed)
            times.append(pair)
            rows.append((name, i, *pair))
        verified, rustc = map(median, zip(*times))
        slower = verified > rustc
        passed &= not slower
        flag = " SLOWER" if slower else ""
        print(f"{name:20} {verified:12.3f} {rustc:12.3f} {verified/rustc:8.3f}x{flag}")
    with (work / "times.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("benchmark", "round", "verified_ms", "rustc_ms"))
        writer.writerows(rows)
    return passed


if __name__ == "__main__":
    try:
        sys.exit(0 if report(Path(sys.argv[1]), int(sys.argv[2]), sys.argv[3:]) else 1)
    except (OSError, ValueError) as error:
        sys.exit(f"invalid benchmark run: {error}")
