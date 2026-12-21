"""Reject a measured slowdown against either compiler. No rounding or tolerance."""
import csv
import math
import statistics
import sys

TOOLS = ("danger", "rattle", "rustc")


def check(stream):
    rows = csv.reader(stream)
    header = next(rows, [])
    tasks = [key.removesuffix("-danger") for key in header if key.endswith("-danger")]
    expected = {f"{task}-{tool}" for task in tasks for tool in TOOLS}
    if not tasks or set(header) != expected or len(header) != len(expected):
        raise ValueError("expected one Danger, Rattle and rustc column per workload")
    samples = {key: [] for key in header}
    for row in rows:
        for key, value in zip(header, row, strict=True):
            ms = float(value)
            if not math.isfinite(ms) or ms <= 0:
                raise ValueError(f"invalid time for {key}")
            samples[key].append(ms)
    if not samples[header[0]]:
        raise ValueError("no measured rounds")
    passed = True
    for task in tasks:
        times = {tool: statistics.median(samples[f"{task}-{tool}"]) for tool in TOOLS}
        best = min(TOOLS[1:], key=times.get)
        delta = times["danger"] / times[best] - 1
        ok = times["danger"] <= times[best]
        passed &= ok
        print("PASS" if ok else "FAIL", task,
              *(f"{k}={v:.6f}" for k, v in times.items()), f"vs {best} {delta:+.3%}")
    return passed


if __name__ == "__main__":
    with open(sys.argv[1], newline="") as source:
        sys.exit(0 if check(source) else 1)
