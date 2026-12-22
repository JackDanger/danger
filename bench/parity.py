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
    tools = TOOLS + ("dgo3",) if any(k.endswith("-dgo3") for k in header) else TOOLS
    expected = {f"{task}-{tool}" for task in tasks for tool in tools}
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
        times = {tool: statistics.median(samples[f"{task}-{tool}"]) for tool in tools}
        best = min(TOOLS[1:], key=times.get)
        for candidate in ("danger", "dgo3"):
            if candidate not in times:
                continue
            delta = times[candidate] / times[best] - 1
            ok = times[candidate] <= times[best]
            passed &= ok
            print("PASS" if ok else "FAIL", task, f"{candidate}={times[candidate]:.6f}",
                  *(f"{k}={times[k]:.6f}" for k in TOOLS[1:]), f"vs {best} {delta:+.3%}")
    return passed


if __name__ == "__main__":
    with open(sys.argv[1], newline="") as source:
        sys.exit(0 if check(source) else 1)
