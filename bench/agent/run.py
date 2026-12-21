"""Build each workload once, check output, then time fresh process launches."""
import os
import platform
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parents[2]
os.chdir(root)
print(platform.platform(), flush=True)
for cmd in [["go", "version"], ["rustc", "-V"], ["git", "rev-parse", "--short", "HEAD"]]:
    subprocess.run(cmd, check=True)

with tempfile.TemporaryDirectory() as tmp:
    programs = {}
    for task in ("counter", "peterson"):
        src = Path("bench/agent") / task / task
        dg = src.with_suffix(".dg") if task == "counter" else Path("examples/peterson.dg")
        subprocess.run(["./danger", "test", dg], check=True)
        for lang, build in {
            "Go": ["go", "build", "-o", None, src.with_suffix(".go")],
            "Rust": ["rustc", "-O", "-o", None, src.with_suffix(".rs")],
            "Danger": ["./danger", "build", dg, "--release", "--backend", "rustc", "--output", None],
        }.items():
            binary = Path(tmp) / f"{task}-{lang}"
            build[build.index(None)] = binary
            subprocess.run(build, check=True)
            programs[task, lang] = binary

    samples = {key: [] for key in programs}
    order = list(programs)
    rng = random.Random(42)
    for round_id in range(18):
        rng.shuffle(order)
        for key in order:
            start = time.perf_counter_ns()
            out = subprocess.run([programs[key]], capture_output=True, check=True, timeout=30)
            ms = (time.perf_counter_ns() - start) / 1e6
            lines = (out.stdout + out.stderr).decode().splitlines()
            if key[0] == "counter":
                counts = [int(line.split()[-1]) for line in lines if " observed " in line]
                ok = len(counts) == 2 and max(counts) == 4_000_000
            else:
                ok = all(f"worker {i} entered the critical section 200000 times" in lines
                         for i in range(2))
            if not ok:
                raise RuntimeError((key, lines))
            if round_id >= 3:
                samples[key].append(ms)
    for key, times in samples.items():
        print(*key, "median ms", round(statistics.median(times), 2),
              "samples", [round(t, 2) for t in times])
