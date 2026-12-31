#!/usr/bin/env python3
"""Differential correctness + release speed benchmark suite: Danger vs rustc -O.

Builds every kernel in bench/compute/ with `danger build --release` and `rustc -O`,
runs interleaved rounds, asserts bit-for-bit identical stdout checksums (zero
mismatches), collects `danger opt-report --brief` diagnostics on contracted kernels,
and reports median wall times and speedup ratios.
"""

import argparse
import csv
import json
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
COMPUTE_DIR = ROOT / "bench" / "compute"
KERNELS = (
    "quant_gemm",
    "simd_scan",
    "lz_match",
    "crc32_adler",
    "dot_norm",
    "ring_pipeline",
)

CONTRACT_ATTR_RE = re.compile(
    r"^\s*#\[\s*(?:requires|ensures|decreases|antt_proof|opaque|fresh)\s*\(.*\)\s*\]\s*$"
)


def strip_contracts(source: str) -> str:
    """Strip single-line Danger contract attributes so plain rustc -O can compile the same source."""
    out_lines = []
    for line in source.splitlines(keepends=True):
        if CONTRACT_ATTR_RE.match(line):
            out_lines.append("\n" if line.endswith("\n") else "")
        else:
            out_lines.append(line)
    return "".join(out_lines)


def has_contracts(source: str) -> bool:
    return any(CONTRACT_ATTR_RE.match(line) for line in source.splitlines())


def run_opt_report(cli: str, src: Path) -> dict | None:
    proc = subprocess.run(
        [cli, "opt-report", str(src), "--brief"],
        capture_output=True,
        text=True,
    )
    if proc.returncode not in (0, 1, 2):
        return None
    for line in proc.stdout.splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                return json.loads(line)
            except json.JSONDecodeError:
                return None
    return None


def build_kernel(
    name: str,
    src: Path,
    work: Path,
    cli: str,
    backend: str | None = None,
) -> tuple[Path, Path, dict | None]:
    raw_source = src.read_text(encoding="utf-8")
    contracted = has_contracts(raw_source)
    opt_info = run_opt_report(cli, src) if contracted else None

    # Build with Danger (--release). For contracted .rs files, first run
    # `danger check --prove --backend rustc -o <elided.rs>` to prove contracts
    # and produce the proof-elided Rust source + .pfacts before compiling.
    danger_bin = work / f"{name}-danger"
    danger_src = src
    if contracted:
        elided_src = work / f"{name}_elided.rs"
        prove_cmd = [cli, "check", str(src), "--prove", "-o", str(elided_src)]
        res = subprocess.run(prove_cmd, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(
                f"danger check --prove failed for {name} (exit {res.returncode}):\n{res.stdout}\n{res.stderr}"
            )
        danger_src = elided_src

    danger_cmd = [cli, "build", "--release"]
    if backend:
        danger_cmd.extend(["--backend", backend])
    danger_cmd.extend([str(danger_src), "-o", str(danger_bin)])
    res = subprocess.run(danger_cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"danger build failed for {name} (exit {res.returncode}):\n{res.stdout}\n{res.stderr}"
        )

    # Build the exact same source (with contract attrs stripped) with rustc -O.
    rustc_src = work / f"{name}_rustc.rs"
    rustc_src.write_text(strip_contracts(raw_source), encoding="utf-8")
    rustc_bin = work / f"{name}-rustc"
    rustc_cmd = [
        "rustc",
        "--edition=2021",
        "-O",
        "-C",
        "strip=debuginfo",
        "--crate-name",
        name,
        str(rustc_src),
        "-o",
        str(rustc_bin),
    ]
    res = subprocess.run(rustc_cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"rustc -O failed for {name} (exit {res.returncode}):\n{res.stdout}\n{res.stderr}"
        )

    return danger_bin, rustc_bin, opt_info


def run_binary(binary: Path, timeout: int = 60) -> tuple[str, float]:
    start = time.perf_counter_ns()
    proc = subprocess.run([str(binary)], capture_output=True, text=True, timeout=timeout)
    elapsed_ms = (time.perf_counter_ns() - start) / 1e6
    if proc.returncode != 0:
        raise RuntimeError(
            f"{binary.name} exited with {proc.returncode}:\nstdout: {proc.stdout}\nstderr: {proc.stderr}"
        )
    out = proc.stdout.strip()
    if not out:
        raise RuntimeError(f"{binary.name} produced empty stdout")
    return out, elapsed_ms


def summarize(
    results: dict[str, dict],
) -> tuple[list[dict], bool]:
    """Compute per-kernel median times, ratios, and differential parity checks."""
    rows = []
    all_match = True
    for name, data in results.items():
        d_out = data["danger_output"]
        r_out = data["rustc_output"]
        match = d_out == r_out
        if not match:
            all_match = False
        d_med = statistics.median(data["danger_ms"])
        r_med = statistics.median(data["rustc_ms"])
        ratio = d_med / r_med if r_med > 0 else float("inf")
        rows.append(
            {
                "kernel": name,
                "differential_match": match,
                "output": d_out,
                "rustc_output": r_out,
                "danger_ms": round(d_med, 3),
                "rustc_ms": round(r_med, 3),
                "ratio": round(ratio, 3),
                "opt_report": data.get("opt_report"),
            }
        )
    return rows, all_match


def print_table(rows: list[dict]) -> None:
    print(f"{'kernel':16} {'parity':8} {'danger ms':>11} {'rustc ms':>11} {'ratio':>8}  opt-report")
    print("-" * 78)
    for r in rows:
        parity = "EXACT" if r["differential_match"] else "MISMATCH"
        opt = r["opt_report"]
        opt_str = (
            f"proved={opt.get('proved_fns', 0)} elided={opt.get('elided', 0)} kept={opt.get('kept', 0)}"
            if isinstance(opt, dict)
            else "-"
        )
        print(
            f"{r['kernel']:16} {parity:8} {r['danger_ms']:11.3f} {r['rustc_ms']:11.3f} "
            f"{r['ratio']:7.3f}x  {opt_str}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernels", nargs="+", choices=KERNELS, default=list(KERNELS))
    parser.add_argument("--cli", default=str(ROOT / "danger"), help="Path to danger executable")
    parser.add_argument("--backend", default=None, help="Optional --backend value for danger build")
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--warmups", type=int, default=2)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--smoke", action="store_true", help="Fast smoke run (1 warmup, 3 rounds)")
    parser.add_argument("--json", type=Path, help="Write structured JSON results to path")
    parser.add_argument("--csv", type=Path, help="Write per-round CSV timings to path")
    args = parser.parse_args(argv)

    if args.smoke:
        args.warmups = 1
        args.rounds = 3
    if args.rounds < 1 or args.warmups < 0:
        parser.error("--rounds must be >= 1 and --warmups >= 0")

    cli = shutil.which(args.cli) or (args.cli if Path(args.cli).is_file() else None)
    if cli is None:
        print(f"error: cannot locate danger CLI at {args.cli!r}", file=sys.stderr)
        return 4

    with tempfile.TemporaryDirectory(prefix="danger-compute-bench-") as tmp:
        work = Path(tmp)
        built = {}
        for name in args.kernels:
            src = COMPUTE_DIR / f"{name}.rs"
            print(f"[build] {name} ...", flush=True)
            d_bin, r_bin, opt_info = build_kernel(name, src, work, cli, args.backend)
            built[name] = {
                "danger": d_bin,
                "rustc": r_bin,
                "opt_report": opt_info,
                "danger_ms": [],
                "rustc_ms": [],
                "danger_output": None,
                "rustc_output": None,
            }

        rng = random.Random(args.seed)
        keys = [(name, tool) for name in args.kernels for tool in ("danger", "rustc")]
        csv_rows = []
        for idx in range(args.warmups + args.rounds):
            rng.shuffle(keys)
            for name, tool in keys:
                out, elapsed = run_binary(built[name][tool])
                prev = built[name][f"{tool}_output"]
                if prev is not None and prev != out:
                    raise RuntimeError(
                        f"non-deterministic output for {name}-{tool}: {prev!r} != {out!r}"
                    )
                built[name][f"{tool}_output"] = out
                if idx >= args.warmups:
                    built[name][f"{tool}_ms"].append(elapsed)
                    csv_rows.append((name, tool, idx - args.warmups + 1, f"{elapsed:.3f}"))

        rows, all_match = summarize(built)
        print()
        print_table(rows)

        if args.csv:
            with args.csv.open("w", newline="", encoding="utf-8") as f:
                w = csv.writer(f, lineterminator="\n")
                w.writerow(["kernel", "tool", "round", "elapsed_ms"])
                w.writerows(csv_rows)
        if args.json:
            payload = {
                "schema": "danger-compute-bench/v1",
                "rounds": args.rounds,
                "warmups": args.warmups,
                "all_differential_match": all_match,
                "kernels": rows,
            }
            args.json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

        if not all_match:
            print("\nERROR: differential output mismatch detected!", file=sys.stderr)
            return 1
        return 0


if __name__ == "__main__":
    sys.exit(main())
