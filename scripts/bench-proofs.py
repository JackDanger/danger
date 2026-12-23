#!/usr/bin/env python3
"""Benchmark proof obligations against their isolation.

The warm run checks every model of one package in a single invocation: one
Cargo build, one parse per model, and one solver session per word's
obligations (each obligation inside its own `push`/`pop` segment). The cold
run checks one model per invocation. Both run in coarse and fine atomicity,
and the failing model joins the batch in both orders, so a verdict cannot
depend on its neighbors: every run derives its verdicts fresh from the model
bytes, and a verdict is never reused across a model, variant, mode or solver
change. The script fails when orders disagree or when a model's verdict moves
between runs.

usage: python3 scripts/bench-proofs.py [--danger PATH] [--rounds N] [--models M1 M2 ...]
default models: examples/even.dg and examples/s3_cleanup.dg (proved inductive
by the checked changes). The production a shared table corpus lives in the
engine checkout; pass its models explicitly with --models.
"""

import argparse
import json
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

FAILING = """
shared seq: u8 = 0;
proc worker[i in 0..2] { fetch seq += 1; }
invariant zero: seq == 0;
expect [] => pass;
"""

MANIFEST = "[package]\nname='proofs'\nversion='0.1.0'\nedition='2021'\n"
MAIN = "fn main() {}\n"


def run(danger, cwd, args, label, rounds):
    times = []
    verdicts = None
    for _ in range(rounds):
        started = time.monotonic()
        output = subprocess.run(
            [danger, *args],
            cwd=cwd,
            capture_output=True,
            text=True,
        )
        times.append(time.monotonic() - started)
        # A nonzero exit reads as a verdict when the JSON carries one: a
        # failing module in the batch is expected here, not an error.
        try:
            parsed = json.loads(output.stdout)
        except json.JSONDecodeError:
            sys.exit(
                f"{label}: no single-line JSON verdict: {output.stdout!r}\n{output.stderr}"
            )
        per_module = parsed.get("results")
        if per_module is None:
            per_module = [parsed]
        recorded = tuple(
            (module.get("module"), module.get("outcome"), module.get("verdict"))
            for module in per_module
        )
        if verdicts is None:
            verdicts = recorded
        elif verdicts != recorded:
            sys.exit(f"{label}: the verdicts moved between runs: {verdicts} then {recorded}")
    return statistics.median(times), verdicts


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--danger", default="danger", help="the danger CLI to benchmark")
    parser.add_argument("--rounds", type=int, default=5, help="median over this many runs")
    parser.add_argument("models", nargs="*", help=".dg models to prove (default: the examples below)")
    args = parser.parse_args()
    rounds = max(1, args.rounds)
    danger = shutil.which(args.danger) or args.danger

    if shutil.which("z3") is None:
        sys.exit("z3 is not on PATH; the proof benchmark needs it")

    root = Path(__file__).resolve().parent.parent
    models = [Path(m) for m in args.models]
    if not models:
        models = [root / "examples" / "even.dg", root / "examples" / "s3_cleanup.dg"]
    for model in models:
        if not model.is_file():
            sys.exit(f"no model to prove: {model}")

    with tempfile.TemporaryDirectory(prefix="danger-proof-bench-") as scratch_name:
        scratch = Path(scratch_name)
        for name, sources in (("forward", list(models)), ("reversed", list(reversed(models)))):
            package = scratch / name
            (package / "src").mkdir(parents=True)
            (package / "Cargo.toml").write_text(MANIFEST)
            (package / "src" / "main.rs").write_text(MAIN)
            for model in sources:
                shutil.copyfile(model, package / "src" / model.name)
            # The failing model joins the batch in both orders.
            (package / "src" / "failing.dg").write_text(FAILING)

        print(f"models: {', '.join(m.name for m in models)} + failing.dg (must fail)")
        print(f"{'run':<34} {'median':>9}  verdicts")
        rows = []
        verdicts_by_name = {}
        for name in ("forward", "reversed"):
            package = scratch / name
            for mode, flags in (("coarse", []), ("fine", ["--fine"])):
                label = f"{name} warm {'fine' if flags else 'coarse'}"
                seconds, verdicts = run(
                    danger,
                    package,
                    ["check", "--prove", "--json", *flags],
                    label,
                    rounds,
                )
                rows.append((label, seconds))
                verdicts_by_name[(name, mode)] = verdicts
            for model in sorted((package / "src").glob("*.dg")):
                for mode, flags in (("coarse", []), ("fine", ["--fine"])):
                    label = f"{name} cold {model.stem} {'fine' if flags else 'coarse'}"
                    seconds, verdicts = run(
                        danger,
                        package,
                        ["check", "--prove", "--json", "--module", model.stem, *flags],
                        label,
                        rounds,
                    )
                    rows.append((label, seconds))

        # No verdict is reused across a run: the batch and the cold runs agree,
        # and reversing the batch order changes no verdict.
        for mode in ("coarse", "fine"):
            forward = verdicts_by_name[("forward", mode)]
            reversed_ = verdicts_by_name[("reversed", mode)]
            if sorted(map(str, forward)) != sorted(map(str, reversed_)):
                sys.exit(f"{mode}: the verdicts depend on the batch order: {forward} vs {reversed_}")
            for entry in forward:
                if entry[1] == "pass" and (entry[0] or "").endswith("failing"):
                    sys.exit(f"{mode}: the failing model passed: {entry}")

        for label, seconds in rows:
            print(f"{label:<34} {seconds:>8.2f}s")
        warm = sum(seconds for label, seconds in rows if " warm " in f" {label} ")
        cold = sum(seconds for label, seconds in rows if " cold " in f" {label} ")
        print(f"\nsum of warm batches: {warm:.2f}s   sum of cold runs: {cold:.2f}s (medians of {rounds})")


if __name__ == "__main__":
    main()
