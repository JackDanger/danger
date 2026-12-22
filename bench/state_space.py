"""Measure and verify Danger's local explorer on a chain and a two-worker grid."""

import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time


def model(rounds, workers, liveness=False, cycle=False):
    if workers == 1:
        worker = "worker"
        invariant = "count <= ROUNDS"
    else:
        worker = "worker[i in 0..2]"
        invariant = "!(worker[0].done() && worker[1].done()) || count == 2 * ROUNDS"
    properties = ""
    if liveness:
        properties = f"""property finishes: eventually count == {workers} * ROUNDS;
property stable: eventually always count == {workers} * ROUNDS;
"""
    tail = "\n    loop { let end = load count; }" if cycle else ""
    return f"""param ROUNDS: u64 = {rounds:_};
shared count: u64 = 0;
proc {worker} {{
    let mut n: u64 = 0;
    while n < ROUNDS {{
        fetch count += 1;
        n += 1;
    }}{tail}
}}
invariant count_ok: {invariant};
{properties}expect [] => pass;
"""


def ring(rounds):
    return f"""param ROUNDS: u64 = {rounds:_};
shared count: u64 = 0;
proc worker {{
    loop {{
        let mut n: u64 = 0;
        while n < ROUNDS {{
            fetch count += 1;
            n += 1;
        }}
        store count = 0;
    }}
}}
invariant count_ok: count <= ROUNDS;
property visits: always eventually count == ROUNDS;
property midpoint: always eventually count == ROUNDS / 2;
property resets: count == ROUNDS leads_to count == 0;
expect [] => pass;
"""


def run(cli, source, scratch, fine, total, transitions, liveness, limit=None, memory=None, no_disk=False):
    env = os.environ.copy()
    # Resolve against the caller before changing to the generated model's directory.
    if env.get("DANGER_HOME"):
        env["DANGER_HOME"] = os.path.abspath(env["DANGER_HOME"])
    env["DANGER_TARGET_DIR"] = str(source.parent / "target")
    env["DANGER_STATE_DIR"] = str(scratch)
    for name in ("DANGER_STATE_MEMORY_MB", "DANGER_STATE_DISK_MB"):
        env.pop(name, None)
    if memory is not None:
        env["DANGER_STATE_MEMORY_MB"] = str(memory)
    if no_disk:
        env["DANGER_STATE_DISK_MB"] = "0"

    command = [cli, "check", source.name, "--explorer", "local", "--json"]
    if fine:
        command.append("--fine")
    if limit is not None:
        command.extend(["--max-states", str(limit)])
    start = time.perf_counter()
    result = subprocess.run(command, cwd=source.parent, env=env, capture_output=True, text=True)
    elapsed = time.perf_counter() - start

    leftover = list(scratch.iterdir())
    if leftover:
        raise RuntimeError(f"{source.name} left scratch files: {leftover}")
    try:
        data = json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise RuntimeError(f"{command} returned no valid JSON: {result.stderr}\n{result.stdout}") from error

    cutoff = limit is not None and limit < total
    passed = not cutoff and not no_disk
    expected = {
        "command": "check", "explorer": "local", "fine": fine,
        "outcome": "pass" if passed else "incomplete",
        "exit_code": 0 if passed else 2,
        "verdict": "pass" if passed else None,
        "states": None if no_disk else limit if cutoff else total,
    }
    if result.returncode != expected["exit_code"] or any(
        key not in data or data[key] != value for key, value in expected.items()
    ):
        raise RuntimeError(f"{command} expected {expected}, got exit {result.returncode}: {data}")

    if no_disk:
        marker = "the state index reached DANGER_STATE_DISK_MB"
    elif cutoff:
        marker = "the bound that --max-states sets"
    else:
        marker = f"explored {total} distinct states, {transitions} transitions"
    if marker not in data["stdout"]:
        raise RuntimeError(f"{command} missing {marker!r}: {data}")
    spilled = f"storing older states in a temporary file in {scratch}" in data["stderr"]
    if memory is not None and spilled != (not no_disk):
        raise RuntimeError(f"{command} unexpected spill behavior: {data}")
    if liveness and passed:
        names = ("visits", "midpoint", "resets") if source.stem == "ring" else ("finishes", "stable")
        for name in names:
            if f"liveness `{name}` holds" not in data["stdout"]:
                raise RuntimeError(f"{name} missing from successful check: {data}")
        if source.stem == "square" and memory and "storing liveness edges" not in data["stderr"]:
            raise RuntimeError("the grid did not exercise the graph file")
    return elapsed, data["states"], data["outcome"], spilled


def measure(args, cli, folder):
    scratch = folder / "states"
    scratch.mkdir()
    probes = [("chain", 2_000_001, 1), ("square", 1_024, 2)]
    if args.large:
        probes.append(("long", 50_000_001, 1))
    if args.cycle:
        probes.extend((case, 50_000_001 if args.large else 2_000_001, 1) for case in ("tail", "ring"))
    for name, rounds, workers in probes:
        cycle = name == "tail"
        liveness = args.liveness or cycle or name == "ring"
        source = folder / f"{name}.dg"
        code = ring(rounds) if name == "ring" else model(rounds, workers, liveness, cycle)
        source.write_text(code, encoding="utf-8")
        # Each worker has its initial position, one per increment, and done.
        width = rounds + 2
        total = width ** workers
        transitions = workers * (width - 1) * width ** (workers - 1)
        if cycle:
            # The loop loads the final count and then repeats in place.
            total = transitions = rounds + 3
        if name == "ring":
            transitions = total  # One outgoing transition per state.
        common = (cli, source, scratch, args.fine, total, transitions, liveness)
        # Compile this model outside the timed runs. Verify the cutoff too.
        run(*common, limit=1)
        cases = [("default", {})]
        if rounds < 50_000_000:
            cases.extend([
                ("exact", dict(limit=total, memory=32)),
                ("short", dict(limit=total - 1, memory=32)),
                ("no-disk", dict(memory=32, no_disk=True)),
            ])
        for case, options in cases:
            samples = []
            for _ in range(args.repeat):
                elapsed, states, outcome, spilled = run(*common, **options)
                samples.append(elapsed)
            median = statistics.median(samples)
            yield {
                "liveness": liveness,
                "model": name, "case": case, "fine": args.fine, "outcome": outcome,
                "states": states, "transitions": transitions if outcome == "pass" else None,
                "max_states": options.get("limit"), "spilled": spilled, "seconds": samples,
                "median_seconds": median,
                "states_per_second": round(states / median) if states else None,
            }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", default="danger", help="Danger executable (default: danger on PATH)")
    parser.add_argument("--work-dir", type=Path, help="parent for the private build and scratch directories")
    parser.add_argument("--large", action="store_true", help="include a 50,000,003-state chain")
    parser.add_argument("--liveness", action="store_true", help="check eventual completion and persistence")
    parser.add_argument("--cycle", action="store_true", help="also check a terminal loop and a repeating counter")
    parser.add_argument("--fine", action="store_true", help="check with fine atomicity")
    parser.add_argument("--repeat", type=int, default=1, help="timed runs per case (default: 1)")
    parser.add_argument("--json", action="store_true", help="emit all verified samples as JSON")
    args = parser.parse_args()
    cli = shutil.which(args.cli)
    if not cli:
        parser.error(f"cannot find executable {args.cli!r}")
    if args.repeat < 1:
        parser.error("--repeat must be positive")

    try:
        with tempfile.TemporaryDirectory(prefix="danger-state-space-", dir=args.work_dir) as tmp:
            rows = []
            for row in measure(args, str(Path(cli).absolute()), Path(tmp).resolve()):
                rows.append(row)
                if not args.json:
                    count = f"{row['states']:,}" if row["states"] else "-"
                    rate = f"{row['states_per_second']:,} states/s" if row["states"] else ""
                    print(f"{row['model']:6} {row['case']:8} {row['outcome']:10} {count:>11} states  "
                          f"spill={row['spilled']!s:5} {row['median_seconds']:7.3f}s  {rate}", flush=True)
        if args.json:
            print(json.dumps(rows, indent=2))
    except (OSError, RuntimeError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
