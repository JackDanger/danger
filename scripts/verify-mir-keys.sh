#!/usr/bin/env bash
# Run against a built Danger CLI and an installed matching MIR toolchain.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
python3 - "$repo/bench/agent/counter/counter.dg" <<'PY'
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

cli = shutil.which(os.environ.get("DANGER", "danger"))
if cli is None:
    sys.exit("Set DANGER to the path of the built Danger CLI.")
cli = str(Path(cli).resolve())


def check(outcome, *flags):
    run = subprocess.run([cli, "check", "model.dg", "--explorer", "mir", "--json", *flags],
                         cwd=directory, capture_output=True, text=True)
    try:
        report = json.loads(run.stdout)
    except ValueError:
        sys.exit(run.stderr + run.stdout)
    if ((run.returncode == 0) != (outcome == "pass") or report["explorer"] != "mir"
            or report["outcome"] != outcome):
        sys.exit(f"{flags} expected {outcome}, got {report}")
    print(" ".join(flags) or "default", outcome, report["states"], flush=True)
    return report


with tempfile.TemporaryDirectory(prefix="danger-mir-keys-") as directory:
    shutil.copyfile(sys.argv[1], Path(directory) / "model.dg")
    states = check("pass")["states"]
    if not isinstance(states, int) or states < 2:
        sys.exit(f"unexpected state count {states}")
    for flags in [("--", "--waiting", "0"), ("--", "--by-replay"),
                  ("--max-states", str(states)), ("--max-states", "4294967297")]:
        if check("pass", *flags)["states"] != states:
            sys.exit(f"state count changed with {flags}")
    short = check("incomplete", "--max-states", str(states - 1))
    if short["verdict"] is not None or short["states"] != states - 1:
        sys.exit(f"invalid cutoff {short}")
    for flags in [(), ("--", "--by-replay")]:
        failed = check("fail", "--variant", "racy", *flags)
        if failed["verdict"] != "violates nothing_lost":
            sys.exit(f"unexpected counterexample {failed}")
PY
