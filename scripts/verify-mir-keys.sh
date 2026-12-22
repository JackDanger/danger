#!/usr/bin/env bash
# Run against a built Danger CLI and an installed matching MIR toolchain.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
python3 - "$repo/bench/agent/counter/counter.dg" "$@" <<'PY'
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if sys.argv[2:] not in ([], ["--full-replay"]):
    sys.exit("usage: scripts/verify-mir-keys.sh [--full-replay]")
full_replay = "--full-replay" in sys.argv[2:]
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
    if ((run.returncode == 0) != (outcome in ("pass", "replayed")) or report["explorer"] != "mir"
            or report["outcome"] != outcome):
        sys.exit(f"{flags} expected {outcome}, got {report}")
    print(" ".join(flags) or "default", outcome, report["states"], flush=True)
    return report


with tempfile.TemporaryDirectory(prefix="danger-mir-keys-") as directory:
    shutil.copyfile(sys.argv[1], Path(directory) / "model.dg")
    states = check("pass")["states"]
    if not isinstance(states, int) or states < 2:
        sys.exit(f"unexpected state count {states}")
    modes = [("--", "--waiting", "0"), ("--max-states", str(states)),
             ("--max-states", "4294967297")]
    if full_replay:
        modes.append(("--", "--by-replay"))
    for flags in modes:
        if check("pass", *flags)["states"] != states:
            sys.exit(f"state count changed with {flags}")
    short = check("incomplete", "--max-states", str(states - 1))
    if short["verdict"] is not None or short["states"] != states - 1:
        sys.exit(f"invalid cutoff {short}")
    if "Counterexample:" in short["stdout"] or "Schedule at the state limit:" not in short["stdout"]:
        sys.exit("a cutoff must show a schedule without claiming a counterexample")
    failed = check("fail", "--variant", "racy")
    if failed["verdict"] != "violates nothing_lost":
        sys.exit(f"unexpected counterexample {failed}")
    single = check("replayed", "--", "--replay", "0")
    if single["verdict"] is not None or single["states"] != 0:
        sys.exit(f"a single script cannot establish a search pass: {single}")
    diverged = check("incomplete", "--", "--replay", "999999")
    if diverged["verdict"] is not None or "REPLAY DIVERGED" not in diverged["stdout"]:
        sys.exit(f"missing divergence diagnostic: {diverged}")
    found = re.search(r"picks; rerun them with --replay ([0-9,]+)", failed["stdout"])
    if not found:
        sys.exit("missing counterexample script")
    scripted = check("fail", "--variant", "racy", "--", "--replay", found.group(1))
    if scripted["verdict"] != failed["verdict"]:
        sys.exit(f"wrong replayed failure: {scripted}")
    if full_replay:
        replay = check("fail", "--variant", "racy", "--", "--by-replay")
        if (replay["verdict"], replay["states"]) != (failed["verdict"], failed["states"]):
            sys.exit(f"replay changed the counterexample {replay}")

    # A full replay initializes every static for each path. Keep the
    # default differential test small enough to run on every change.
    (Path(directory) / "model.dg").write_text("""variant skip;
shared ready: bool = false;
proc writer { if !skip { store ready = true; } }
property published: eventually ready;
expect [] => pass;
expect [skip] => violates published;
""", encoding="utf-8")
    for outcome, flags, verdict in [("pass", (), "pass"),
                                   ("fail", ("--variant", "skip"), "violates published")]:
        normal = check(outcome, *flags)
        replay = check(outcome, *flags, "--", "--by-replay")
        if normal["states"] != replay["states"] or normal["verdict"] != verdict or replay["verdict"] != verdict:
            sys.exit(f"replay disagrees on publication {normal} {replay}")
PY
