#!/usr/bin/env python3
"""Says whether a changed `danger prove` still proves all that the last version proved.

usage: python3 scripts/compare-prove.py OLD_DANGER NEW_DANGER [--models M1 M2 ... | --models all] [--again]

For each model it runs `prove --fresh` from an empty cache, `prove --check` of the proof that this wrote, and `prove --check`
of the proof beside the example. It compares the exit codes, what is said of each claim, and the size of the proof.

What a binary said is kept under the hash of the binary, the model and the saved proof, so a baseline runs once. It is kept in
--results, or else in DANGER_SHARED_DIR or target/. A run that time cut short is not kept, nor is one of a script, which may
start anything. --again runs both anew. Each binary uses the tree that it was built from, which may have moved on: then name a copy
with the same crates/danger-rt as --old-home or --new-home.

Exit 0: nothing got weaker. 1: some verdict got weaker, or the two contradict each other. 2: a binary could not be compared.
"""

import argparse
import hashlib
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "examples"
MODELS = ["paxos", "two_phase_commit", "mpmc_queue", "gzippy_ring", "termination"]
# A change of what is run or kept changes this, so that no older result is taken for a new one.
FORMAT = "compare-prove 1"
LIMIT = 1200
OUT_OF_TIME = "time ran out on this machine"

CLAIM = re.compile(r"^(?P<severity>[\w-]+): (?:line (?P<line>\d+): )?(?:(?P<kind>\w+) )?`(?P<name>[^`]+)`(?P<said>:? .*)$")
END = r"(?=, (?:only |where |for every |up to |whatever |by cases)|; the aux code|\s*\(z3\)|$)"
# What limits a proof, and how to split it into parts that can be compared one by one.
LIMITS = [
    ("holds only with", re.compile(r", only with (.+?)" + END), " and "),
    ("holds only where", re.compile(r", only where (.+?)" + END), " and "),
    ("holds only where", re.compile(r"(?:, for every value of the params|,)? where (.+?)" + END), " and "),
    ("leaves an overflow open at line", re.compile(r"(?<=integer overflow), which it does not rule out at lines? ([\d, ]+\d)"), ", "),
    ("leaves a panic open at line", re.compile(r"(?<=first panic), which it does not rule out at lines? ([\d, ]+\d)"), ", "),
    ("only explores the aux code at line", re.compile(r"; the aux code at lines? ([\d, ]+\d) is only explored"), ", "),
]
ENDS = [("ends at the first integer overflow", ", up to the first integer overflow"), ("ends at the first panic", ", up to the first panic")]
REACHES = [
    ("every value of", re.compile(r" and every ([\w, ]+?)(?= where |" + END[3:]), ", "),
]
PROMISES = [", whatever value a read weaker than `seqcst` returns", ", whatever its arithmetic overflows to"]


def digest(*parts):
    whole = hashlib.sha256()
    for part in parts:
        whole.update(len(part).to_bytes(8, "big") + part)
    return whole.hexdigest()


def run(danger, home, folder, model, how):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("DANGER_", "RATTLE"))}
    cache = tempfile.mkdtemp(dir=folder)
    env.update(DANGER_SHARED_DIR=f"{cache}/shared", DANGER_TARGET_DIR=f"{cache}/target")
    if home:
        env["DANGER_HOME"] = home
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    command = [danger, "prove", f"{model}.dg", how]
    try:
        done = subprocess.run(command, cwd=folder, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace", timeout=LIMIT)
        code, said, errors = done.returncode, done.stdout, done.stderr
    except subprocess.TimeoutExpired:
        code, said, errors = None, "", f"no answer within {LIMIT} s"
    if code is not None and code < 0:
        errors += f"killed by signal {-code}, as when memory runs out: run it again"
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    return {"code": code, "said": said, "errors": errors[-2000:], "cpu": round(cpu, 1)}


def whole(result):
    """Whether the result is the same on every machine, so that it may be kept and compared. Exit 4 is a wrong input or home."""
    return all(r["code"] in range(4) and OUT_OF_TIME not in r["said"] + r["errors"] for r in result["runs"].values())


def results(danger, home, model, keep, again):
    source = (EXAMPLES / f"{model}.dg").read_bytes()
    beside = EXAMPLES / f"{model}.proof"
    saved = beside.read_bytes() if beside.exists() else b""
    binary = Path(danger).read_bytes()
    place = None if binary.startswith(b"#!") else keep / f"{digest(FORMAT.encode(), binary, model.encode(), source, saved)}.json"
    if place and place.exists() and not again:
        try:
            return json.loads(place.read_text()), True
        except ValueError:
            pass
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, f"{model}.dg").write_bytes(source)
        proof = Path(folder, f"{model}.proof")
        runs = {"find": run(danger, home, folder, model, "--fresh")}
        found = proof.read_bytes() if proof.exists() else None
        if found is not None:
            runs["check"] = run(danger, home, folder, model, "--check")
        if saved:
            proof.write_bytes(saved)
            runs["check of the saved proof"] = run(danger, home, folder, model, "--check")
    result = {"runs": runs, "size": None if found is None else len(found), "proof": None if found is None else digest(found)}
    if place and whole(result):
        keep.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", dir=keep, delete=False) as file:
            json.dump(result, file)
        os.replace(file.name, place)
    return result, False


def claims(said):
    """What is said of each claim, by its line, kind and name. The same one may be settled more than once."""
    found, times = {}, {}
    for line in said.splitlines():
        about = CLAIM.match(line)
        if not about or about["severity"] in ("open", "next"):
            continue
        name = (about["line"] or "", about["kind"] or "", about["name"])
        times[name] = times.get(name, 0) + 1
        found[(*name, times[name])] = (about["severity"], about["said"].lstrip(": "))
    return found


def state(verdict):
    severity, said = verdict
    if "is not proved" in said:
        return "open"
    if severity == "pass":
        return "proved"
    return "broken" if "broken" in said or "violate" in said or severity in ("fail", "error") else "open"


def scope(said):
    """What limits a proof, what it reaches, and the words that are neither."""
    limits, reaches = set(), set()
    for into, kinds in ((limits, LIMITS), (reaches, REACHES)):
        for what, pattern, between in kinds:
            for about in pattern.finditer(said):
                into.update(f"{what} {part}" for part in about[1].split(between))
            said = pattern.sub("", said)
    for what, words in ENDS:
        if words in said:
            limits.add(what)
            said = said.replace(words, "")
    for words in PROMISES:
        if words in said:
            reaches.add(f"holds{words[1:]}")
            said = said.replace(words, "")
    return limits, reaches, said.replace(", for every value of the params", "").strip()


def compare_claims(old, new):
    """What got weaker, and what else changed, from what two runs say."""
    weaker, other = [], []
    old, new = claims(old), claims(new)
    for key, was in old.items():
        line, _, claim, _ = key
        name = f"`{claim}`" + (f" (line {line})" if line else "")
        now = new.get(key)
        if now is None:
            weaker.append(f"{name} was {state(was)}, and nothing is said of it now")
            continue
        before, after = state(was), state(now)
        if {before, after} == {"proved", "broken"}:
            weaker.append(f"{name} CONTRADICTION: it was {before} and is {after} now: {now[1]}")
        elif before != after and after == "open":
            weaker.append(f"{name} was {before} and is open now: {now[1]}")
        elif before != after:
            other.append(f"{name} was open and is {after} now: {now[1]}")
        elif before == "proved":
            (limits, reaches, rest), (limited, reached, left) = scope(was[1]), scope(now[1])
            lost = [f"now {what}" for what in sorted(limited - limits)] + [f"no longer {what}" for what in sorted(reaches - reached)]
            if rest != left:
                lost.append(f"says what this script cannot read: {left!r} where it said {rest!r}")
            if lost:
                weaker.append(f"{name} is proved for less: {'; '.join(lost)}")
            elif was != now:
                other.append(f"{name} is proved for more: {now[1]}")
        elif was != now:
            other.append(f"{name} is still {before}, for another reason: {now[1]}")
    other.extend(f"`{key[2]}` is new: {state(now)}, {now[1]}" for key, now in new.items() if key not in old)
    return weaker, other


def compare(old, new):
    weaker, other = [], []
    for how, was in old["runs"].items():
        now = new["runs"].get(how)
        if now is None:
            weaker.append(f"{how}: no proof was written")
            continue
        if (told := claims(was["said"])) and not claims(now["said"]):
            less, rest = [f"nothing is said now of its {len(told)} claims: {' '.join((now['said'] + now['errors']).split())[:300]}"], []
        else:
            less, rest = compare_claims(was["said"], now["said"])
        weaker.extend(f"{how}: {line}" for line in less)
        other.extend(f"{how}: {line}" for line in rest)
        if was["code"] != now["code"]:
            # A proof or a real run that breaks a claim is an answer. All else says less the higher it is.
            settles = was["code"] in (0, 1) or now["code"] > was["code"]
            (weaker if settles else other).append(f"{how}: exit {was['code']} is {now['code']} now")
    other.extend(f"{how}: done only now" for how in new["runs"] if how not in old["runs"])
    return weaker, other


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("old", type=os.path.abspath)
    args.add_argument("new", type=os.path.abspath)
    args.add_argument("--models", nargs="+", default=MODELS)
    args.add_argument("--old-home", type=os.path.abspath)
    args.add_argument("--new-home", type=os.path.abspath)
    args.add_argument("--results", type=Path, default=Path(os.environ.get("DANGER_SHARED_DIR") or ROOT / "target") / "compare-prove")
    args.add_argument("--again", action="store_true")
    args = args.parse_args()
    models = sorted(p.stem for p in EXAMPLES.glob("*.dg")) if args.models == ["all"] else args.models
    if unknown := [m for m in models if not (EXAMPLES / f"{m}.dg").exists()]:
        print(f"compare-prove: no such model in {EXAMPLES}: {', '.join(unknown)}", file=sys.stderr)
        sys.exit(2)
    weak, failed = [], []
    for model in models:
        (old, old_kept), (new, new_kept) = (results(danger, home, model, args.results, args.again) for danger, home in ((args.old, args.old_home), (args.new, args.new_home)))
        broken = [f"{which}, {how}: exit {r['code']} {r['errors'].strip()}" for which, all_runs in (("OLD", old), ("NEW", new)) for how, r in all_runs["runs"].items() if not whole({"runs": {how: r}})]
        if not broken and not claims(old["runs"]["find"]["said"]):
            broken.append(f"OLD says nothing of any claim: {old['runs']['find']['errors'].strip()}")
        if broken:
            failed.append(model)
            print(f"{model:18} CANNOT COMPARE", *broken, sep="\n    ", flush=True)
            continue
        weaker, other = compare(old, new)
        if weaker:
            weak.append(model)
        about = lambda r: "/".join(str(r["runs"][how]["code"]) if how in r["runs"] else "-" for how in ("find", "check", "check of the saved proof"))
        cpu = lambda r, kept: f"{r['runs']['find']['cpu']:.1f}{' kept' if kept else ''}"
        proof = "same proof" if old["proof"] == new["proof"] else "another proof" if new["proof"] else "no proof"
        print(f"{model:18} {'WEAKER' if weaker else 'ok' if not other else 'changed':7} exit find/check/saved {about(old)} -> {about(new)}  {proof}, {old['size']} -> {new['size']} bytes  CPU s {cpu(old, old_kept)} -> {cpu(new, new_kept)}")
        for line in weaker:
            print(f"    WEAKER  {line}")
        for line in other:
            print(f"    changed {line}")
        sys.stdout.flush()
    if weak:
        print(f"WEAKER: {', '.join(weak)}")
    if failed:
        print(f"CANNOT COMPARE: {', '.join(failed)}")
    if not weak and not failed:
        print("no verdict got weaker")
    sys.exit(1 if weak else 2 if failed else 0)


if __name__ == "__main__":
    main()
