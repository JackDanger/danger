#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/corpus.sh lock [--count N]
       scripts/corpus.sh run [--fast N] [--compiler PATH] [--sources DIR] [--jobs N] [--baseline RESULTS]
       scripts/corpus.sh run --cargo [--fast N] [--jobs N] [--baseline RESULTS]
       scripts/corpus.sh one <crate-name[@version]> [--sources DIR] [--compiler PATH]
       scripts/corpus.sh diff <old.jsonl> <new.jsonl>

Measures how much of crates.io Danger's Rust dialect compiles.

lock  resolves the top N crates on crates.io by recent downloads (default 200), with their
      dependencies for x86-64 Linux, into corpus/crates.lock, pinned by name, version and sha256.
      It reads only crates.io's API and index, never a crate's source.
run   compiles every crate in the lock on the build host, under DANGER_LIMIT (default timeout), with the fork's
      Rust dialect, unproved, and writes corpus/results.jsonl and corpus/report.md. With --fast N,
      only the crates ranked N or higher and their dependencies, into target/corpus/ instead.
      Each .crate is checked against the lock's sha256 and extracted into a fresh folder. Nothing
      in a crate runs: no build script, no procedural macro, no test, no Cargo.
one   compiles a single crate from corpus/crates.lock on the build host against the cached
      library .rti/.rtc, reusing scripts/corpus/run.py's exact per-crate edition, feature,
      environment and dependency flags, and prints its full compiler output.
diff  compares two results.jsonl files and summarizes newly compiled crates, regressions,
      and crates that moved from dependency to front.
  --sources DIR   the fork's rattle/ folder on the host (default \$RATTLE_SOURCES, or
                  DANGER_FORK_ROOT/rattle/rattle)
  --compiler PATH the compiler on the host (default DIR/build/fast/rattle, the fast loop's)
  --baseline RESULTS  an earlier run's results.jsonl, for the report to show the change
  --cargo  builds each ranked crate here with \`danger build --lib --backend rattle\`, as the only
           dependency of an empty package under target/corpus/cargo/packages, so Cargo, build
           scripts and procedural macros run, and writes corpus/cargo/results.jsonl and report.md.
           Builds danger first. --compiler and --sources don't apply: the build host's prepared
           fork compiles, as for any \`danger build\`.
DANGER_BUILD_HOST is the build host's shell, as in \`danger build\`."

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
case ${1:-} in run|one) source "$root/scripts/build-host.sh" ;; esac
cache_limit_kb=$((10 * 1024 * 1024))

host_path() {
  [[ $1 =~ ^[A-Za-z0-9_./~-]+$ ]] || { echo "a host path may use only letters, digits and _ . / ~ -: $1" >&2; exit 2; }
  printf '%s' "${1/#\~/\$HOME}"
}

[ $# -ge 1 ] || { echo "$usage" >&2; exit 2; }
command=$1
shift
case $command in
  -h|--help) echo "$usage"; exit 0 ;;
  lock)
    count=200
    while [ $# -gt 0 ]; do
      case $1 in
        --count) count=$2; shift 2 ;;
        *) echo "$usage" >&2; exit 2 ;;
      esac
    done
    mkdir -p "$root/corpus"
    timeout 1800 python3 -I "$root/scripts/corpus/lock.py" --count "$count" > "$root/corpus/crates.lock.new"
    mv "$root/corpus/crates.lock.new" "$root/corpus/crates.lock"
    echo "corpus/crates.lock: $(grep -vc '^#' "$root/corpus/crates.lock") crate versions"
    ;;
  run)
    baseline=() fast=0 jobs=4 sources="\${RATTLE_SOURCES:-$remote_root/rattle/rattle}" compiler= cargo=
    while [ $# -gt 0 ]; do
      case $1 in
        --cargo) cargo=1; shift ;;
        --fast) fast=$2; shift 2 ;;
        --jobs) jobs=$2; shift 2 ;;
        --sources) sources=$(host_path "$2"); shift 2 ;;
        --compiler) compiler=$(host_path "$2"); shift 2 ;;
        --baseline) baseline=(--baseline "$2"); shift 2 ;;
        *) echo "$usage" >&2; exit 2 ;;
      esac
    done
    [[ $fast =~ ^[0-9]+$ && $jobs =~ ^[0-9]+$ ]] || { echo "$usage" >&2; exit 2; }
    if [ -n "$cargo" ]; then
      [ -z "$compiler" ] || { echo "--cargo builds with the build host's prepared fork, so it takes no --compiler" >&2; exit 2; }
      if [ "$fast" -gt 0 ]; then out="$root/target/corpus/cargo"; else out="$root/corpus/cargo"; fi
      mkdir -p "$out" "$root/target/corpus/cargo"
      CARGO_TARGET_DIR="$root/target" timeout 1800 cargo build -q --release --manifest-path "$root/Cargo.toml" -p dangerc || exit 1
      timeout 36000 python3 -I "$root/scripts/corpus/cargo_run.py" --lock "$root/corpus/crates.lock" \
        --danger "$root/target/release/danger" --work "$root/target/corpus/cargo/packages" --fast "$fast" --jobs "$jobs" \
        > "$out/results.jsonl.new" 2> "$root/target/corpus/cargo/run.log" ||
        { echo "the Cargo corpus run failed:" >&2; tail -n 40 "$root/target/corpus/cargo/run.log" >&2; exit 1; }
      mv "$out/results.jsonl.new" "$out/results.jsonl"
      python3 -I "$root/scripts/corpus/report.py" "$out/results.jsonl" "${baseline[@]}" --cargo \
        --compiler "danger $(git -C "$root" rev-parse --short HEAD) through Cargo, with the build host's prepared fork" > "$out/report.md"
      sed -n '/^\*\*/p' "$out/report.md"
      exit 0
    fi
    [ -n "$compiler" ] || compiler="$sources/build/fast/rattle"
    if [ "$fast" -gt 0 ]; then out="$root/target/corpus"; else out="$root/corpus"; fi
    mkdir -p "$out" "$root/target/corpus"
    script=$(cat <<EOF
set -euo pipefail
base=\$HOME/corpus
mkdir -p "\$base/tool" "\$base/runs"
tool=\$(mktemp -d "\$base/tool/XXXXXX")
base64 -d << 'PAYLOAD' | tar -C "\$tool" -xz
$(tar -C "$root" -cz scripts/corpus/run.py corpus/crates.lock | base64)
PAYLOAD
cache_kb=\$(du -sk "\$base/cache" 2>/dev/null | cut -f1 || echo 0)
[ "\${cache_kb:-0}" -lt $cache_limit_kb ] || { echo "\$base/cache is over 10 GB" >&2; exit 1; }
for old in \$(ls -1d "\$base"/runs/* 2>/dev/null | head -n -2); do find "\$old" -delete; done
work=\$(mktemp -d "\$base/runs/XXXXXX")
sum=\$(sha256sum < $compiler | cut -c1-16)
echo "compiler \$sum" >&2
\${DANGER_LIMIT:-timeout} 60m python3 -I "\$tool/scripts/corpus/run.py" --lock "\$tool/corpus/crates.lock" --compiler $compiler --sources $sources \
  --work "\$work" --cache "\$base/cache" --fast $fast --jobs $jobs
find "\$tool" -delete
EOF
)
    printf '%s\n' "$script" | timeout 3900 sh -c "$host" > "$out/results.jsonl.new" 2> "$root/target/corpus/run.log" ||
      { echo "the corpus run failed:" >&2; cat "$root/target/corpus/run.log" >&2; exit 1; }
    mv "$out/results.jsonl.new" "$out/results.jsonl"
    python3 -I "$root/scripts/corpus/report.py" "$out/results.jsonl" "${baseline[@]}" \
      --compiler "the fork's dev compiler $(sed -n 's/^compiler //p' "$root/target/corpus/run.log")" > "$out/report.md"
    sed -n '/^\*\*/p' "$out/report.md"
    ;;
  one)
    crate= sources="\${RATTLE_SOURCES:-$remote_root/rattle/rattle}" sources_set= compiler=
    while [ $# -gt 0 ]; do
      case $1 in
        --sources) sources=$(host_path "$2"); sources_set=1; shift 2 ;;
        --compiler) compiler=$(host_path "$2"); shift 2 ;;
        -h|--help) echo "$usage"; exit 0 ;;
        -*) echo "$usage" >&2; exit 2 ;;
        *)
          [ -z "$crate" ] || { echo "$usage" >&2; exit 2; }
          crate=$1; shift ;;
      esac
    done
    [ -n "$crate" ] || { echo "$usage" >&2; exit 2; }
    [[ $crate =~ ^[A-Za-z0-9_.@+-]+$ ]] || { echo "invalid crate name: $crate" >&2; exit 2; }
    header=$(cat <<EOF
set -euo pipefail
base=\$HOME/corpus
mkdir -p "\$base/tool" "\$base/runs" "\$base/cache"
tool=\$(mktemp -d "\$base/tool/one-XXXXXX")
work=\$(mktemp -d "\$base/runs/one-XXXXXX")
trap 'rm -rf "\$tool" "\$work"' EXIT
base64 -d << 'PAYLOAD' | tar -C "\$tool" -xz
$(tar -C "$root" -cz scripts/corpus/run.py corpus/crates.lock | base64)
PAYLOAD
sources=$sources
compiler=$compiler
if [ -z "\$compiler" ]; then
  if [ -z "$sources_set" ] && [ -n "\${RATTLE:-}" ] && [ -x "\${RATTLE}" ]; then
    compiler="\$RATTLE"
  elif [ -x "\$sources/build/fast/rattle" ]; then
    compiler="\$sources/build/fast/rattle"
  else
    compiler="\$sources/build/rattle"
  fi
fi
[ -x "\$compiler" ] || { echo "no Rattle compiler at \$compiler (pass --sources or --compiler)" >&2; exit 1; }
\${DANGER_LIMIT:-timeout} 10m python3 -I - "\$tool" "\$work" "\$base/cache" "\$compiler" "\$sources" "$crate" << 'PY'
EOF
)
    body=$(cat << 'PY_BODY'
import hashlib
import importlib.util
import os
import shutil
import sys
import types

tool_dir, work_dir, cache_dir, compiler, sources, target_arg = sys.argv[1:7]
spec = importlib.util.spec_from_file_location("corpus_run", os.path.join(tool_dir, "scripts/corpus/run.py"))
run = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run)

os.makedirs(cache_dir, exist_ok=True)
os.makedirs(os.path.join(work_dir, "src"), exist_ok=True)
os.makedirs(os.path.join(work_dir, "out"), exist_ok=True)

compiler_sum = hashlib.sha256(open(compiler, "rb").read()).hexdigest()[:16]
library_out = os.path.join(cache_dir, "library", compiler_sum)
run.build_library(compiler, sources, library_out)

entries = run.read_lock(os.path.join(tool_dir, "corpus/crates.lock"), 0)
by_key = {f"{e['name']}@{e['version']}": e for e in entries}

if "@" in target_arg:
    matches = [e for e in entries if f"{e['name']}@{e['version']}" == target_arg]
else:
    matches = [e for e in entries if e["name"] == target_arg]
    if not matches:
        norm = target_arg.replace("-", "_")
        matches = [e for e in entries if e["name"].replace("-", "_") == norm]
    if len(matches) > 1:
        ranked = [e for e in matches if e["rank"] is not None]
        if len(ranked) == 1:
            matches = ranked

if not matches:
    sys.exit(f"crate `{target_arg}` is not in corpus/crates.lock")
if len(matches) > 1:
    choices = ", ".join(f"{e['name']}@{e['version']}" for e in matches)
    sys.exit(f"multiple versions match `{target_arg}`: {choices} (pass name@version)")

target = matches[0]
target_key = f"{target['name']}@{target['version']}"
needed = set(target["below"])

dep_sigs = {}
def dep_sig(key):
    if key not in dep_sigs:
        e = by_key[key]
        h = hashlib.sha256()
        h.update(f"{e['name']}@{e['version']}:{e['sha256']}".encode())
        h.update(("," + ",".join(sorted(e["features"]))).encode())
        for ext_name, dep_key in sorted(e["dependencies"].items()):
            h.update(f"|{ext_name}={dep_key}:{dep_sig(dep_key)}".encode())
        dep_sigs[key] = h.hexdigest()[:16]
    return dep_sigs[key]

ns = types.SimpleNamespace(compiler=compiler, sources=sources, work=work_dir, cache=cache_dir)
built = {}
dep_cache_root = os.path.join(cache_dir, "one", compiler_sum)

for entry in entries:
    key = f"{entry['name']}@{entry['version']}"
    if key not in needed:
        continue
    sig = dep_sig(key)
    cached_dir = os.path.join(dep_cache_root, f"{entry['name']}-{entry['version']}-{sig}")
    if os.path.exists(os.path.join(cached_dir, "done")):
        built[key] = {
            "name": entry["name"],
            "version": entry["version"],
            "compiled": True,
            "stage": "compiled",
            "interface": os.path.join(cached_dir, "lib.rti"),
            "codegen": os.path.join(cached_dir, "lib.rtc"),
            "export": os.path.join(cached_dir, "lib.rtg"),
        }
        continue
    res = run.compile_crate(ns, entry, built, library_out)
    built[key] = res
    if res.get("compiled"):
        tmp_dir = cached_dir + f".tmp.{os.getpid()}"
        os.makedirs(tmp_dir, exist_ok=True)
        for src_key, dst_name in (("interface", "lib.rti"), ("codegen", "lib.rtc"), ("export", "lib.rtg")):
            shutil.copy2(res[src_key], os.path.join(tmp_dir, dst_name))
        open(os.path.join(tmp_dir, "done"), "w").close()
        try:
            os.replace(tmp_dir, cached_dir)
        except OSError:
            shutil.rmtree(tmp_dir, ignore_errors=True)
        if os.path.exists(os.path.join(cached_dir, "done")):
            res["interface"] = os.path.join(cached_dir, "lib.rti")
            res["codegen"] = os.path.join(cached_dir, "lib.rtc")
            res["export"] = os.path.join(cached_dir, "lib.rtg")

full_log = []
orig_run = run.run
def capturing_run(arguments, log):
    part = []
    ok = orig_run(arguments, part)
    full_log.extend(part)
    log.extend(part)
    return ok

run.run = capturing_run
res = run.compile_crate(ns, target, built, library_out)
rank = f"#{target['rank']}" if target["rank"] is not None else "dep"
secs = res.get("seconds", 0.0)
print(f"{target['name']} {target['version']} ({rank}) [{compiler_sum}]: {res['stage']} in {secs:.2f}s")

if res["stage"] == "dependency":
    blocked = res.get("blocked_by", [])
    print(f"blocked by: {', '.join(blocked)}")
    for bkey in blocked:
        dep_res = built.get(bkey, {})
        print(f"\n--- dependency {bkey} ({dep_res.get('stage', 'unknown')}) ---")
        dep_log = dep_res.get("log", "").strip()
        if dep_log:
            print(dep_log)
elif full_log:
    text = "".join(full_log)
    if text:
        sys.stdout.write(text)
        if not text.endswith("\n"):
            sys.stdout.write("\n")

sys.exit(0 if res.get("compiled") else 1)
PY
PY_BODY
)
    printf '%s\n%s\n' "$header" "$body" | timeout 660 sh -c "$host"
    ;;
  diff)
    [ $# -eq 2 ] || { echo "$usage" >&2; exit 2; }
    old=$1 new=$2
    [ -f "$old" ] || { echo "file not found: $old" >&2; exit 2; }
    [ -f "$new" ] || { echo "file not found: $new" >&2; exit 2; }
    python3 -I - "$old" "$new" << 'PY'
import json
import re
import sys

old_path, new_path = sys.argv[1], sys.argv[2]

def load(path):
    rows = {}
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            rows[f"{r['name']}@{r['version']}"] = r
    return rows

def first_error_headline(log):
    if not log:
        return ""
    m = re.search(r"^error: (.*)$", log, re.MULTILINE)
    if m:
        return m.group(1).strip()[:100]
    for line in log.splitlines():
        if line.strip():
            return line.strip()[:100]
    return ""

def fmt_rank(r):
    return f"#{r['rank']}" if r.get("rank") is not None else "dep"

def sort_key(item):
    r = item[2]
    return (0 if r.get("rank") is not None else 1, r.get("rank") or 0, r["name"], r["version"])

def fmt_delta(delta):
    return f"+{delta}" if delta > 0 else str(delta)

old = load(old_path)
new = load(new_path)

old_ranked = [r for r in old.values() if r.get("rank") is not None]
new_ranked = [r for r in new.values() if r.get("rank") is not None]
old_ranked_ok = sum(1 for r in old_ranked if r.get("stage") == "compiled")
new_ranked_ok = sum(1 for r in new_ranked if r.get("stage") == "compiled")
old_all_ok = sum(1 for r in old.values() if r.get("stage") == "compiled")
new_all_ok = sum(1 for r in new.values() if r.get("stage") == "compiled")

print(f"Ranked: {old_ranked_ok}/{len(old_ranked)} -> {new_ranked_ok}/{len(new_ranked)} ({fmt_delta(new_ranked_ok - old_ranked_ok)})")
print(f"Total:  {old_all_ok}/{len(old)} -> {new_all_ok}/{len(new)} ({fmt_delta(new_all_ok - old_all_ok)})")

newly_compiled = []
regressed = []
dep_to_front = []
other_changes = []

for key, new_r in new.items():
    if key not in old:
        continue
    old_r = old[key]
    old_stage = old_r.get("stage", "")
    new_stage = new_r.get("stage", "")
    if old_stage == new_stage:
        continue
    item = (key, old_r, new_r)
    if old_stage != "compiled" and new_stage == "compiled":
        newly_compiled.append(item)
    elif old_stage == "compiled" and new_stage != "compiled":
        regressed.append(item)
    elif old_stage == "dependency" and new_stage == "front":
        dep_to_front.append(item)
    else:
        other_changes.append(item)

print(f"\nNewly compiled ({len(newly_compiled)}):")
if newly_compiled:
    for key, old_r, new_r in sorted(newly_compiled, key=sort_key):
        print(f"  + {key} ({fmt_rank(new_r)}): {old_r['stage']} -> compiled")
else:
    print("  (none)")

print(f"\nRegressed ({len(regressed)}):")
if regressed:
    for key, old_r, new_r in sorted(regressed, key=sort_key):
        err = first_error_headline(new_r.get("log", ""))
        suffix = f"  -- {err}" if err else ""
        print(f"  - {key} ({fmt_rank(new_r)}): compiled -> {new_r['stage']}{suffix}")
else:
    print("  (none)")

print(f"\nMoved dependency -> front ({len(dep_to_front)}):")
if dep_to_front:
    for key, old_r, new_r in sorted(dep_to_front, key=sort_key):
        err = first_error_headline(new_r.get("log", ""))
        suffix = f"  -- {err}" if err else ""
        print(f"  ~ {key} ({fmt_rank(new_r)}): dependency -> front{suffix}")
else:
    print("  (none)")

if other_changes:
    print(f"\nOther stage changes ({len(other_changes)}):")
    for key, old_r, new_r in sorted(other_changes, key=sort_key):
        err = first_error_headline(new_r.get("log", ""))
        suffix = f"  -- {err}" if err else ""
        print(f"  * {key} ({fmt_rank(new_r)}): {old_r['stage']} -> {new_r['stage']}{suffix}")
PY
    ;;
  *) echo "$usage" >&2; exit 2 ;;
esac
