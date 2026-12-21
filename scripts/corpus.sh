#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/corpus.sh lock [--count N]
       scripts/corpus.sh run [--fast N] [--compiler PATH] [--sources DIR] [--jobs N] [--baseline RESULTS]
       scripts/corpus.sh run --cargo [--fast N] [--jobs N] [--baseline RESULTS]

Measures how much of crates.io Danger's Rust dialect compiles.

lock  resolves the top N crates on crates.io by recent downloads (default 200), with their
      dependencies for x86-64 Linux, into corpus/crates.lock, pinned by name, version and sha256.
      It reads only crates.io's API and index, never a crate's source.
run   compiles every crate in the lock on the build host, under DANGER_LIMIT (default timeout), with the fork's
      Rust dialect, unproved, and writes corpus/results.jsonl and corpus/report.md. With --fast N,
      only the crates ranked N or higher and their dependencies, into target/corpus/ instead.
      Each .crate is checked against the lock's sha256 and extracted into a fresh folder. Nothing
      in a crate runs: no build script, no procedural macro, no test, no Cargo.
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
case ${1:-} in run) source "$root/scripts/build-host.sh" ;; esac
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
  *) echo "$usage" >&2; exit 2 ;;
esac
