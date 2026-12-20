#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/bench-quiet.sh [--rounds N] [--quiet-load L] [--quiet-deadline SECONDS] [BENCH.rs]...

Measures the benchmarks on a quiet build host, and only there. Each benchmark is built six ways:
Rattle O3 release, LLVM release, LLVM release without noalias, LLVM with checks on, rustc -O and
rustc -O with checks on. Builds take an ordinary lane. The runs then take \`lane --both\`, so that
no other build runs, and ~/light.lock, so no \`light\` job runs, wait until the host's 1-minute load
average is below L (default 2), which a job that takes no lock still raises, and run
N interleaved rounds (default 11), each run pinned with taskset to the performance cores, CPUs
0-15. If the load stays at or above L past the deadline (default 1800 s), it fails and reports
nothing, since only quiet numbers are kept. It prints each build's median, minimum and maximum of
the time the program reports, and the spread, (max - min) / median. Every build of a benchmark has
to print the same output, apart from its timing lines.

The benchmarks default to bench/*.rs. DANGER_BUILD_HOST is the build host's shell, as in
\`danger build\`. On the host, the builds use scripts/rattle-build.sh and its defaults."
root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
rounds=11 quiet_load=2 quiet_deadline=1800 benches=()
while [ $# -gt 0 ]; do
  case $1 in
    --rounds) rounds=$2; shift 2 ;;
    --quiet-load) quiet_load=$2; shift 2 ;;
    --quiet-deadline) quiet_deadline=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) benches+=("$1"); shift ;;
  esac
done
[ ${#benches[@]} -gt 0 ] || benches=("$root"/bench/*.rs)
host=${DANGER_BUILD_HOST:-"ssh -o BatchMode=yes diligence \"pct exec 222 -- su - builder -c 'bash -s'\""}
remote_dir='$HOME/dg/bench-quiet'

names=()
for bench in "${benches[@]}"; do names+=("$(basename "${bench%.rs}")"); done
staging=$(mktemp -d)
trap 'find "$staging" -type f -delete; find "$staging" -depth -type d -empty -delete' EXIT
cp -- "${benches[@]}" "$root/scripts/rattle-build.sh" "$staging/"
{ printf 'set -e; mkdir -p %s/src; find %s -type f -delete; exec tar -C %s/src -x\n' \
    "$remote_dir" "$remote_dir" "$remote_dir"; tar -C "$staging" -c .; } \
  | timeout 600 sh -c "$host" || { echo "cannot send the benchmarks to the build host" >&2; exit 1; }

host_script=$(cat <<EOF
set -uo pipefail
export PATH=\$HOME/bin:\$HOME/.cargo/bin:\$PATH
dir=$remote_dir
builtin cd "\$dir"
mkdir -p bin out
names="${names[*]}"
builds="rattle-o3-release llvm-release llvm-release-noalias llvm-checked rustc rustc-checked"
build_all() {
  set -e
  for name in \$names; do
    source=src/\$name.rs
    bash src/rattle-build.sh --backend rattle-o3 --release --target-cpu x86-64-v3 \$source bin/\$name.rattle-o3-release
    bash src/rattle-build.sh --backend llvm --release --target-cpu x86-64-v3 \$source bin/\$name.llvm-release
    bash src/rattle-build.sh --backend llvm --target-cpu x86-64-v3 \$source bin/\$name.llvm-checked
    bash src/rattle-build.sh --backend llvm --release --no-alias-attributes --target-cpu x86-64-v3 \$source \
      bin/\$name.llvm-release-noalias
    rustc -O -C target-cpu=x86-64-v3 --edition 2021 -o bin/\$name.rustc \$source
    rustc -O -C overflow-checks=on -C target-cpu=x86-64-v3 --edition 2021 -o bin/\$name.rustc-checked \$source
  done
}
measure_all() {
  set -u
  waited=0
  while :; do
    load=\$(cut -d ' ' -f 1 /proc/loadavg)
    awk -v load="\$load" -v limit=$quiet_load 'BEGIN { exit !(load < limit) }' && break
    if [ \$waited -ge $quiet_deadline ]; then
      echo "bench-quiet: the load average stayed at \$load, not below $quiet_load, for $quiet_deadline s" >&2
      exit 3
    fi
    sleep 15
    waited=\$((waited + 15))
  done
  echo "bench-quiet: load \$load after \$waited s of waiting" >&2
  for round in \$(seq 1 $rounds); do
    for name in \$names; do
      for build in \$builds; do
        timeout 300 taskset -c 0-15 bin/\$name.\$build > out/\$name.\$build.\$round.out 2> out/\$name.\$build.\$round.err
        echo \$? > out/\$name.\$build.\$round.status
      done
    done
  done
  cut -d ' ' -f 1 /proc/loadavg > out/load.after
}
export -f build_all measure_all
export names builds
find bin out -type f -delete
lane 60m bash -c build_all > out/build.log 2>&1 || { tail -n 30 out/build.log >&2; exit 1; }
lane --both 2h flock -w 3600 "\$HOME/light.lock" bash -c measure_all >&2 || exit 1
tar -c out
EOF
)
work="$root/target/bench-quiet"
mkdir -p "$work"
find "$work" -type f -delete
printf '%s\n' "$host_script" | timeout 5h sh -c "$host" > "$work/out.tar" && [ -s "$work/out.tar" ] \
  && tar -C "$work" -xf "$work/out.tar" || { echo "the quiet runs failed" >&2; exit 1; }

milliseconds() {
  sed -n 's/.*finished in \([0-9.]*\)\(µs\|ms\|s\|ns\)$/\1 \2/p' "$1" | tail -n 1 \
    | awk '{ scale = ($2 == "s") ? 1000 : ($2 == "ms") ? 1 : ($2 == "µs") ? 0.001 : 0.000001; printf "%.2f\n", $1 * scale }'
}

failures=0
echo "load average after the runs: $(cat "$work/out/load.after")"
printf '%-18s %-22s %10s %10s %10s %8s\n' benchmark build median min max spread
for name in "${names[@]}"; do
  reference=
  for build in rattle-o3-release llvm-release llvm-release-noalias llvm-checked rustc rustc-checked; do
    times=()
    for round in $(seq 1 "$rounds"); do
      base=$work/out/$name.$build.$round
      if [ "$(cat "$base.status" 2>/dev/null)" != 0 ]; then
        echo "$name $build round $round failed with status $(cat "$base.status" 2>/dev/null || echo none)" >&2
        failures=$((failures + 1))
        continue
      fi
      kept=$(grep -v -E '[0-9.]+(µs|ms|s|ns)' "$base.out" | md5sum)
      [ -n "$reference" ] || reference=$kept
      if [ "$kept" != "$reference" ]; then
        echo "$name $build round $round printed something else" >&2
        failures=$((failures + 1))
      fi
      times+=("$(milliseconds "$base.err")")
    done
    [ ${#times[@]} -gt 0 ] || continue
    printf '%s\n' "${times[@]}" | sort -g | awk -v name="$name" -v build="$build" '
      { value[NR] = $1 }
      END {
        median = value[int((NR + 1) / 2)]
        printf "%-18s %-22s %8.1f ms %8.1f ms %8.1f ms %7.1f%%\n", name, build, median, value[1], value[NR],
          100 * (value[NR] - value[1]) / median
      }'
  done
done
[ "$failures" -eq 0 ]
