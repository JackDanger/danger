#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/bench-quiet.sh --compare-dir HOST_DIR [--with-danger-o3] [--rounds N] [TASK...]
       scripts/bench-quiet.sh [--rounds N] [--quiet-deadline SECONDS] [--report-only] [--verified] [BENCH.rs]...
       scripts/bench-quiet.sh [--rounds N] [--quiet-deadline SECONDS] [--report-only]
           --bin NAME=PATH... --case NAME='ARGS <INPUT'...

Measures on a quiet build host, and only there. The runs take DANGER_QUIET_LANE (default timeout),
a command that keeps every other build off the host, on CPUs 0-15, which the host keeps free of
other work, and the builds take DANGER_LANE (default timeout). Before each of N
interleaved rounds (default 11) it waits until no other thread that last ran on CPUs 0-15 used
more than 5% of a CPU over 5 s. If that takes longer than the deadline (default 1800 s in all),
it fails and reports nothing, since only quiet numbers are kept. It prints each build's median,
minimum and maximum time and the spread, (max - min) / median. --report-only prints the report
of the last run again, from target/bench-quiet, without running anything.

With --compare-dir, run the binaries staged by bench/compare.py on the host. Each
round checks every output and records fresh-process times in target/bench-quiet/compare.csv.
Use --with-danger-o3 when the directory includes the fourth, Danger-to-Rattle build.

With BENCH.rs files, each benchmark is built seven ways: Rattle O3 release, LLVM release, LLVM
release without noalias, LLVM release with #![panic(unwind)] and --panic unwind, LLVM with checks
on, rustc -O and rustc -O with checks on. The unwind build is docs/unwinding.md's speed gate: it
must run within the spread of rustc -O, whose default also unwinds. The runs take one thread per
physical core among CPUs 0-15. The time is the one
the program reports, and every build has to print the same output, apart from its timing lines.
The benchmarks default to bench/*.rs, built with scripts/rattle-build.sh and its defaults.

With --verified, build the seven release benchmarks (or the named .rs files) with the
release proof kit and mir-llvm on the host. Compare against rustc -O for x86-64-v3.
Require an axiom-free verdict, identical stdout and a median no slower than rustc on each benchmark. Keep
raw results and times.csv in target/bench-quiet/verified. Use the same names and
round count with --report-only.

With --bin, nothing is built. Each --bin names a binary already on the build host, and each
--case a command line to run it with, and the file on the build host its stdin reads. Every
binary runs every case each round, on all of CPUs 0-15, with stdout to /dev/null. The time is
the wall time of the whole process, and a run fails if it exits nonzero. The report compares
each binary's median with the first --bin's.

DANGER_BUILD_HOST is the build host's shell, as in \`danger build\`."
root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
compare_dir='' extra_backend='' columns=3 rounds=11 quiet_deadline=1800 report_only=false verified=false benches=() bins=() cases=()
while [ $# -gt 0 ]; do
  case $1 in
    --compare-dir) compare_dir=$2; shift 2 ;;
    --with-danger-o3) extra_backend=--with-danger-o3; columns=4; shift ;;
    --rounds) rounds=$2; shift 2 ;;
    --quiet-deadline) quiet_deadline=$2; shift 2 ;;
    --verified) verified=true; shift ;;
    --report-only) report_only=true; shift ;;
    --bin) bins+=("$2"); shift 2 ;;
    --case) cases+=("$2"); shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) benches+=("$1"); shift ;;
  esac
done
if [[ -n $extra_backend && -z $compare_dir ]]; then
  echo "--with-danger-o3 needs --compare-dir" >&2
  exit 2
fi
if [[ $verified == true && ( -n $compare_dir || ${#bins[@]} -gt 0 || ${#cases[@]} -gt 0 ) ]]; then
  echo "--verified takes only .rs benchmarks" >&2
  exit 2
fi
[[ "$rounds" =~ ^[1-9][0-9]*$ && "$quiet_deadline" =~ ^[0-9]+$ ]] || exit 2
if [[ $report_only == false ]]; then
  source "$root/scripts/build-host.sh"
else
  remote_root=''
fi
work="$root/target/bench-quiet"

if [ "$verified" = true ]; then
  mode=verified
  work="$work/verified"
  if [ ${#benches[@]} -eq 0 ]; then
    benches=("$root"/bench/{collatz,collatz_wrapping,sieve_matmul,alias_kernel,mpmc_handwritten,word_frequency,generic_dispatch}.rs)
  fi
elif [ -n "$compare_dir" ]; then
  mode=compare
  [ ${#bins[@]} -eq 0 ] && [ ${#cases[@]} -eq 0 ] && [ "$report_only" = false ] || exit 2
elif [ ${#bins[@]} -gt 0 ] || [ ${#cases[@]} -gt 0 ]; then
  mode=bin
  [ ${#bins[@]} -gt 0 ] && [ ${#cases[@]} -gt 0 ] || { echo "--bin and --case go together" >&2; exit 2; }
  [ ${#benches[@]} -eq 0 ] || { echo "--bin measures prebuilt binaries, not BENCH.rs files" >&2; exit 2; }
  work="$work/bin"
  for spec in "${bins[@]}" "${cases[@]}"; do
    [[ $spec == *=* ]] || { echo "expected NAME=VALUE, not $spec" >&2; exit 2; }
    [[ ${spec%%=*} =~ ^[A-Za-z0-9._-]+$ ]] || { echo "names are letters, digits, dot, dash and underscore: $spec" >&2; exit 2; }
  done
  for spec in "${cases[@]}"; do
    [[ $spec == *'<'* ]] || { echo "a case ends with <INPUT: $spec" >&2; exit 2; }
  done
else
  mode=rs
  [ ${#benches[@]} -gt 0 ] || benches=("$root"/bench/*.rs)
fi
remote_dir="$remote_root/bench-quiet"
[ $mode = bin ] && remote_dir="$remote_root/bench-quiet-bin"

quiet_functions=$(cat <<'EOF'
performance_threads() {
  for cpu in $(seq 0 15); do
    first=$(cut -d , -f 1 /sys/devices/system/cpu/cpu$cpu/topology/thread_siblings_list)
    [ "${first%-*}" = $cpu ] && printf '%s\n' $cpu
  done | paste -sd ,
}
thread_ticks() {
  awk '{ sub(/^.*\) /, ""); print FILENAME, $12 + $13, $37 }' /proc/[0-9]*/task/[0-9]*/stat 2>/dev/null
}
busiest_performance_thread() {
  thread_ticks > out/ticks.before
  sleep 5
  thread_ticks | awk -v self=$$ '
    NR == FNR { before[$1] = $2; next }
    ($1 in before) && $3 < 16 && $1 !~ "^/proc/" self "/" {
      used = $2 - before[$1]
      if (used > most) { most = used; who = $1 }
    }
    END { printf "%d %s\n", most, who }' out/ticks.before -
}
wait_until_quiet() {
  while :; do
    read -r ticks who < <(busiest_performance_thread)
    [ "$ticks" -le 25 ] && return 0
    if [ $SECONDS -ge $quiet_deadline ]; then
      echo "bench-quiet: $who used $ticks of 500 ticks on CPUs 0-15 after $SECONDS s of waiting" >&2
      exit 3
    fi
  done
}
export -f performance_threads thread_ticks busiest_performance_thread wait_until_quiet
EOF
)

if [ "$mode" = compare ]; then
  mkdir -p "$work"
  tasks=
  if [ ${#benches[@]} -gt 0 ]; then
    tasks="--tasks $(printf '%q ' "${benches[@]}")"
  fi
  # Keep this run isolated from the other two modes and only replace a
  # previous CSV once all programs have produced the expected output.
  temp=$(mktemp "$work/compare.XXXXXX")
  trap 'rm -f "$temp"' EXIT
  cat <<EOF | timeout 1h sh -c "$host" > "$temp"
set -eu
cd $(printf %q "$compare_dir")
export quiet_deadline=$quiet_deadline
$quiet_functions
compare_all() {
  set -eu
  mkdir -p out
  cores=\$(performance_threads)
  warmups=3
  for round in \$(seq 1 $rounds); do
    wait_until_quiet
    taskset -c "\$cores" python3 compare.py measure . $extra_backend --seed "\$((42 + round))" --defer-parity --rounds 1 --warmups "\$warmups" --csv out/round.csv $tasks >&2
    if [ "\$round" = 1 ]; then head -1 out/round.csv; fi
    tail -1 out/round.csv
    warmups=0
  done
}
export -f compare_all
\${DANGER_QUIET_LANE:-timeout} 55m bash -c compare_all
EOF
  awk -F, -v rounds="$rounds" -v columns="$columns" '
    NR == 1 { cols = NF; if (!cols || cols % columns) exit 1 }
    NF != cols { exit 1 }
    NR > 1 { for (i = 1; i <= NF; i++) if ($i !~ /^[0-9]+([.][0-9]+)?$/) exit 1 }
    END { if (NR != rounds + 1) exit 1 }
  ' "$temp" || { echo "incomplete comparison data" >&2; exit 1; }
  mv "$temp" "$work/compare.csv"
  echo "Wrote $work/compare.csv"
  python3 "$root/bench/parity.py" "$work/compare.csv"
  exit
fi

fetch_results() {
  mkdir -p "$work"
  if [ -d "$work/out" ]; then find "$work/out" -type f -delete; fi
  if [ "$mode" = verified ]; then rm -f "$work/times.csv"; fi
  if ! printf '%s\n' "$1" | timeout 5h sh -c "$host" > "$work/out.tar" ||
      [ ! -s "$work/out.tar" ] || ! tar -C "$work" -xf "$work/out.tar"; then
    echo "the quiet runs failed" >&2
    exit 1
  fi
}

names=()
for bench in "${benches[@]}"; do
  name=$(basename "${bench%.rs}")
  [[ $name =~ ^[a-zA-Z0-9_][a-zA-Z0-9_.-]*$ && $bench == *.rs ]] || { echo "expected NAME.rs: $bench" >&2; exit 2; }
  names+=("$name")
done
run_on_host() {
  staging=$(mktemp -d)
  trap 'find "$staging" -type f -delete; find "$staging" -depth -type d -empty -delete' EXIT
  cp -- "${benches[@]}" "$root/scripts/rattle-build.sh" "$root/scripts/rattle-verdict.sh" "$staging/"
  if [ "$verified" = true ]; then
    remote_dir=$(echo 'mktemp -d /tmp/danger-verified.XXXXXXXX' | sh -c "$host")
    [[ $remote_dir =~ ^/tmp/danger-verified[.][a-zA-Z0-9]{8}$ ]] || exit 1
  fi
  { printf 'set -e; mkdir -p %s/src; find %s -type f -delete; exec tar -C %s/src -x\n' \
      "$remote_dir" "$remote_dir" "$remote_dir"; tar -C "$staging" -c .; } \
    | timeout 600 sh -c "$host" || { echo "cannot send the benchmarks to the build host" >&2; exit 1; }

  host_script=$(cat <<EOF
set -uo pipefail
export PATH=\$HOME/bin:\$HOME/.cargo/bin:\$PATH
dir=$remote_dir
builtin cd "\$dir" || exit 1
if [ "$verified" = true ]; then
  trap 'find "\$dir" -depth -delete' EXIT
  export RATTLE_VERDICTS=\$dir/verdicts
fi
mkdir -p bin out
names="${names[*]}"
builds="rattle-o3-release llvm-release llvm-release-noalias llvm-unwind-release llvm-checked rustc rustc-checked"
if [ "$verified" = true ]; then builds="llvm-verified rustc"; fi
quiet_deadline=$quiet_deadline
build_all() {
  set -e
  for name in \$names; do
    source=src/\$name.rs
    if [ "$verified" = true ]; then
      # Give every build its own record, including two inputs that produce identical MIR.
      records="\$RATTLE_VERDICTS/\$name"
      RATTLE_VERDICTS="\$records" bash src/rattle-verdict.sh --llvm --release --target-cpu x86-64-v3 "\$source" "bin/\$name.llvm-verified"
      cp "\$records"/*/provenance "out/\$name.provenance"
      grep -qx 'axioms none' "out/\$name.provenance" || { echo "verdict for \$name uses axioms" >&2; exit 1; }
      rustc -O -C target-cpu=x86-64-v3 --edition 2021 -o "bin/\$name.rustc" "\$source"
      sha256sum "\$source" "bin/\$name.llvm-verified" "bin/\$name.rustc" >> out/SHA256SUMS
      continue
    fi
    bash src/rattle-build.sh --backend rattle-o3 --release --target-cpu x86-64-v3 \$source bin/\$name.rattle-o3-release
    bash src/rattle-build.sh --backend llvm --release --target-cpu x86-64-v3 \$source bin/\$name.llvm-release
    bash src/rattle-build.sh --backend llvm --target-cpu x86-64-v3 \$source bin/\$name.llvm-checked
    bash src/rattle-build.sh --backend llvm --release --no-alias-attributes --target-cpu x86-64-v3 \$source \
      bin/\$name.llvm-release-noalias
    bash src/rattle-build.sh --backend llvm --release --panic-unwind --target-cpu x86-64-v3 \$source \
      bin/\$name.llvm-unwind-release
    rustc -O -C target-cpu=x86-64-v3 --edition 2021 -o bin/\$name.rustc \$source
    rustc -O -C overflow-checks=on -C target-cpu=x86-64-v3 --edition 2021 -o bin/\$name.rustc-checked \$source
  done
}
$quiet_functions
measure_all() {
  set -u
  cores=\$(performance_threads)
  echo "bench-quiet: one thread per physical performance core: \$cores" >&2
  for round in \$(seq 1 $rounds); do
    wait_until_quiet
    echo "round \$round quiet after \$SECONDS s" >> out/quiet.log
    for name in \$names; do
      for build in \$builds; do
        timeout 300 taskset -c \$cores bin/\$name.\$build > out/\$name.\$build.\$round.out 2> out/\$name.\$build.\$round.err
        echo \$? > out/\$name.\$build.\$round.status
      done
    done
  done
  find out -name ticks.before -delete
}
export -f build_all measure_all
export names builds quiet_deadline
find bin out -type f -delete
\${DANGER_LANE:-timeout} 60m bash -c build_all > out/build.log 2>&1 || { tail -n 30 out/build.log >&2; exit 1; }
\${DANGER_QUIET_LANE:-timeout} 2h bash -c measure_all >&2 || exit 1
tar -c out
EOF
  )
  fetch_results "$host_script"
}

run_bins_on_host() {
  local spec declarations=""
  for spec in "${bins[@]}"; do
    declarations+="bin_names+=($(printf %q "${spec%%=*}")); bin_paths+=($(printf %q "${spec#*=}"))"$'\n'
  done
  for spec in "${cases[@]}"; do
    local command=${spec#*=}
    local arguments=${command%<*} input=${command##*<}
    input=$(echo "$input" | sed 's/^ *//; s/ *$//')
    declarations+="case_names+=($(printf %q "${spec%%=*}")); case_arguments+=($(printf %q "$arguments")); case_inputs+=($(printf %q "$input"))"$'\n'
  done
  host_script=$(cat <<EOF
set -uo pipefail
export PATH=\$HOME/bin:\$PATH
dir=$remote_dir
mkdir -p "\$dir/out"
builtin cd "\$dir"
find out -type f -delete
bin_names=() bin_paths=() case_names=() case_arguments=() case_inputs=()
$declarations
for path in "\${bin_paths[@]}" "\${case_inputs[@]}"; do
  [ -e "\$path" ] || { echo "bench-quiet: \$path is not on the build host" >&2; exit 1; }
done
quiet_deadline=$quiet_deadline
$quiet_functions
measure_bins() {
  set -u
  for round in \$(seq 1 $rounds); do
    wait_until_quiet
    echo "round \$round quiet after \$SECONDS s" >> out/quiet.log
    for c in "\${!case_names[@]}"; do
      for b in "\${!bin_names[@]}"; do
        read -ra arguments <<< "\${case_arguments[\$c]}"
        start=\$EPOCHREALTIME
        timeout 900 taskset -c 0-15 "\${bin_paths[\$b]}" "\${arguments[@]}" < "\${case_inputs[\$c]}" > /dev/null 2> /dev/null
        status=\$?
        end=\$EPOCHREALTIME
        echo "\${case_names[\$c]} \${bin_names[\$b]} \$round \$status \$(awk "BEGIN { printf \\"%.2f\\", (\$end - \$start) * 1000 }")" >> out/times
      done
    done
  done
  find out -name ticks.before -delete
}
export -f measure_bins
export quiet_deadline
declare -p bin_names bin_paths case_names case_arguments case_inputs > out/spec
\${DANGER_QUIET_LANE:-timeout} 3h bash -c 'source out/spec; measure_bins' >&2 || exit 1
tar -c out
EOF
  )
  fetch_results "$host_script"
}

report_bins() {
  local failures
  failures=$(awk '$4 != 0' "$work/out/times" | tee /dev/stderr | wc -l)
  cat "$work/out/quiet.log"
  printf '%-18s %-14s %10s %10s %10s %8s %10s\n' case binary median min max spread "vs first"
  awk '
    $4 == 0 { key = $1 SUBSEP $2; n[key]++; t[key, n[key]] = $5; if (!($1 in seen)) { seen[$1]; cases[++nc] = $1 }
              if (!($2 in known)) { known[$2]; bins[++nb] = $2 } }
    END {
      for (c = 1; c <= nc; c++) {
        first = ""
        for (b = 1; b <= nb; b++) {
          key = cases[c] SUBSEP bins[b]
          if (!(key in n)) continue
          m = n[key]
          for (i = 1; i <= m; i++) v[i] = t[key, i]
          for (i = 2; i <= m; i++) for (j = i; j > 1 && v[j - 1] > v[j]; j--) { x = v[j]; v[j] = v[j - 1]; v[j - 1] = x }
          median = v[int((m + 1) / 2)]
          if (first == "") first = median
          printf "%-18s %-14s %7.1f ms %7.1f ms %7.1f ms %7.1f%% %9.3fx\n", cases[c], bins[b], median, v[1], v[m],
            100 * (v[m] - v[1]) / median, median / first
        }
      }
    }' "$work/out/times"
  [ "$failures" -eq 0 ]
}

if [ $mode = bin ]; then
  if [ "$report_only" = false ]; then run_bins_on_host; fi
  [ -f "$work/out/times" ] || { echo "no run in $work to report" >&2; exit 1; }
  report_bins
  exit
fi

if [ "$report_only" = false ]; then run_on_host; fi
if [ "$mode" = verified ]; then
  exec python3 "$root/bench/verified.py" "$work" "$rounds" "${names[@]}"
fi
[ -d "$work/out" ] || { echo "no run in $work to report" >&2; exit 1; }

milliseconds() {
  sed -n 's/.*finished in \([0-9.]*\)\(µs\|ms\|s\|ns\)$/\1 \2/p' "$1" | tail -n 1 \
    | awk '{ scale = ($2 == "s") ? 1000 : ($2 == "ms") ? 1 : ($2 == "µs") ? 0.001 : 0.000001; printf "%.2f\n", $1 * scale }'
}

failures=0
cat "$work/out/quiet.log"
printf '%-18s %-22s %10s %10s %10s %8s\n' benchmark build median min max spread
for name in "${names[@]}"; do
  reference=
  for build in rattle-o3-release llvm-release llvm-release-noalias llvm-unwind-release llvm-checked rustc rustc-checked; do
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
