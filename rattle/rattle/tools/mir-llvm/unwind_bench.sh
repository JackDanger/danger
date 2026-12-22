#!/bin/bash
set -uo pipefail

usage="usage: unwind_bench.sh --rattle COMPILER --sources RATTLE_DIR --work DIR [--rounds N] [--noise FRACTION] BENCH.rs...

The speed gate of Danger's docs/unwinding.md, section 7: builds each benchmark, such as Danger's
bench/*.rs, as a release build with #![panic(unwind)] added, by the LLVM back end with --panic
unwind, and with rustc -O, whose default is also to unwind. Runs the two N times, interleaved,
checks that they print the same stdout, and prints the median wall time of each. A benchmark fails
the gate when the LLVM build's median exceeds rustc's by more than the noise fraction, 0.03 unless
given. Run it under scripts/bench-quiet.sh on the build host, whose quiet cores it needs."
rattle= sources= work= rounds=5 noise=0.03 programs=()
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    --rounds) rounds=$2; shift 2 ;;
    --noise) noise=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) programs+=("$1"); shift ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] && [ ${#programs[@]} -gt 0 ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
run_limit=${RUN_LIMIT:-600}
library=$work/library/$(sha256sum < "$rattle" | cut -c1-16)/unwind-release
"$here/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode release --panic unwind \
  --output "$library" || { echo "no unwind library"; exit 1; }
interfaces=() library_mir=()
for crate in "${crates[@]}"; do
  interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  library_mir+=("$library/$crate/$crate.rtm")
done

nanoseconds() {
  local start end
  start=$(date +%s%N)
  timeout "$run_limit" "$@" > /dev/null 2>&1
  end=$(date +%s%N)
  echo $((end - start))
}

median() {
  sort -n | awk '{ value[NR] = $1 } END { print (NR % 2) ? value[(NR + 1) / 2] : int((value[NR / 2] + value[NR / 2 + 1]) / 2) }'
}

failures=0
printf '%-22s %-14s %-14s %-8s %s\n' program rustc-ms llvm-ms ratio gate
for program in "${programs[@]}"; do
  name=$(basename "${program%.rs}")
  dir=$work/$name
  mkdir -p "$dir"
  { echo '#![panic(unwind)]'; cat "$program"; } > "$dir/$name.rs"
  if ! rustc -O --edition 2021 -o "$dir/rustc" "$program" > "$dir/rustc.build" 2>&1; then
    echo "$name: rustc refuses it"
    failures=$((failures + 1))
    continue
  fi
  if ! "$rattle" mir --panic unwind --no-debug-assertions "$name" --crate-name "$name" --output "$dir/$name.rtm" \
    --library-crates "$crate_list" "${interfaces[@]}" "$dir/$name.rs" > "$dir/mir.build" 2>&1 \
    || ! "$here/compile.sh" --unwind --crate "$name" --output "$dir/llvm" "${library_mir[@]}" "$dir/$name.rtm" \
      > "$dir/llvm.build" 2>&1; then
    echo "$name: no LLVM build"
    failures=$((failures + 1))
    continue
  fi
  timeout "$run_limit" "$dir/rustc" > "$dir/rustc.out" 2> /dev/null
  timeout "$run_limit" "$dir/llvm" > "$dir/llvm.out" 2> /dev/null
  if ! cmp -s "$dir/rustc.out" "$dir/llvm.out"; then
    echo "$name: the builds print different lines"
    failures=$((failures + 1))
    continue
  fi
  : > "$dir/rustc.times"
  : > "$dir/llvm.times"
  for _ in $(seq 1 "$rounds"); do
    nanoseconds "$dir/rustc" >> "$dir/rustc.times"
    nanoseconds "$dir/llvm" >> "$dir/llvm.times"
  done
  rustc_median=$(median < "$dir/rustc.times")
  llvm_median=$(median < "$dir/llvm.times")
  verdict=$(awk -v r="$rustc_median" -v l="$llvm_median" -v n="$noise" 'BEGIN { ratio = l / r; printf "%.3f %s", ratio, (ratio <= 1 + n) ? "pass" : "FAIL" }')
  printf '%-22s %-14s %-14s %s\n' "$name" "$((rustc_median / 1000000))" "$((llvm_median / 1000000))" "${verdict/ /        }"
  [[ "$verdict" == *pass ]] || failures=$((failures + 1))
done
echo "$failures failures"
[ "$failures" -eq 0 ]
