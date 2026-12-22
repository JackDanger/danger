#!/bin/bash
set -uo pipefail

usage="usage: rcpc.sh --rattle COMPILER --sources RATTLE_DIR --work DIR

Builds tests/programs/store_buffering.rs, whose atomics include acquire loads, for AArch64 by
default and with --target-feature +rcpc and --target-cpu neoverse-n1, and checks that only the
RCpc builds contain ldapr, since it faults on a core without RCpc such as Cortex-A72. The RCpc build
must also print what the default build prints, under qemu when the host is not AArch64."
rattle= sources= work=
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")/..
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
library=$work/library/$(sha256sum < "$rattle" | cut -c1-16)
"$here/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode release \
  --output "$library" || { echo "no library"; exit 1; }
interfaces=() library_mir=()
for crate in "${crates[@]}"; do
  interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  library_mir+=("$library/$crate/$crate.rtm")
done
program=$here/tests/programs/store_buffering.rs
"$rattle" mir --crate-name store_buffering --output "$work/store_buffering.rtm" --library-crates "$crate_list" \
  --no-debug-assertions store_buffering "${interfaces[@]}" "$program" || { echo "no MIR"; exit 1; }

failures=0
emulator=()
[ "$(uname -m)" != aarch64 ] && emulator=(qemu-aarch64)
for build in default rcpc neoverse; do
  options=()
  case $build in
    rcpc) options=(--target-feature +rcpc) ;;
    neoverse) options=(--target-cpu neoverse-n1) ;;
  esac
  output=$work/store_buffering.$build
  "$here/compile.sh" --crate store_buffering --target aarch64 "${options[@]}" --output "$output" \
    "${library_mir[@]}" "$work/store_buffering.rtm" > "$output.build" 2>&1 || { echo "$build: no build"; failures=$((failures + 1)); continue; }
  count=$(llvm-objdump-19 -d "$output" | grep -c -w ldapr)
  expected=present
  [ $build = default ] && expected=absent
  found=present
  [ "$count" -eq 0 ] && found=absent
  [ $found = $expected ] || failures=$((failures + 1))
  timeout 120 "${emulator[@]}" "$output" > "$output.out" 2> "$output.err"
  echo "$build: ldapr $found ($count), exit $?"
done
cmp -s "$work/store_buffering.default.out" "$work/store_buffering.rcpc.out" || { echo "the RCpc build prints otherwise"; failures=$((failures + 1)); }
echo "$failures failures"
[ "$failures" -eq 0 ]
