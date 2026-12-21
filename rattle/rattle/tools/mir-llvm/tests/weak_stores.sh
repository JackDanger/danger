#!/bin/bash
set -uo pipefail

usage="usage: weak_stores.sh --rattle COMPILER --sources RATTLE_DIR --work DIR

Builds tests/litmus/mp2w_outcomes.rs, Danger's MP2W+po+ldaprs litmus test with Relaxed atomics:
one thread stores x = 1, x = 2, y = 1, and the other reads y then x. It builds the test for AArch64
under each machine and runs it under qemu.
  acquire-release  every atomic store is release or seq_cst, none is monotonic, the flag is an
                   stlr, and no run sees y = 1 with x = 1, which Rattle's machine forbids
  weak             (--machine weak) the store in core's relaxed_store is monotonic, so the flag
                   is a plain str, and every outcome is one that Weak allows: y is 0 or 1 and x is 0, 1
                   or 2, y = 1 with x = 1 included, since a relaxed store publishes no view
qemu runs threads with the host's stronger order, so a run alone can't show y = 1 with x = 1 under
str; the module checks show which instruction each store became. The weak check fails until core
sends a Relaxed store to its relaxed_store, which the wip/weak branch does."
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
name=mp2w_outcomes
"$rattle" mir --crate-name $name --output "$work/$name.rtm" --library-crates "$crate_list" \
  --no-debug-assertions $name "${interfaces[@]}" "$here/tests/litmus/$name.rs" || { echo "no MIR"; exit 1; }

failures=0
fail() { echo "$1"; failures=$((failures + 1)); }
emulator=()
[ "$(uname -m)" != aarch64 ] && emulator=(qemu-aarch64)
for machine in acquire-release weak; do
  output=$work/$name.$machine
  "$here/compile.sh" --crate $name --target aarch64 --machine $machine --output "$output" "${library_mir[@]}" \
    "$work/$name.rtm" > "$output.build" 2>&1 || { fail "$machine: no build"; continue; }
  monotonic=$(grep -E 'store atomic' "$output.ll" | grep -c ' monotonic,')
  weak=$(grep -E 'store atomic' "$output.ll" | grep -c -v -E ' (release|seq_cst|monotonic),')
  [ "$weak" -eq 0 ] || fail "$machine: $weak atomic stores weaker than monotonic"
  timeout 300 "${emulator[@]}" "$output" > "$output.out" 2>&1
  grep -q '^rounds 200, ' "$output.out" || fail "$machine: printed $(head -c 200 "$output.out")"
  grep -q '^impossible outcome' "$output.out" && fail "$machine: $(grep -m1 '^impossible outcome' "$output.out")"
  case $machine in
    acquire-release)
      [ "$monotonic" -eq 0 ] || fail "$machine: $monotonic monotonic stores"
      llvm-objdump-19 -d "$output" | grep -q -w stlr || fail "$machine: no stlr"
      grep -q 'stale data after the flag 0$' "$output.out" || fail "$machine: y = 1 with x = 1, which the machine forbids"
      ;;
    weak)
      [ "$monotonic" -gt 0 ] || fail "$machine: no monotonic store, so core does not send Relaxed to relaxed_store"
      ;;
  esac
  echo "$machine: monotonic stores $monotonic, $(grep -c '^outcome' "$output.out") outcomes, $(tail -1 "$output.out")"
done
echo "$failures failures"
[ "$failures" -eq 0 ]
