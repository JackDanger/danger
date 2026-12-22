#!/bin/bash
set -uo pipefail

usage="usage: release_stores.sh --rattle COMPILER --sources RATTLE_DIR --work DIR

Builds tests/programs/message_passing_two_writes.rs, the MP2W litmus test with Relaxed atomics,
for AArch64, and checks that every atomic store in the module is release or seq_cst and none is
monotonic, that the executable has stlr, and that no run sees y = 1 with x = 1, which Rattle's
machine forbids and AArch64 allows when the flag store is a plain str (Danger's
proofs/litmus/MP2W+po+ldaprs.litmus). qemu runs threads with the host's ordering, so the run alone
can't catch a weak store; the module check does."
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
name=message_passing_two_writes
"$rattle" mir --crate-name $name --output "$work/$name.rtm" --library-crates "$crate_list" \
  --no-debug-assertions $name "${interfaces[@]}" "$here/tests/programs/$name.rs" || { echo "no MIR"; exit 1; }

failures=0
fail() { echo "$1"; failures=$((failures + 1)); }
output=$work/$name.aarch64
"$here/compile.sh" --crate $name --target aarch64 --output "$output" "${library_mir[@]}" "$work/$name.rtm" \
  > "$output.build" 2>&1 || { echo "no build"; exit 1; }
weak=$(grep -E 'store atomic' "$output.ll" | grep -c -v -E ' (release|seq_cst),')
[ "$weak" -eq 0 ] || fail "$weak atomic stores weaker than release"
grep -q -w monotonic "$output.ll" && fail "a monotonic atomic"
stlr=$(llvm-objdump-19 -d "$output" | grep -c -w stlr)
[ "$stlr" -gt 0 ] || fail "no stlr"
emulator=()
[ "$(uname -m)" != aarch64 ] && emulator=(qemu-aarch64)
timeout 300 "${emulator[@]}" "$output" > "$output.out" 2>&1
grep -q 'stale data after the flag 0$' "$output.out" || fail "printed $(head -c 200 "$output.out")"
echo "stores weaker than release $weak, stlr $stlr, $(cat "$output.out")"
echo "$failures failures"
[ "$failures" -eq 0 ]
