#!/bin/bash
set -uo pipefail

usage="usage: erase.sh --rattle COMPILER --sources RATTLE_DIR --work DIR

Writes the standard library twice, with --panic abort and with --panic unwind, and checks with
\`mir-llvm erase\` that erasing the checks from each function of each crate's unwind MIR gives
the function of its abort MIR. This ties the proofs, which are checked on the abort elaboration, to
the MIR that runs (Danger's docs/unwinding.md, \"A test, not a proof\")."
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

here=$(dirname "$(realpath "$0")")/../..
tool=${MIR_LLVM:-$here/target/release/mir-llvm}
crates=(core os access heap global alloc std)
toolchain=$(sha256sum < "$rattle" | cut -c1-16)
abort=$work/library/$toolchain/abort-mir
unwind=$work/library/$toolchain/unwind
"$here/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode debug \
  --output "$abort" || { echo "no abort library"; exit 1; }
"$here/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode debug --panic unwind \
  --output "$unwind" || { echo "no unwind library"; exit 1; }
failures=0
for crate in "${crates[@]}"; do
  printf '%-8s ' "$crate"
  "$tool" erase "$unwind/$crate/$crate.rtm" "$abort/$crate/$crate.rtm" || failures=$((failures + 1))
done
echo "$failures crates differ"
[ "$failures" -eq 0 ]
