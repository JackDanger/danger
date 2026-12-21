#!/bin/bash
set -uo pipefail

usage="usage: ll_identity.sh --rattle COMPILER --sources RATTLE_DIR --work DIR --before MIR_LLVM [--after MIR_LLVM] [PROGRAM...]

Checks that a program with no unwind crate gets byte-identical LLVM IR from two builds of mir-llvm:
each program, tests/programs/*.rs and *.rt by default, leaving out the #![panic(unwind)] ones, is
written to MIR once, with --panic abort, and both tools' \`emit\` output, for x86-64 and AArch64, must
be equal. --before is the tool from the commit before the change; --after defaults to this tree's
release build. This is Danger's docs/unwinding.md section 7: an abort program is not changed at all."
rattle= sources= work= before= after= programs=()
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    --before) before=$2; shift 2 ;;
    --after) after=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) programs+=("$1"); shift ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] && [ -n "$before" ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")/..
after=${after:-$here/target/release/mir-llvm}
[ ${#programs[@]} -gt 0 ] || programs=("$here"/tests/programs/*.rs "$here"/tests/programs/*.rt)
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
library=$work/library/$(sha256sum < "$rattle" | cut -c1-16)/abort-mir
"$here/library.sh" --rattle "$rattle" --sources "$sources" --library /nonexistent --mode debug \
  --output "$library" || { echo "no library"; exit 1; }
interfaces=() library_mir=()
for crate in "${crates[@]}"; do
  interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  library_mir+=("$library/$crate/$crate.rtm")
done

failures=0 checked=0
for program in "${programs[@]}"; do
  grep -qx '#!\[panic(unwind)\]' "$program" && continue
  name=$(basename "${program%.*}")
  dir=$work/$name
  mkdir -p "$dir"
  if ! "$rattle" mir --crate-name "$name" --output "$dir/$name.rtm" --library-crates "$crate_list" \
    "${interfaces[@]}" "$program" > "$dir/mir.build" 2>&1; then
    echo "$name: no MIR"
    failures=$((failures + 1))
    continue
  fi
  for target in x86_64 aarch64; do
    "$before" emit --crate "$name" --target "$target" --output "$dir/before.$target.ll" "${library_mir[@]}" "$dir/$name.rtm" 2> /dev/null
    "$after" emit --crate "$name" --target "$target" --output "$dir/after.$target.ll" "${library_mir[@]}" "$dir/$name.rtm" 2> /dev/null
    checked=$((checked + 1))
    if ! cmp -s "$dir/before.$target.ll" "$dir/after.$target.ll"; then
      echo "$name on $target: the IR differs"
      failures=$((failures + 1))
    fi
  done
done
echo "$checked modules, $failures differ"
[ "$failures" -eq 0 ]
