#!/bin/bash
set -uo pipefail

usage="usage: ops_test.sh --rattle COMPILER --library-mir DIR --template PROGRAM.rtm --work DIR"
rattle= library_mir= template= work=
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --library-mir) library_mir=$2; shift 2 ;;
    --template) template=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$rattle" ] && [ -n "$library_mir" ] && [ -n "$template" ] && [ -n "$work" ] || { echo "$usage" >&2; exit 2; }

here=$(dirname "$(realpath "$0")")
mkdir -p "$work"
mir=()
for crate in core os access heap global alloc std; do mir+=("$library_mir/$crate.rtm"); done
"$here/target/release/mir-llvm" ops-test --crate ops --template "$template" --output "$work/ops.rtm" || exit 1
mir+=("$work/ops.rtm")

timeout 120 "$rattle" interpret --crate-name ops --output "$work/interpreter.end" "${mir[@]}" > "$work/interpreter.out"
expected="$(cat "$work/interpreter.end")"
failures=0
for target in x86_64 aarch64; do
  "$here/compile.sh" --crate ops --target $target --output "$work/llvm.$target" "${mir[@]}" > "$work/llvm.$target.build" 2>&1 \
    || { echo "$target: no build"; failures=$((failures + 1)); continue; }
  runner=()
  [ $target = aarch64 ] && [ "$(uname -m)" != aarch64 ] && runner=(qemu-aarch64)
  timeout 120 "${runner[@]}" "$work/llvm.$target" > "$work/llvm.$target.out"
  status=$?
  if [ "returned $status" = "$expected" ] && cmp -s "$work/interpreter.out" "$work/llvm.$target.out"; then
    echo "$target: agrees with the interpreter ($expected, $(wc -c < "$work/interpreter.out") bytes)"
  else
    echo "$target: DISAGREES (interpreter: $expected; llvm: status $status)"
    cmp "$work/interpreter.out" "$work/llvm.$target.out"
    failures=$((failures + 1))
  fi
done
[ $failures -eq 0 ]
