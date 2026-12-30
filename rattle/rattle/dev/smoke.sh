#!/bin/bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
shopt -s inherit_errexit

usage() {
  cat << 'EOF'
usage: dev/smoke.sh COMPILER [PROGRAM]

Checks that COMPILER does what agents use a dev compiler for, in build/smoke, with no Bazel:
the library's interfaces and MIR, then `rattle mir` of PROGRAM, `rattle interpret` of it, which has to
print its expected.txt, `rattle interpret --explore`, which has to pass, and `rattle build --unproved`,
whose executable has to print expected.txt too. Then it builds tests/unproved/wraps at both levels.
PROGRAM is a folder like tests/first_programs/grades, the default, with src/main.rt and expected.txt.
EOF
}

case ${1:-} in -h | --help) usage; exit 0 ;; esac
[ $# -ge 1 ] && [ $# -le 2 ] || { usage >&2; exit 2; }
given=$(realpath "$1")
cd "$(dirname "$0")/.."
program=${2:-tests/first_programs/grades}
source bootstrap/steps.sh

out=build/smoke
library=core,os,access,heap,global,alloc,std
crate_name=$(basename "$program")
mkdir -p "$out"

library_options=()
mirs=()
build_inputs=()
start=$SECONDS
for crate in $(crates library/std); do
  dependency_options=()
  names=$(name "$crate")
  for dependency in $(dependencies "$crate"); do
    dependency_options+=(--interface "$out/$(name "$dependency").interface" --codegen-interface "$out/$(name "$dependency").codegen-interface")
    names+=,$(name "$dependency")
  done
  for kind in interface codegen-interface mir; do
    "$given" "$kind" --library-crates $library --crate-name "$(name "$crate")" "${dependency_options[@]}" \
      --output "$out/$(name "$crate").$kind" "$(root "$crate")" &
  done
  wait $! && wait
  library_options+=(--interface "$out/$(name "$crate").interface" --codegen-interface "$out/$(name "$crate").codegen-interface")
  mirs+=("$out/$(name "$crate").mir")
  build_inputs+=("$(name "$crate")=$(root "$crate")${names#"$(name "$crate")"}")
done
echo "library: $((SECONDS - start)) seconds"

start=$SECONDS
"$given" mir --library-crates $library --crate-name "$crate_name" "${library_options[@]}" \
  --output "$out/$crate_name.mir" "$program/src/main.rt"
"$given" interpret --crate-name "$crate_name" --output "$out/$crate_name.end" \
  "${mirs[@]}" "$out/$crate_name.mir" < /dev/null > "$out/$crate_name.interpreted"
diff "$program/expected.txt" "$out/$crate_name.interpreted"
"$given" interpret --crate-name "$crate_name" --output "$out/$crate_name.explored.end" --explore \
  "${mirs[@]}" "$out/$crate_name.mir" < /dev/null > "$out/$crate_name.explored" 2>&1
grep '^RESULT: PASS' "$out/$crate_name.explored" ||
  { echo "error: interpret --explore didn't pass; see $out/$crate_name.explored" >&2; exit 1; }
echo "mir, interpret and interpret --explore: $((SECONDS - start)) seconds"

start=$SECONDS
"$given" build --unproved --library-crates $library --crate-name "$crate_name" --output "$out/$crate_name" \
  "${build_inputs[@]}" "$crate_name=$program/src/main.rt,core,std"
"$out/$crate_name" < /dev/null > "$out/$crate_name.out"
echo "build and run: $((SECONDS - start)) seconds"
diff "$program/expected.txt" "$out/$crate_name.out"

# A program that breaks what its arithmetic promises gives the same at every level.
for level in "" -O3; do
  "$given" build --unproved $level --library-crates $library --crate-name wraps --output "$out/wraps" \
    "${build_inputs[@]}" "wraps=tests/unproved/wraps/src/main.rt,core,std"
  "$out/wraps" < /dev/null | diff tests/unproved/wraps/expected.txt -
done
echo "$given passes the smoke test."
