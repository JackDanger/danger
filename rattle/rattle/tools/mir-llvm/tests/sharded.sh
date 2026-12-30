#!/bin/bash
# Modified by Jack Danger for Danger, 2026.
set -uo pipefail

usage="usage: sharded.sh --rattle COMPILER --sources RATTLE_DIR --work DIR [--shards N] PROGRAM...

Builds each program in release mode as Cargo programs with foreign code are built, in N shards
(default 8) with copies of small functions in each, and again with ThinLTO, and compares each
run's exit status and stdout with those of the program as one module."
rattle= sources= work= shards=8 programs=()
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    --shards) shards=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) programs+=("$1"); shift ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$work" ] && [ ${#programs[@]} -gt 0 ] || { echo "$usage" >&2; exit 2; }
tool=$(dirname "$(dirname "$(realpath "$0")")")
clang=${CLANG:-clang-19}
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
library=$work/library
"$tool/library.sh" --rattle "$rattle" --sources "$sources" --mode release --output "$library" || exit 1
interfaces=() library_mir=()
for crate in "${crates[@]}"; do
  interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  library_mir+=("$library/$crate/$crate.rtm")
done
export DANGER_SHARD_CACHE=$work/cache
failures=0
for program in "${programs[@]}"; do
  name=$(basename "${program%.*}")
  dir=$work/$name
  mkdir -p "$dir"
  "$rattle" mir --crate-name "$name" --output "$dir/$name.rtm" --library-crates "$crate_list" \
    --no-debug-assertions "$name" "${interfaces[@]}" "$program" > "$dir/mir.build" 2>&1 ||
    { echo "$name: no MIR"; failures=$((failures + 1)); continue; }
  for way in one copies thin; do
    count=$shards options=()
    [ $way = one ] && count=1
    [ $way = copies ] && options=(--no-lto)
    if SHARDS=$count "$tool/compile.sh" --hosted ${options[@]+"${options[@]}"} --crate "$name" --target x86_64 \
        --response-file "$dir/$way.rsp" --output "$dir/$way.o" "${library_mir[@]}" "$dir/$name.rtm" > "$dir/$way.build" 2>&1 &&
        "$clang" -fuse-ld=lld -O3 @"$dir/$way.rsp" -lpthread -ldl -lm -o "$dir/$way" >> "$dir/$way.build" 2>&1; then
      timeout "${RUN_LIMIT:-120}" "$dir/$way" > "$dir/$way.out" 2> "$dir/$way.err" < /dev/null
      echo "$?" > "$dir/$way.status"
    else
      echo no-build > "$dir/$way.status"
    fi
  done
  for way in copies thin; do
    if [ "$(cat "$dir/one.status")" != no-build ] && cmp -s "$dir/one.status" "$dir/$way.status" && cmp -s "$dir/one.out" "$dir/$way.out"; then
      echo "$name $way: same"
    else
      echo "$name $way: DIFFERS ($(cat "$dir/one.status") as one module, $(cat "$dir/$way.status") in shards)"
      failures=$((failures + 1))
    fi
  done
done
echo "sharded failures: $failures"
[ $failures -eq 0 ]
