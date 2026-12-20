#!/bin/bash
set -uo pipefail

usage="usage: conservative.sh --upstream COMPILER --fork COMPILER --sources RATTLE_DIR --work DIR"
upstream= fork= sources= work=
while [ $# -gt 0 ]; do
  case $1 in
    --upstream) upstream=$2; shift 2 ;;
    --fork) fork=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$upstream" ] && [ -n "$fork" ] && [ -n "$sources" ] && [ -n "$work" ] || { echo "$usage" >&2; exit 2; }

crates=(core os access heap global alloc std)
declare -A below=([core]="" [os]="core" [access]="core os" [heap]="core access os" [global]="core"
  [alloc]="core global" [std]="core access alloc global heap os")
mkdir -p "$work/upstream" "$work/fork"

interfaces() {
  local side=$1
  shift
  for crate in "$@"; do
    echo --interface "$work/$side/$crate.rti" --codegen-interface "$work/$side/$crate.rtc"
  done
}

step() {
  local compiler=$1 side=$2 name=$3 what=$4 extension=$5
  timeout 1200 "$compiler" "$what" --crate-name "$name" --output "$work/$side/$name.$extension" \
    --library-crates "$(IFS=,; echo "${crates[*]}")" $(interfaces "$side" ${below[$name]}) \
    "$sources/library/$name/src/lib.rt"
}

write_mir() {
  local compiler=$1 side=$2 name=$3
  step "$compiler" "$side" "$name" interface rti &&
    step "$compiler" "$side" "$name" codegen-interface rtc &&
    step "$compiler" "$side" "$name" mir rtm
}

without_version_line() {
  tail -n +2 "$1"
}

differ=0
for crate in "${crates[@]}"; do
  write_mir "$upstream" upstream "$crate" || { echo "$crate: upstream failed"; differ=1; continue; }
  write_mir "$fork" fork "$crate" || { echo "$crate: fork failed"; differ=1; continue; }
  if cmp -s <(without_version_line "$work/upstream/$crate.rtm") <(without_version_line "$work/fork/$crate.rtm"); then
    echo "$crate: identical MIR ($(stat -c %s "$work/fork/$crate.rtm") bytes)"
  else
    echo "$crate: MIR DIFFERS"
    differ=1
  fi
done
exit $differ
