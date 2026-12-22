#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# train.sh COMPILER SHARED EDITED LINES: has a counting compiler build the library and the tests' programs,
# and then write those lines of a profile, calls or functions, to SHARED/out.txt.
#
# Each command runs under $RUN_UNDER and writes to SHARED. The sources that are edited lie in EDITED.
# Programs that are refused train the reports of errors.
set -uo pipefail
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh
: "${RUN_UNDER:?name a sandbox for the unproved compiler}"

compiler=$1 shared=$2 edited=$3
library=(core os access global alloc heap std)

# words STEP CRATE OUTPUT ARGUMENT..
words() {
  command=("$compiler" "$1" --library-crates core,os,access,heap,global,alloc,std --crate-name "$2"
    --output "$shared/$3" "${@:4}" --counts "$shared/all")
}

run() {
  words "$@"
  $RUN_UNDER "${command[@]}" &> /dev/null < /dev/null
}

# The library's crates that a folder's build file names.
below() {
  dependencies "$1" | sed -n 's|^library/\([a-z]*\)$|\1|p' | awk '!seen[$0]++'
}

# files EXTENSION CRATE..
files() {
  local crate
  for crate in "${@:2}"; do echo "$shared/$crate.$1"; done
}

interfaces() {
  local crate
  for crate in $(below "$1"); do
    echo --interface "$shared/$crate.rti" --codegen-interface "$shared/$crate.rtc"
  done
}

listed() {
  echo "$(name "$1")=$2/src/main.rt,$(below "$1" | paste -sd ,)"
}

built=() sources=()
for ((at = 0; at < ${#library[@]}; at++)); do
  crate=${library[at]} root=$PWD/library/${library[at]}/src/lib.rt
  run interface $crate $crate.rti --codegen-output "$shared/$crate.rtc" $(interfaces library/$crate) "$root"
  run object $crate $crate.rto --baseline $(interfaces library/$crate) "$root"
  run bodies $crate $crate.rtb $(interfaces library/$crate) "$root"
  run export $crate $crate.rtg "$shared/$crate.rtb"
  run object $crate $crate.rts "$shared/$crate.rtb" $(files rtg "${library[@]:0:at}")
  built+=("$crate=$shared/$crate.rti")
  sources+=("$crate=$root$(below library/$crate | sed 's/^/,/' | paste -sd '')")
done
run object alloc alloc.o3 -O3 $(files rtb alloc core os access global)

# by_steps FOLDER
by_steps() {
  local crate=$(name "$1") root=$PWD/$1/src/main.rt
  run object $crate app.rto --baseline $(interfaces "$1") "$root"
  run link $crate app --unproved $(files rto app "${library[@]}")
  run bodies $crate app.rtb $(interfaces "$1") "$root"
  run object $crate app.rts "$shared/app.rtb" $(files rtg "${library[@]}")
  run link $crate app --unproved $(files rts app "${library[@]}")
}

# edit ROUND FILE
edit() {
  case $1 in
  1) printf '\nfn trained(n: u32) -> u32 {\n    n / 2000\n}\n' >> "$2" ;;
  2) sed -i 's|n / 2000|n / 3000|' "$2" ;;
  3) printf '\n#[derive(Clone, Copy)]\nstruct Trained {\n    n: u32,\n}\n' >> "$2" ;;
  4) sed -i 's|fn trained(n: u32) -> u32|fn trained(n: u64) -> u64|' "$2" ;;
  5) printf '\n// A comment.\n' >> "$2" ;;
  6) sed -i 's|n / 3000|not_in_scope|' "$2" ;;
  7) sed -i 's|not_in_scope|n / 4000|' "$2" ;;
  esac
}

# by_edits FOLDER OPTION.. An incremental build prints a line after each round, and starts the next on a
# line of input.
by_edits() {
  local copy round from to
  copy=$(mktemp -d -p "$edited")
  cp -rL "$1/src" "$copy"
  words build "$(name "$1")" app --unproved --incremental --threads 1 "${@:2}" "${built[@]}" "$(listed "$1" "$copy")"
  coproc $RUN_UNDER "${command[@]}" 2> /dev/null
  exec {from}<&"${COPROC[0]}" {to}>&"${COPROC[1]}"
  eval "exec ${COPROC[1]}>&-"
  read -r -u $from
  for round in {1..7}; do
    edit $round "$copy/src/main.rt"
    echo >&$to
    read -r -u $from
  done
  exec {to}>&- {from}<&-
  wait
}

trap '' PIPE
count=0
for root in $(find library/std/tests tests/{dialect,language,library,programs} -path '*/src/main.rt' | sort); do
  folder=${root%/src/main.rt}
  [ -f "$folder/BUILD.bazel" ] || continue
  whole=(build "$(name "$folder")" app --unproved --threads 1)
  case $((count % 4)) in
  0 | 2) run "${whole[@]}" --baseline "${built[@]}" "$(listed "$folder" "$PWD/$folder")" ;;
  1) run "${whole[@]}" "${built[@]}" "$(listed "$folder" "$PWD/$folder")" ;;
  3) by_steps "$folder" ;;
  esac
  ((count % 40 != 5)) || run "${whole[@]}" "${sources[@]}" "$(listed "$folder" "$PWD/$folder")"
  ((count % 20 != 12)) || { by_edits "$folder" --baseline; by_edits "$folder"; }
  count=$((count + 1))
done

$RUN_UNDER "$compiler" "$4" --output "$shared/out.txt" --counts "$shared/all"
