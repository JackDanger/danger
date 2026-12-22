#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes a program and a file, and checks that the program succeeds and prints exactly that.
# The third argument is "here" or "in-source", and the rest are the program's. With "in-source", the program
# runs in that file's source folder, and is first given a folder to write to. Each NAME.stdout in runs/ is
# then what the executable NAME that it wrote has to print. NAME.stdin is its input, and NAME.status its exit
# status, or minus the signal that ends it.
set -eo pipefail
shopt -s nullglob

program=$(realpath "$1") expected=$(realpath "$2") place=$3
shift 3
runs=()
if [ "$place" = in-source ]; then
  cd "$(dirname "$expected")"
  set -- "$TEST_TMPDIR" "$@"
  runs=(runs/*.stdout)
fi

# Writing over a copy keeps it executable, even where chmod does nothing.
for printed in "${runs[@]}"; do
  cp /usr/bin/true "$TEST_TMPDIR/$(basename "$printed" .stdout)"
done
"$program" "$@" | diff -u "$expected" -

for printed in "${runs[@]}"; do
  run=${printed%.stdout} input=/dev/null wanted=0 status=0
  written=$TEST_TMPDIR/${run#runs/}
  [ ! -f "$run.stdin" ] || input=$run.stdin
  [ ! -f "$run.status" ] || wanted=$(< "$run.status")
  ((wanted >= 0)) || wanted=$((128 - wanted))

  ! cmp -s /usr/bin/true "$written" || { echo "nothing wrote $run"; exit 1; }
  timeout 120 "$written" < <(cat "$input") > "$written.printed" || status=$?
  diff -u "$printed" "$written.printed"
  [ "$status" = "$wanted" ] || { echo "$run ended with status $status"; exit 1; }
done
