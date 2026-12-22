#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# check.sh SCRIPT SOURCE: the cache that a crate's .dev target keeps must not hide an edit.
set -eu
script=$1 source=$2
export RATTLE_DEV_STATE=$TEST_TMPDIR/state

# The script reads its source from the runfiles, so edit a copy of those.
cp -r "$TEST_SRCDIR" "$TEST_TMPDIR/runfiles"
cd "$TEST_TMPDIR/runfiles/$TEST_WORKSPACE"
original=$(cat "$source")

run_with() {
  rm -f "$source"
  sed "$1" <<< "$original" > "$source"
  "./$script" > "$TEST_TMPDIR/log" 2>&1
}

passes() {
  run_with "$2" || { cat "$TEST_TMPDIR/log"; echo "refused: $1"; exit 1; }
}

fails() {
  if run_with "$2" || ! grep -q "$3" "$TEST_TMPDIR/log"; then
    cat "$TEST_TMPDIR/log"
    echo "not refused for $3: $1"
    exit 1
  fi
}

mkdir -p "$RATTLE_DEV_STATE"
echo 'an earlier theorem' > "$RATTLE_DEV_STATE/theorem"
passes 'the source as it is' ''
grep -q 'passes its trial' "$TEST_TMPDIR/log"
test -n "$(ls "$RATTLE_DEV_STATE/theorem.cache")"
fails 'a body that breaks its contract' 's/^    1$/    2/' '`one` has goals'
passes 'that edit undone' ''
fails "a contract that breaks its caller's proof" '5s/≡ 1/≡ 2/; s/^    1$/    2/' '`same` has goals'
passes 'a new function' '$a pub fn added() {}'
