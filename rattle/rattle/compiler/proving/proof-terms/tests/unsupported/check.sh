#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# check.sh README SCRIPT...: each limit that the README lists has a case, and that still fails.
#
# A case starts with two comments. "Limit:" has the first sentence of its line in the README, and
# "Error:" has words from its error. Any other error fails the test. A third, "Wrong:", says why a
# program must never prove.
set -eu
readme=$1
shift

for script in "$@"; do
  state=$TEST_TMPDIR/$(basename "$script")
  RATTLE_DEV_STATE=$state "./$script" > "$state.log" 2>&1 &
done
wait

here=$(dirname "$readme")/tests/unsupported
awk -f "$here/compare.awk" "$readme" "$here"/*/src/*.rt "$TEST_TMPDIR"/*.log
