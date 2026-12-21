#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes a program of tests, and runs each in a process of its own, since a panic aborts.
set -uo pipefail

aborted=132 failed=0
tests=$("$1" | grep .) || exit

while read -r name panic; do
  output=$("$1" "$name" 2>&1 < /dev/null)
  status=$?

  if [[ -z $panic && $status = 0 && $output = *returned ]] ||
    [[ -n $panic && $status = "$aborted" && $output = *"$panic"* ]]; then
    echo "passed: $name"
  else
    printf 'failed: %s, with status %s\n%s\n' "$name" "$status" "$output"
    failed=1
  fi
done <<< "$tests"
exit $failed
