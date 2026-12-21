#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# compare.sh FUZZER FIRST LAST [STEP [GAP]]: runs each seed's executable, and compares it with the interpreter.
#
# A record of the output is two words: the number of the statement that printed it, and the value.
# Everything runs under $RUNNER, and needs to write only to the current directory.

: "${RUNNER:?must be a command that runs its arguments in a sandbox}"

fuzzer=$1
failures=0

for seed in $(seq "$2" "${4:-1}" "$3"); do
  program=$PWD/$seed

  if $RUNNER "$fuzzer" "$seed" "$program" "$program.expected" "${5:-0}"; then
    chmod +x "$program"
    { timeout 10 $RUNNER "$program"; echo $?; } > "$program.actual"

    if cmp "$program.expected" "$program.actual"; then
      rm "$program" "$program.expected" "$program.actual"
      continue
    fi
  fi

  echo "seed $seed failed"
  failures=$((failures + 1))
done

[ "$failures" = 0 ]
