#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh FIELDS IN_DIALECT NO_CLAUSES SIGNATURES: they write to their working directory.
set -euo pipefail

programs=($(realpath "$@"))
cd "$TEST_TMPDIR"

"${programs[0]}"
[ "$(cat first second)" = $'one\nhi' ]

for program in "${programs[@]:1:2}"; do
  [ "$("$program" | paste -sd ' ')" = "a b 4 0 1 2 1" ]
  [ "$(< lines)" = a ]
  rm lines
done

"${programs[3]}"
[[ -f journal && ! -s journal && $(< other) == line && -f third ]]
