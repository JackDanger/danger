#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh PROGRAM: it works in its working directory.
set -uo pipefail

program=$(realpath "$1")
cd "$TEST_TMPDIR"
echo kept > in

echo lost > out
"$program"
[[ $? == 0 && ! -s out ]] || exit 1

ln -f in out || exit 1
"$program"
[[ $? == 2 && $(< in) == kept ]]
