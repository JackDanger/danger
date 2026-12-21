#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Compiles the README's expression with the program that it is given, and runs the result.
set -euo pipefail

# Writing over a copy keeps it executable.
cp /usr/bin/true "$TEST_TMPDIR/program"
echo '1 2 add 7 mul neg' | "$1" > "$TEST_TMPDIR/program"
[ "$("$TEST_TMPDIR/program")" = -21 ]
