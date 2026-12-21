#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh EXAMPLE: runs the program that the example links.
set -euo pipefail

program=$TEST_TMPDIR/program
"$1" "$program"

status=0
output=$("$program") || status=$?
[[ $status == 42 && $output == ok ]] || { echo "it printed '$output', and exited with $status"; exit 1; }
