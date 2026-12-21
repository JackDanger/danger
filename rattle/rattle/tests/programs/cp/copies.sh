#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# copies.sh CP NAMED: each copies a file that takes several reads, over a longer one.
set -euo pipefail

cp=$(realpath "$1") named=$(realpath "$2")
cd "$TEST_TMPDIR"
seq 3000 > in

seq 4000 > out
"$cp"
cmp in out

seq 4000 > other
"$named" in other
cmp in other
