#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that builds which race for one output all succeed, and leave a whole file.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

build() {
    "$rattle" build --unproved --crate-name app --output app "core=$core.rti" app=app.rt,core 2> >(grep -v '^note' >&2)
}

echo 'fn main() -> u8 { 0 }' > app.rt
build
cp app whole

for round in {1..100}; do
    jobs=()
    for job in {1..4}; do build & jobs+=($!); done
    for job in "${jobs[@]}"; do wait "$job"; done
    cmp app whole
done
