#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the order in which a crate names its dependencies changes no byte, in a session too.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

echo 'pub fn get() -> u8 { 3 }' > low.rt
echo 'fn main() -> u8 { low::get() }' > app.rt

# build OUTPUT NAMES OPTION..
build() {
    "$rattle" build --unproved --crate-name app --output "$1" "${@:3}" \
        "core=$core.rti" low=low.rt,core "app=app.rt,$2" 2> errors > /dev/null < /dev/null
}

build first core,low
build last low,core
cmp first last

build first_session core,low --incremental
build last_session low,core --incremental
cmp first_session last_session
