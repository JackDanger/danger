#!/bin/bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

# Checks the options that a Cargo build passes for each crate: `--cfg`, as a build script's
# `cargo:rustc-cfg` asks, and `--extern`, for a dependency that `package =` renames.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

echo 'pub fn get() -> u8 { 3 }' > low.rt
echo 'mod top; fn main() -> u8 { top::get() }' > app.rt
cat > top.rs <<'RUST'
#[cfg(all(fast, level = "3", not(slow)))]
pub fn get() -> u8 { short::get() + 1 }
#[cfg(not(all(fast, level = "3", not(slow))))]
pub fn get() -> u8 { 0 }
RUST

# build OPTION...
build() {
    rm -f app
    "$rattle" build --unproved --crate-name app --output app "$@" \
        "core=$core.rti" low=low.rt,core app=app.rt,core,low 2> errors > /dev/null < /dev/null
}

# runs STATUS OPTION...
runs() {
    build "${@:2}" || { echo "the build with ${*:2} failed"; cat errors; exit 1; }
    found=0
    ./app || found=$?
    [[ $found == "$1" ]] || { echo "with ${*:2}, expected $1, and found $found"; exit 1; }
}

# refuses MESSAGE OPTION...
refuses() {
    ! build "${@:2}" && grep -qF "$1" errors || { echo "${*:2} should say: $1"; cat errors; exit 1; }
}

runs 0 --extern app/short=low
runs 4 --cfg app/fast --cfg 'app/level="3"' --extern app/short=low
runs 0 --cfg app/fast --cfg 'app/level="2"' --extern app/short=low
runs 0 --cfg app/fast --cfg 'app/level="3"' --cfg app/slow --extern app/short=low
runs 0 --cfg low/fast --cfg 'low/level="3"' --extern app/short=low

# The source can't call a dependency by a name that the build doesn't give.
refuses 'error' --cfg app/fast --cfg 'app/level="3"'

# The target and the other options fix these.
refuses "can't set \`target_os\`" --cfg 'app/target_os="windows"'
refuses "can't set \`feature\`" --cfg 'app/feature="fast"'
refuses "can't set \`debug_assertions\`" --cfg app/debug_assertions
refuses 'expected CRATE/NAME' --cfg 'app/level=3'
refuses 'expected CRATE/ALIAS=NAME' --extern app/short
refuses "isn't a crate of this build" --cfg other/fast
