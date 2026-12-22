#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the shims step replaces its own output, and that no step overwrites a module.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
mkdir -p "$1"
cd "$1"

echo 'mod inner;' > lib.rt
echo 'pub fn kept() {}' > inner.rs

"$rattle" shims --crate-name lib --output shims.rs lib.rt
"$rattle" shims --crate-name lib --output shims.rs lib.rt

"$rattle" shims --crate-name lib --output inner.rs lib.rt 2> errors && exit 1
grep -q 'would overwrite' errors
grep -q kept inner.rs

echo 'fn main() -> u8 { 0 }' >> lib.rt
ln -s inner.rs lib.rtc
ln -s inner.rs app.0.partial

"$rattle" interface --crate-name lib --output lib.rti --codegen-output lib.rtc lib.rt
"$rattle" build --unproved --crate-name lib --output app lib=lib.rt
grep -qx 'pub fn kept() {}' inner.rs
