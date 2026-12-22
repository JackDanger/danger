#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the searches through types go as deep as `--max-type-depth` allows.
# It runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
mkdir -p "$1"
cd "$1"

# repeated TEXT
repeated() { printf "%0.s$1" $(seq 200); }

deep="$(repeated 'Wrap<')u8$(repeated '>')"
made="$(repeated 'Wrap(')0u8$(repeated ')')"
cat > app.rt << END
#[derive(Clone, Copy)]
struct Wrap<T>(T);
impl<T> core::ops::Deref for Wrap<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}
struct Bounded<T: Clone>(T);
fn in_a_header(bounded: Bounded<$deep>) -> Bounded<$deep> { bounded }
fn in_a_body(value: $deep) -> $deep { value.clone() }
fn through_deref(value: &$deep) -> u32 { value.count_ones() }
fn main() -> u8 {
    let Bounded(value) = in_a_header(Bounded(in_a_body($made)));
    through_deref(&value) as u8
}
END

# build DEPTH
build() {
    "$rattle" build --unproved --max-type-depth "$1" --library-crates core \
        --crate-name app --output app "core=$core" app=app.rt,core
}

build 5000
build 128 2> errors && exit 1
grep -q '^error' errors
