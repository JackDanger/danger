#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that a static links if it copies a pointer to a dependency's private function. It runs those
# programs, so it needs a sandbox.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

# exits STATUS LIBRARY STATIC: `STATIC` is the program's pointer, which takes 1.
exits() {
    echo "$2" > lib.rt
    echo "static IT: [fn(u8) -> u8; 1] = [$3]; fn main() -> u8 { IT[0](1) }" > app.rt
    echo | "$rattle" build --unproved --baseline --incremental --crate-name app --output app \
        "core=$core.rti" lib=lib.rt,core app=app.rt,core,lib > /dev/null
    ./app && status=0 || status=$?
    [[ $status == "$1" ]] || { echo "expected $1, and found $status, for: $2"; exit 1; }
}

exits 4 'const fn add(x: u8) -> u8 { x + 3 } pub const fn pointer() -> fn(u8) -> u8 { add }' 'lib::pointer()'
exits 6 'trait T { fn m(x: u8) -> u8 { x + 5 } } struct P; impl T for P {} pub const G: fn(u8) -> u8 = P::m;' lib::G
exits 8 'trait T { fn m(x: u8) -> u8; } struct P; impl T for P { fn m(x: u8) -> u8 { x + 7 } }
    pub const G: fn(u8) -> u8 = <P as T>::m;' lib::G
