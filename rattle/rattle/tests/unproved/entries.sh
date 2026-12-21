#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# After each edit to a `main` or to what defines another crate's function, checks that an incremental
# build prints what a fresh one does. It runs the programs, so it needs a sandbox. Its last argument
# may be `--baseline`.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
level=
[[ ${!#} != --baseline ]] || level=--baseline
mkdir -p "$1"
cd "$1"

build() {
    "$rattle" build --unproved $level --crate-name app --library-crates core,alloc "$@" \
        "core=$core.rti" alloc=alloc.rt,core low=low.rs,core,alloc app=app.rt,core,alloc,low
}

status() {
    [[ -e $1 ]] || { echo none; return; }
    "./$1" && echo 0 || echo $?
}

# Takes the program's status, or `none` if the build should fail.
expect() {
    read -r answer <&"${COPROC[0]}"
    build --output fresh 2> fresh.errors && fresh=ok || fresh=failed
    diff fresh.errors errors
    found="$answer $(status app) $(status fresh)"
    [[ $found == "$fresh $1 $1" ]] || { echo "expected $fresh $1 $1, and found $found"; cat errors; exit 1; }
    : > errors
}

# edit FILE OLD NEW STATUS
edit() {
    text=$(< "$1")
    echo "${text/"$2"/"$3"}" > "$1"
    echo >&"${COPROC[1]}"
    expect "$4"
}

# What a `main` brings stands for the default allocator.
cat > alloc.rt <<'END'
unsafe extern "Rattle" {
    pub safe fn room() -> u8;
    pub safe fn hook() -> u8;
}
#[inline(never)]
pub fn both() -> u8 { room() + hook() }
#[macro_export]
macro_rules! default_allocator {
    () => { mod __default_allocator { #[unsafe(defines(alloc::room))] fn room() -> u8 { 1 } } };
}
END
echo 'pub fn get() -> u8 { alloc::both() } // more' > low.rs
cat > app.rt <<'END'
#[unsafe(defines(alloc::hook))]
fn first() -> u8 { 2 }
fn second() -> u8 { 4 }
fn main(it: u8) -> u8 { low::get() }
END

coproc build --incremental --output app 2>> errors
server=$COPROC_PID
expect none

# A `main` gets the form of a program's, loses it, goes and comes back.
edit app.rt 'main(it: u8)' 'main()' 3
edit app.rt 'main()' 'main(it: u8)' none
edit app.rt 'main(it: u8)' 'main()' 3
edit app.rt 'fn main' 'fn start' none
edit app.rt 'fn start' 'fn main' 3

# A second function comes to define the same, and then takes over.
edit app.rt 'fn second' '#[unsafe(defines(alloc::hook))] fn second' none
edit app.rt $'#[unsafe(defines(alloc::hook))]\nfn first' 'fn first' 5

# It comes to define what the `main` brings.
edit app.rt 'alloc::hook' 'alloc::room' none
edit app.rt 'alloc::room' 'alloc::hook' 5

# A dependency gets a `main`, and so a second allocator.
edit low.rs '// more' 'fn main() {}' none
edit low.rs 'fn main() {}' '' 5

input=${COPROC[1]}
exec {input}>&-
wait "$server"
