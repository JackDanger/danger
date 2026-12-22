#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that an incremental build sees an edit to a module that a macro declares. It runs the programs,
# so it needs a sandbox.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

echo '#[macro_export] macro_rules! first { ({ $($kept:item)* } $($rest:tt)*) => { $($kept)* }; }' > low.rt
echo 'mod top; fn main() -> u8 { top::get() }' > app.rt
echo 'low::first!({ mod a; } mod b;); pub fn get() -> u8 { a::get() }' > top.rs
mkdir top

coproc "$rattle" build --unproved --incremental --crate-name app --output app \
    "core=$core.rti" low=low.rt,core app=app.rt,core,low 2> errors

# Takes the program's status, or `none` if the build should fail.
expect() {
    read -r answer <&"${COPROC[0]}"
    found=none
    [[ $answer != ok ]] || { ./app && found=0 || found=$?; }
    [[ $found == "$1" ]] || { echo "expected $1, and found $found"; cat errors; exit 1; }
}

# save FILE TEXT STATUS
save() {
    echo "$2" > "$1"
    echo >&"${COPROC[1]}"
    expect "$3"
}

# In one step, so that no look finds the file empty.
replace() {
    echo "$2" > new
    mv new "$1"
}

expect none
save top/a.rs 'pub fn get() -> u8 { 1 }' 1
save top/a.rs 'pub fn get() -> u8 { 2 }' 2
save top/b.rs 'fn (' 2
save low.rt '#[macro_export] macro_rules! first { ({ $($kept:item)* } $($rest:tt)*) => { $($kept)* $($rest)* }; }' none
save top/b.rs 'pub fn get() -> u8 { 3 }' 2
save top.rs 'low::first!({ mod a; } mod b;); pub fn get() -> u8 { b::get() }' 3
save top/b.rs 'pub fn get() -> u8 { 4 }' 4
rm top/b.rs
save top/a.rs 'pub fn get() -> u8 { 5 }' none

# The call names the file by an argument, or by a `#[path]`.
save low.rt '#[macro_export] macro_rules! first { ($name:ident) => { mod $name; }; ({ $($kept:item)* }) => { $($kept)* }; }' none
save top.rs 'low::first!(c); pub fn get() -> u8 { c::get() }' none
save top/c.rs 'pub fn get() -> u8 { 7 }' 7
save top/c.rs 'pub fn get() -> u8 { 8 }' 8
save top.rs 'low::first!({ #[path = "top/a.rs"] mod c; }); pub fn get() -> u8 { c::get() }' 5
save top/a.rs 'pub fn get() -> u8 { 9 }' 9
save top.rs 'low::first!({ #[path = concat!("top/", "a.rs")] mod c; }); pub fn get() -> u8 { c::get() }' none
echo 'pub fn get() -> u8 { 5 }' > top/a.rs

# With --watch, a file that a macro's text names and that isn't there causes no build until it comes.
input=${COPROC[1]} builder=$COPROC_PID
exec {input}>&-
wait "$builder" || true
echo 'low::first!({ mod a; }); macro_rules! unused { () => { mod b; }; } pub fn get() -> u8 { a::get() }' > top.rs
coproc "$rattle" build --unproved --watch --crate-name app --output app \
    "core=$core.rti" low=low.rt,core app=app.rt,core,low 2> errors
trap "kill $COPROC_PID" EXIT
expect 5
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
replace top/a.rs 'pub fn get() -> u8 { 6 }'
expect 6
rm top/a.rs
expect none
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
replace top/a.rs 'pub fn get() -> u8 { 7 }'
expect 7
replace top.rs 'low::first!(d); pub fn get() -> u8 { d::get() }'
expect none
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
replace top/d.rs 'pub fn get() -> u8 { 8 }'
expect 8
! read -r -t 2 answer <&"${COPROC[0]}" || { echo "it built again with no edit"; exit 1; }
