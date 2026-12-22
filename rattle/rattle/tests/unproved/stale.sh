#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Edits a library without rebuilding all of its files or the program, and checks that this is refused.
set -euo pipefail

work=$1
mkdir -p "$work"

# Takes the crate's name, its root, and then its dependencies.
build() {
  local options=(--crate-name "$1" --library-crates core)
  for dependency in "${@:3}"; do
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtl")
  done
  "$RATTLE" interface "${options[@]}" --output "$work/$1.rti" "$2"
  "$RATTLE" codegen-interface "${options[@]}" --output "$work/$1.rtl" "$2"
  "$RATTLE" object --baseline "${options[@]}" --output "$work/$1.rto" "$2"
}

# The program sees `a` only through `b`, which is always rebuilt.
build_libraries() {
  echo "$1" > "$work/a.rt"
  build a "$work/a.rt" core
  echo 'pub use a as it;' > "$work/b.rt"
  build b "$work/b.rt" core a
}

build_program() {
  build app "$work/app.rt" core b
}

link() {
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,a,b,app}.rto
}

# Takes the library, the body of `main`, and an edit of the library as two strings.
edit() {
  build_libraries "$1"
  echo "fn main() -> u8 { $2 }" > "$work/app.rt"
  build_program
  link
  build_libraries "${1/"$3"/"$4"}"
}

# Takes a part of the error, and then a command.
fails() {
  if "${@:2}" 2> "$work/errors" || ! grep -qF "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

refused() {
  edit "$@"
  fails '`app` was compiled against another version of `b`' link
  build_program
  link
}

unchanged() {
  edit "$@"
  link
  cp "$work/app.rto" "$work/before.rto"
  build_program
  cmp "$work/app.rto" "$work/before.rto"
}

build core "$(dirname "$0")/../../library/core/src/lib.rt"

refused '#[derive(Clone, Copy)] pub enum Side { Left, Right } pub fn left() -> Side { Side::Left }' \
  'match b::it::left() { b::it::Side::Left => 1, b::it::Side::Right => 2 }' 'Left, Right' 'Right, Left'

point='#[derive(Clone, Copy)] pub struct Point { pub x: u8, pub y: u8 }
impl Point { pub fn new() -> Point { Point { x: 1, y: 2 } } }'
refused "$point" 'b::it::Point::new().x' 'pub x: u8, pub y: u8' 'pub y: u8, pub x: u8'

refused 'pub trait Pair { fn first(&self) -> u8; fn second(&self) -> u8; }
#[derive(Clone, Copy)] struct Both;
impl Pair for Both { fn first(&self) -> u8 { 1 } fn second(&self) -> u8 { 2 } }
pub fn with(f: fn(&dyn Pair) -> u8) -> u8 { f(&Both) }' \
  'use b::it::Pair; fn first(it: &dyn Pair) -> u8 { it.first() } b::it::with(first)' \
  'fn first(&self) -> u8; fn second(&self) -> u8;' 'fn second(&self) -> u8; fn first(&self) -> u8;'

refused 'pub const LIMIT: u8 = 2;' 'b::it::LIMIT' '= 2' '= 1'
refused 'pub const fn limit() -> u8 { 2 }' 'const IT: u8 = b::it::limit(); IT' '{ 2 }' '{ 1 }'
refused '#[macro_export] macro_rules! limit { () => { 2 } }' 'b::it::limit!()' '{ 2 }' '{ 1 }'

# A computed value leaves no trace of the type in MIR.
private='pub struct Private { x: u8 }' size='core::mem::size_of::<b::it::Private>()'
refused "$private" "let it = [0u8; $size]; it.len() as u8" 'x: u8' 'x: u64'
refused "$private" "static IT: usize = $size; IT as u8" 'x: u8' 'x: u64'

source='pub trait Source { type Item; }
pub struct Bytes;
impl Source for Bytes { type Item = u8; }'
item='core::mem::size_of::<<b::it::Bytes as b::it::Source>::Item>() as u8'
refused "$source" "$item" '= u8' '= u16'

edit "$source" "$item" 'impl Source for Bytes { type Item = u8; }' ''
fails 'another version of `b`' link

# MIR has one type for all references.
refused 'pub fn is_zero(it: &u8) -> bool { *it == 0 }' 'b::it::is_zero(&0) as u8' '&u8' '&u64'
refused 'pub trait Pick { fn pick(&self) -> u8; } pub struct It; impl Pick for It { fn pick(&self) -> u8 { 1 } }' \
  'use b::it::Pick; b::it::It.pick()' 'pub struct It;' 'pub struct It; impl It { pub fn pick(&self) -> u8 { 2 } }'
refused "$point" 'b::it::Point::new().x' 'impl Point {' 'pub fn added() {} impl Point {'

unchanged "$point" 'b::it::Point::new().x' 'x: 1' 'x: 3'
unchanged "$point" 'b::it::Point::new().x' 'impl Point {' 'fn added() {} impl Point {'

fails '`b` depends on `a`, whose object is missing' \
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,b,app}.rto

fails 'two crates are named `a`' \
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,a,a,b,app}.rto

# An earlier verdict's list of axioms doesn't stay beside another executable.
touch "$work/app.axioms"
link
[[ ! -e $work/app.axioms ]]

# A specialized object has copies of its dependencies' bodies. Takes a crate's name, its root, its options, the
# kind of bodies that it reads and then its dependencies.
specialize() {
  local options=(--crate-name "$1" --library-crates core) below=()
  for dependency in "${@:5}"; do
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtl")
    below+=("$work/$dependency.$4")
  done
  build "$1" "$2" "${@:5}"
  "$RATTLE" bodies "${options[@]}" --output "$work/$1.rtb" "$2"
  "$RATTLE" export --crate-name "$1" --output "$work/$1.rtg" "$work/$1.rtb"
  "$RATTLE" object --crate-name "$1" $3 --output "$work/$1.rts" "$work/$1.rtb" "${below[@]}"
}

link_specialized() {
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,c,app}.rts
}

# Either level links over either, from all bodies or from the exported ones.
specialize core "$(dirname "$0")/../../library/core/src/lib.rt" '' rtg
echo 'fn main() -> u8 { c::pick(0u8) }' > "$work/app.rt"
for below in '' -O3; do
  for above in '' -O3; do
    for kind in rtb rtg; do
      echo 'pub fn pick<T: Copy>(_: T) -> u8 { 2 }' > "$work/c.rt"
      specialize c "$work/c.rt" "$below" $kind core
      specialize app "$work/app.rt" "$above" $kind core c
      link_specialized

      sed -i 's/2/1/' "$work/c.rt"
      specialize c "$work/c.rt" "$below" $kind core
      fails '`app` was compiled against another version of `c`' link_specialized
    done
  done
done

# A build refuses a built crate whose interfaces are newer than its code.
build_over() {
  "$RATTLE" build --unproved "$@" --crate-name app --output "$work/app" \
    core="$work/core.rti" c="$work/c.rti,core" app="$work/app.rt,core,c" < /dev/null
}

publish() {
  "$RATTLE" interface --crate-name c --interface "$work/core.rti" --codegen-interface "$work/core.rtl" \
    --output "$work/c.rti" --codegen-output "$work/c.rtc" "$work/c.rt"
}

# Takes the library and the body of `main`, and then both after the edit.
refused_by_build() {
  for level in '' --baseline -O3 --incremental '--incremental --baseline'; do
    echo "$1" > "$work/c.rt"
    echo "fn main() -> u8 { $2 }" > "$work/app.rt"
    specialize c "$work/c.rt" '' rtg core
    publish
    build_over $level

    echo "$3" > "$work/c.rt"
    echo "fn main() -> u8 { $4 }" > "$work/app.rt"
    publish
    fails 'another version of `c`' build_over $level
  done
}

cp "$work"/core.{rtl,rtc}
refused_by_build "$point" 'c::Point::new().x' \
  "${point/'pub x: u8, pub y: u8'/'pub y: u8, pub x: u8'}" 'c::Point::new().x'
refused_by_build 'pub fn get(it: &u8) -> u8 { *it }' 'c::get(&1)' 'pub fn get(it: u8) -> u8 { it }' 'c::get(1)'
refused_by_build 'pub fn get(it: &u64) -> u8 { *it as u8 }' 'c::get(&1)' \
  'pub fn get(it: &u8) -> u8 { *it }' 'c::get(&1)'
refused_by_build 'pub struct It; impl It { pub fn get(it: &u8) -> u8 { *it } }' 'c::It::get(&1)' \
  'pub struct It; impl It { pub fn get(it: u8) -> u8 { it } }' 'c::It::get(1)'
refused_by_build 'pub unsafe fn get() -> u8 { 1 }' 'unsafe { c::get() }' 'pub fn get() -> u8 { 1 }' 'c::get()'

# Or whose code is older than a signature below it.
echo 'fn main() -> u8 { d::get() }' > "$work/app.rt"
echo 'pub fn get() -> u8 { c::get(&1) }' > "$work/d.rt"
for level in '' --baseline -O3 --incremental; do
  echo 'pub fn get(it: &u8) -> u8 { *it }' > "$work/c.rt"
  specialize c "$work/c.rt" '' rtg core
  specialize d "$work/d.rt" '' rtg core c
  sed -i 's/&u8/\&u64/; s/*it/*it as u8/' "$work/c.rt"
  specialize c "$work/c.rt" '' rtg core
  cp "$work"/c.{rtl,rtc}
  cp "$work"/d.{rtl,rtc}
  fails '`d` was compiled against another version of `c`' \
    "$RATTLE" build --unproved $level --crate-name app --output "$work/app" core="$work/core.rti" \
    c="$work/c.rti,core" d="$work/d.rti,core,c" app="$work/app.rt,core,d"
done
echo 'fn main() -> u8 { b::it::Point::new().x }' > "$work/app.rt"

# Each step and a build refuse a `std` over another `core`.
mkdir -p "$work/other"
cp -rL "$(dirname "$0")/../../library/core/src" "$work/other"
echo 'pub fn added() {}' >> "$work/other/src/lib.rt"
"$RATTLE" interface --crate-name core --library-crates core --output "$work/other/core.rti" \
  --codegen-output "$work/other/core.rtc" "$work/other/src/lib.rt"
echo 'pub use core::option::Option;' > "$work/std.rt"
below=(--crate-name std --library-crates core,std --interface "$work/core.rti" --codegen-interface "$work/core.rtc")
"$RATTLE" interface "${below[@]}" --output "$work/std.rti" --codegen-output "$work/std.rtc" "$work/std.rt"
"$RATTLE" bodies "${below[@]}" --output "$work/std.rtb" "$work/std.rt"
"$RATTLE" export --crate-name std --output "$work/std.rtg" "$work/std.rtb"
"$RATTLE" object --crate-name std --output "$work/std.rts" "$work/std.rtb" "$work/core.rtg"
cp "$work"/core.{rts,rtg} "$work/other"
echo 'fn main() {}' > "$work/empty.rt"
for step in interface codegen-interface bodies 'object --baseline'; do
  fails 'built against a `core`' "$RATTLE" $step --crate-name app --output "$work/out" \
    --interface "$work/other/core.rti" --codegen-interface "$work/other/core.rtc" \
    --interface "$work/std.rti" --codegen-interface "$work/std.rtc" "$work/empty.rt"
done
"$RATTLE" build --unproved --crate-name app --output "$work/out" \
  core="$work/core.rti" std="$work/std.rti,core" app="$work/empty.rt,core,std"
fails 'built against a `core`' "$RATTLE" build --unproved --crate-name app --output "$work/out" \
  core="$work/other/core.rti" std="$work/std.rti,core" app="$work/empty.rt,core,std"

# Or over another version of a crate that it is made from, whose private names still count.
publish_library() {
  local options=(--crate-name "$1" --library-crates core,low,std) below=()
  for dependency in "${@:3}"; do
    options+=(--interface "$work/$dependency.rti" --codegen-interface "$work/$dependency.rtc")
    below+=("$work/$dependency.rtg")
  done
  "$RATTLE" interface "${options[@]}" --output "$2/$1.rti" --codegen-output "$2/$1.rtc" "$2/$1.rt"
  "$RATTLE" bodies "${options[@]}" --output "$2/$1.rtb" "$2/$1.rt"
  "$RATTLE" export --crate-name "$1" --output "$2/$1.rtg" "$2/$1.rtb"
  "$RATTLE" object --crate-name "$1" --output "$2/$1.rts" "$2/$1.rtb" "${below[@]}"
}

# Takes the folder of `low`, the program and the error.
refused_over_part() {
  for step in interface bodies; do
    fails "$3" "$RATTLE" $step --crate-name app --output "$work/out" \
      --interface "$work/core.rti" --codegen-interface "$work/core.rtc" --interface "$1/low.rti" \
      --codegen-interface "$1/low.rtc" --interface "$work/std.rti" --codegen-interface "$work/std.rtc" "$2"
  done
  fails "$3" "$RATTLE" build --unproved --crate-name app --output "$work/out" core="$work/core.rti" \
    low="$1/low.rti,core" std="$work/std.rti,core,low" app="$2,core,low,std"
}

echo 'pub struct It(pub u8); fn xgjefdabIwNQVNO() -> u8 { 1 } pub fn f<T>(_: &T) -> u8 { xgjefdabIwNQVNO() }' > "$work/low.rt"
sed 's/(pub u8)/(pub u16)/' "$work/low.rt" > "$work/other/low.rt"
echo 'pub use low::{It, f};' > "$work/std.rt"
publish_library low "$work" core
publish_library low "$work/other" core
publish_library std "$work" core low
"$RATTLE" build --unproved --crate-name app --output "$work/out" core="$work/core.rti" \
  low="$work/low.rti,core" std="$work/std.rti,core,low" app="$work/empty.rt,core,low,std"
refused_over_part "$work/other" "$work/empty.rt" 'different versions of an item'
echo 'pub fn Thing() -> u8 { 2 } fn main() -> u8 { Thing() + std::f(&0u8) }' > "$work/colliding.rt"
fails 'two items have the id' "$RATTLE" build --unproved --crate-name app --output "$work/out" core="$work/core.rti" \
  low="$work/low.rti,core" std="$work/std.rti,core,low" app="$work/colliding.rt,core,low,std"

# An object doesn't grow with its dependencies.
(($(wc -c < "$work/b.rto") < 1024))

fails 'core.rti is the wrong kind of file: expected `object`, found `interface`' \
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work/core.rti"

# A file's second word names its compiler.
sed -i '1s/ / other/' "$work"/b.{rti,rto}
fails 'b.rto was written by another version of the compiler' link
fails 'b.rti was written by another version of the compiler' build_program
