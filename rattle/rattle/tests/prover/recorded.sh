#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Edits what a proof was made from, after its step has ended. The next step has to notice.
source "$(dirname "$0")/steps.sh"
library=core

prove() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

verdict() {
  prove verdict app --fuel 0 --no-fallback "$work/app.theorem"
}

# refused TEXT COMMAND...
refused() {
  fails "${@:2}" && grep -q "$1" "$work/errors" ||
    { echo "expected an error with: $1"; cat "$work/errors"; exit 1; }
}

step logic core "${logic[@]}"

# A spec's file may have any name.
echo 'fn main() -> u8 { 7 }' > "$work/app.rt"
echo '-- none' > "$work/specs.txt"
prove contracts app --antt "Lib.antt=$work/specs.txt" "$work/app.rt"
prove theorem app --contracts "$work/app.contracts" "$work/app.rt"
verdict
echo >> "$work/specs.txt"
refused 'out of date, since .*specs.txt' verdict

# A file may leave itself out.
echo 'macro_rules! declare { () => { mod part; }; } declare!(); fn main() -> u8 { 7 }' > "$work/app.rs"
echo '#![cfg(test)]' > "$work/part.rs"
prove theorem app "$work/app.rs"
verdict
echo 'pub fn now_in() {}' > "$work/part.rs"
refused 'out of date, since .*part.rs' verdict
rm "$work/part.rs"

# A module may have only one file.
echo 'mod part; fn main() -> u8 { part::get() }' > "$work/app.rt"
echo 'pub fn get() -> u8 { 7 }' > "$work/part.rt"
prove theorem app "$work/app.rt"
mkdir "$work/part"
for rival in part.rs part/mod.rs; do
  verdict
  touch "$work/$rival"
  refused "out of date, since .*$rival is a second file" verdict
  rm "$work/$rival"
done

# The files beside contracts go with them.
echo 'pub struct It { pub value: u8 } pub fn get() -> u8 { 7 }' > "$work/lib.rt"
prove contracts lib "$work/lib.rt"
for extension in records layouts; do cp "$work/lib.contracts.$extension" "$work/older.$extension"; done
echo 'pub struct It { pub value: u64 } pub fn get() -> u8 { 7 } pub fn more() {}' > "$work/lib.rt"
step interface lib "$work/lib.rt"
prove contracts lib "$work/lib.rt"
prove theorem lib --contracts "$work/lib.contracts" "$work/lib.rt"
prove typing lib --contracts "$work/lib.contracts" "$work/lib.theorem"

# with_older EXTENSION FILE COMMAND...
with_older() {
  cp "$work/lib.contracts.$1" "$work/newer"
  cp "$2" "$work/lib.contracts.$1"
  refused "lib.contracts.$1 wasn't made with" "${@:3}"
  mv "$work/newer" "$work/lib.contracts.$1"
}

with_older layouts "$work/older.layouts" prove typing lib --contracts "$work/lib.contracts" "$work/lib.theorem"
with_older records "$work/app.contracts.layouts" \
  prove theorem lib --contracts "$work/lib.contracts" "$work/lib.rt"
with_older below "$work/older.layouts" prove theorem lib --contracts "$work/lib.contracts" "$work/lib.rt"
