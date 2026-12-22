#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that each step refuses a file that is cut short, of another kind, mixed from two builds or
# damaged where the step reads it. Damage that a step skips, as unreached, leaves its result the same.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

below=(--interface "$core.rti" --codegen-interface "$core.rtc")

front() {
    "$rattle" bodies --crate-name app "${below[@]}" --interface low.rti --codegen-interface low.rtc \
        --output out app.rt
}

specialize() {
    "$rattle" object --crate-name app --output out app.rtb "$core.rtg" low.rtg
}

link() {
    "$rattle" link --unproved --crate-name app --output out "$core.rts" low.rts app.rts
}

build() {
    "$rattle" build --unproved --crate-name app --output out "core=$core.rti" low=low.rti,core app=app.rt,core,low
}

flip() {
    printf '\x5a' | dd of="$1" bs=1 seek="$2" conv=notrunc status=none
    ! cmp -s "$1" whole || printf '\xa5' | dd of="$1" bs=1 seek="$2" conv=notrunc status=none
}

# The length that begins the last 12 bytes of the input.
last_length() {
    tail -c 12 | od -An -tu4 -N4
}

# Takes the listing, with its two lengths, from a build with other texts.
mix() {
    local kept=$(($(last_length < whole) + 24))
    { head -c -$kept whole; tail -c $kept "other/$1"; } > "$1"
}

# The same for an object's own index, which comes before the listing.
mix_index() {
    local after=$(($(last_length < whole) + 24))
    local from=$(($(head -c -$after whole | last_length) + 12 + after))
    { head -c -$from whole; tail -c $from "other/$1" | head -c -$after; tail -c $after whole; } > "$1"
}

# This step reads objects whole.
imports() {
    "$rattle" imports --crate-name app --output out "$core.rts" low.rts app.rts
}

# try STEP FILE MAY_SKIP DAMAGE...
try() {
    "${@:4}"
    rm -f out
    if "$1" 2> errors; then
        [[ $3 == yes ]] && cmp -s out expected
    else
        grep -q '^error: ' errors && [[ ! -e out ]]
    fi || { echo "$1 should refuse what this leaves: ${*:4}"; cat errors; exit 1; }
    cp whole "$2"
}

places_of() {
    grep -abo "$1" whole | cut -d : -f 1 || true
}

# spoil STEP FILE OTHER MAY_SKIP, where OTHER is a file of another kind
spoil() {
    "$1"
    mv out expected
    cp "$2" whole
    local size=$(stat -c %s whole)
    try "$1" "$2" no truncate -s $((size - 1)) "$2"
    try "$1" "$2" no truncate -s 0 "$2"
    try "$1" "$2" no cp "$3" "$2"
    for at in 0 $((size - 1)) $(places_of reached-text); do
        try "$1" "$2" no flip "$2" "$at"
    done
    [[ $2 != *.rts ]] || try "$1" "$2" no mix "$2"
    [[ $2 != *.rtg ]] || try "$1" "$2" yes mix "$2"
    for at in $(seq 8 $((size / 12)) $((size - 1))) $(places_of skipped-text); do
        try "$1" "$2" "$4" flip "$2" "$at"
    done
}

publish() {
    "$rattle" interface --crate-name low "${below[@]}" --output low.rti --codegen-output low.rtc low.rt
    "$rattle" bodies --crate-name low "${below[@]}" --output low.rtb low.rt
    "$rattle" export --crate-name low --output low.rtg low.rtb
    "$rattle" object --crate-name low --output low.rts low.rtb "$core.rtg"
}

cat > low.rt <<'END'
pub fn reached<T>(_: &T) -> u8 { plain() + b"reached-text"[0] }
pub fn plain() -> u8 { b"reached-text"[1] }
pub fn skipped<T>(_: &T) -> u8 { unused() + b"skipped-text"[0] }
pub fn unused() -> u8 { b"skipped-text"[1] }
END
echo 'fn main() -> u8 { low::reached(&1u8) }' > app.rt
publish
mkdir -p other
sed 's/reached-text/REACHED-TEXT/' low.rt > other/low.rt
(cd other && publish)
front
mv out app.rtb
specialize
mv out app.rts

spoil front low.rti low.rtc no
spoil front low.rtc low.rti no
spoil specialize app.rtb app.rts no
spoil specialize low.rtg low.rts yes
spoil link low.rts low.rtg yes
imports
cp low.rts whole
try imports low.rts no mix_index low.rts

# A listing ends with the lengths of the part that is always read, and of that with the pages.
cp app.rts whole
end=$(($(stat -c %s whole) - 24))
for at in $((end - $(tail -c 24 whole | od -An -tu4 -N4))) $((end - $(tail -c 12 whole | od -An -tu4 -N4))) \
    $(places_of low::plain | tail -1); do
    try link app.rts no flip app.rts "$at"
done

spoil build low.rti low.rtc no
spoil build low.rtc low.rti no
spoil build low.rtg low.rts yes
spoil build low.rts low.rtg yes
