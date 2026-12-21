#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that a build refuses an export which is replaced after the build has opened it.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1/old" "$1/new"
cd "$1"

# publish FOLDER NUMBER
publish() {
    local below=(--crate-name low --interface "$core.rti" --codegen-interface "$core.rtc")
    echo "pub fn copied<T>(_: &T) -> u8 { $2 } pub fn linked() -> u8 { $2 }" > "$1/low.rt"
    "$rattle" interface "${below[@]}" --output "$1/low.rti" --codegen-output "$1/low.rtc" "$1/low.rt"
    "$rattle" bodies "${below[@]}" --output "$1/low.rtb" --export-output "$1/low.rtg" "$1/low.rt"
    "$rattle" object --crate-name low --output "$1/low.rts" "$1/low.rtb" "$core.rtg"
}

publish old 1
publish new 2

# On one thread, the build opens the source after the crates that are already built.
rm -f app.rt
mkfifo app.rt
"$rattle" build --unproved --threads 1 --crate-name app --output app \
    "core=$core.rti" low=old/low.rti app=app.rt,core,low 2> errors &
exec 3> app.rt
mv new/low.rtg old/low.rtg
echo 'fn main() -> u8 { low::copied(&0u8) - low::linked() }' >&3
exec 3>&-

if wait $!; then
    echo "the build took both versions"
    exit 1
fi
grep -q "old/low.rtg changed while it was read" errors
