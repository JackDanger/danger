#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The linker reads a file 64 items at a time, and has to find a static's slots wherever that cuts.
set -euo pipefail

work=$1
mkdir -p "$work"
core=(--crate-name core --library-crates core "$(dirname "$0")/../../library/core/src/lib.rt")
"$RATTLE" interface "${core[@]}" --output "$work/core.rti" --codegen-output "$work/core.rtc"
"$RATTLE" bodies "${core[@]}" --output "$work/core.rtb"

for count in $(seq 64 127); do
  {
    echo 'fn size<T>() -> usize { core::mem::size_of::<T>() }'
    echo 'static SIZE: fn() -> usize = size::<u8>;'
    for n in $(seq "$count"); do echo "#[inline(never)] fn f$n(x: usize) -> usize { x ^ $n }"; done
    echo 'fn main() -> u8 { let mut x = SIZE();'
    for n in $(seq "$count"); do echo "x = f$n(x);"; done
    echo 'x as u8 }'
  } > "$work/app.rt"
  "$RATTLE" bodies --crate-name app --output "$work/app.rtb" \
    --interface "$work/core.rti" --codegen-interface "$work/core.rtc" "$work/app.rt"
  "$RATTLE" object --crate-name app --output "$work/app.rts" -O3 --whole-program "$work"/{app,core}.rtb
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work/app.rts"
done
