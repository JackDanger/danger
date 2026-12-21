#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# O3 copies whole bodies, so a dev object below has to keep what only its own code names.
set -euo pipefail

work=$1
mkdir -p "$work"
core=(--crate-name core --library-crates core "$(dirname "$0")/../../library/core/src/lib.rt")
"$RATTLE" interface "${core[@]}" --output "$work/core.rti" --codegen-output "$work/core.rtc"
"$RATTLE" bodies "${core[@]}" --output "$work/core.rtb" --export-output "$work/core.rtg"
"$RATTLE" object --crate-name core --library-crates core --output "$work/core.rts" "$work/core.rtb"

cat > "$work/low.rt" << END
fn step(x: u8) -> u8 { x ^ 7 }
fn apply<F: Fn(u8) -> u8>(f: &F, n: u8) -> u8 { if n == 0 { f(1) } else { apply(f, n - 1) } }
pub fn seen() -> u8 { apply(&step, 3) }
END
echo 'fn main() -> u8 { low::seen() }' > "$work/app.rt"

below=(--interface "$work/core.rti" --codegen-interface "$work/core.rtc")
"$RATTLE" interface --crate-name low "${below[@]}" "$work/low.rt" \
  --output "$work/low.rti" --codegen-output "$work/low.rtc"
"$RATTLE" bodies --crate-name low "${below[@]}" --output "$work/low.rtb" "$work/low.rt"
"$RATTLE" object --crate-name low --output "$work/low.rts" "$work/low.rtb" "$work/core.rtg"

below+=(--interface "$work/low.rti" --codegen-interface "$work/low.rtc")
"$RATTLE" bodies --crate-name app "${below[@]}" --output "$work/app.rtb" "$work/app.rt"
"$RATTLE" object --crate-name app --output "$work/app.rts" -O3 "$work"/{app,low,core}.rtb
"$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,low,app}.rts
