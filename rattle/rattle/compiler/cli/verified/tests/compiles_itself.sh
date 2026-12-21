#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A compiler that always fails meets the contract, and so does one whose output always traps. This one is neither.
# At each level it compiles its own source, and the result then writes the same bytes.
set -euo pipefail
CRATES={crates} PATHS={paths} PROGRAM={program} out=$TEST_TMPDIR
tar c --format=ustar --dereference --hard-dereference -T "$PATHS" > "$out/sources"
mapfile -t crates < "$CRATES"
library=$(sed -n 's|=library/.*||p' "$CRATES" | paste -sd,)

mir() { "$1" mir --threads 8 --library-crates "$library" "${crates[@]}" < "$out/sources"; }
compile() { "$1" compile --threads 8 --unproved $2 < "$out/mir"; }

# Writing over a copy keeps it executable, even where chmod does nothing.
# The program itself is read-only.
cp /usr/bin/true "$out/next"

mir "$PROGRAM" > "$out/mir"
for level in --baseline "" "-O3 --whole-program"; do
  compile "$PROGRAM" "$level" > "$out/next"

  mir "$out/next" | cmp - "$out/mir"
  compile "$out/next" "$level" | cmp - "$out/next"
done
