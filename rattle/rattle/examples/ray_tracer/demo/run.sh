#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes demo and claim. Renders tiny pictures, and compares how bright they are.
set -euo pipefail
shopt -s inherit_errexit

# brightness: checks the size of a 16 by 9 picture, and prints the mean of its bytes.
brightness() {
  cat > "$TEST_TMPDIR/picture"
  [ "$(head -c 12 "$TEST_TMPDIR/picture")" = "P6 16 9 255" ]
  tail -c +13 "$TEST_TMPDIR/picture" | od -An -v -tu1 -w1 |
    awk '{ sum += $1 } END { if (NR != 432) exit 1; print int(sum / NR) }'
}

# is_near MEAN MEAN
is_near() { (($1 - $2 < 4 && $2 - $1 < 4)); }

plain=$("$1" plain stairs 16 9 | brightness)
((plain > 10 && plain < 245))
fast=$("$1" fast stairs 16 9 | brightness)
is_near $plain $fast
claimed=$("$1" save stairs 16 9 | "$2" | brightness)
is_near $plain $claimed

# Only a scene of this size reaches the kernel in assembly, and it is too large for the plain renderer.
large=$("$1" fast desk 16 9 | brightness)
is_near 78 $large
