#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Both stubs provide x1 (the shim table). Only container/start.c sets up the Rattle stack.
set -euo pipefail
cd "$(dirname "$0")/../../../bootstrap/backend-a64"
work=$(mktemp -d "${TMPDIR:-/tmp}/rattle-start.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$work/image" <<'PY'
from pathlib import Path
import struct
import sys

page = 16384
image = bytearray(3 * page)
struct.pack_into("<8s6Q", image, 0, b"RATTLEA6", page, 2*page, 3*page, 4*page, page, page)
# Call Linux getpid through slot 0 with the number in x6. Return 0 for a positive PID.
struct.pack_into("<7I", image, page,
    0xa9bf7bfd,  # stp x29, x30, [sp, #-16]!
    0xf9400030,  # ldr x16, [x1]
    0xd28004e6,  # mov x6, #39
    0xd63f0200,  # blr x16
    0xa8c17bfd,  # ldp x29, x30, [sp], #16
    0xf100001f,  # cmp x0, #0
    0x9a9fc7e0)  # cset x0, le
struct.pack_into("<I", image, page + 28, 0xd65f03c0)  # ret
Path(sys.argv[1]).write_bytes(image)
PY
for stub in container runtime; do
    START_C="$PWD/$stub/start.c" LINK_DIR="$work/link" bash container/link.sh "$work/image" "$work/$stub"
    codesign -v "$work/$stub"
    "$work/$stub"
    echo "$stub/start.c: shim getpid passed"
done
