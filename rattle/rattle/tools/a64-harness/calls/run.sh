#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# run.sh TREE OUT: P1.7's call test. TREE is a scratch copy of bootstrap/backend-a64 with absolute
# mounts (INTERFACES.md section 10), never the repo's own tree, because this adds CallsTest to its
# Lib.antt. It checks CallsTest.antt there, has antt compute the image, disassembles it into
# OUT/image.txt, and runs it in MAP_JIT memory with calls.c and enter.s.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
[ $# -eq 2 ] || { echo "usage: run.sh TREE OUT" >&2; exit 2; }
tree=$(cd "$1" && pwd)
out=$2
if [ "$tree" = "$repo/bootstrap/backend-a64" ]; then
  echo "run.sh: give a scratch copy of backend-a64, not the repo's own" >&2
  exit 2
fi
antt=${ANTT:-$repo/build/cargo-mac/release/antt}
export TERM=dumb
mkdir -p "$out"
cp "$here/CallsTest.antt" "$tree/src/CallsTest.antt"
grep -qx 'pub mod CallsTest' "$tree/src/Lib.antt" || echo 'pub mod CallsTest' >> "$tree/src/Lib.antt"

(cd "$tree" && "$antt" check src/CallsTest.antt) | grep -v ': note: ' || true
(cd "$tree" && "$antt" nf src/CallsTest.antt facts) > "$out/facts.txt"
(cd "$tree" && "$antt" nf src/CallsTest.antt image_bytes) > "$out/bytes.txt"
(cd "$tree" && "$antt" nf src/CallsTest.antt extras_bytes) > "$out/extras-bytes.txt"
echo "facts (image valid, image, callee, caller, big caller, stub anywhere 0, prologue 64,"
echo "       prologue 2^25, extras valid):"
cat "$out/facts.txt"

to_s() {
python3 -I - "$1" "$2" "$3" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
values = [int(v) for v in re.findall(r"\d+", text)]
assert values and all(v < 256 for v in values), "not a list of bytes"
assert len(values) % 4 == 0, len(values)
open(sys.argv[2], "wb").write(bytes(values))
with open(sys.argv[3], "w") as s:
    s.write("\t.text\n")
    for i in range(0, len(values), 4):
        s.write("\t.inst 0x%08x\n" % int.from_bytes(bytes(values[i:i + 4]), "little"))
PY
}
to_s "$out/bytes.txt" "$out/image.bin" "$out/image.s"
to_s "$out/extras-bytes.txt" "$out/extras.bin" "$out/extras.s"
for name in image extras; do
  clang -arch arm64 -c "$out/$name.s" -o "$out/$name.o"
  otool -tv "$out/$name.o" > "$out/$name.txt"
done
echo "extras (prologue of 64 at 0, call with 8 arguments, leave, stub at 4096):"
tail -n +3 "$out/extras.txt"
clang -arch arm64 -O1 -Wall -Werror "$here/calls.c" "$here/enter.s" -o "$out/calls"
"$out/calls" "$out/image.bin"
