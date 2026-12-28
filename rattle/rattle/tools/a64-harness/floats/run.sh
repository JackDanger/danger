#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# run.sh OUT [floats options]: P2.1's harness cases of backend-a64's Statements/Floats.antt and
# Statements/Atomics.antt. gen.py writes OUT/project (Cases.antt, which mounts the backend) and
# OUT/cases.h; `antt check` and `antt nf` compute the code of every case; OUT/floats (floats.c)
# runs each natively in MAP_JIT memory and compares it with values computed in C.
# BACKEND (default: this repo's bootstrap/backend-a64), ANTT and ANTT_CACHE_DIR as in
# ../run-cases.sh. It writes OUT/disasm.txt: each case's code through clang and otool.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
out=${1:?usage: run.sh OUT [floats options]}
shift
mkdir -p "$out"
out=$(cd "$out" && pwd)
backend=$(cd "${BACKEND:-$repo/bootstrap/backend-a64}" && pwd)
antt=${ANTT:-$repo/build/cargo-mac/release/antt}
project="$out/project"
rm -rf "$project"
python3 -I "$here/gen.py" "$project" "$backend"
mv "$project/cases.h" "$out/cases.h"
export TERM=dumb
(cd "$project" && "$antt" check -j 1 src/Cases.antt > "$out/check.log" 2>&1) || {
  grep -v ': note: ' "$out/check.log"
  echo "run.sh: antt check of Cases.antt failed" >&2
  exit 1
}
(cd "$project" && "$antt" nf src/Cases.antt cases > "$out/cases.nf" 2> "$out/nf.log") || {
  cat "$out/nf.log"
  echo "run.sh: antt nf failed" >&2
  exit 1
}
python3 -I - "$out/cases.nf" "$out/disasm.s" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
with open(sys.argv[2], "w") as s:
    s.write("\t.text\n")
    for group in re.findall(r"\(([^()]*)\)", text):
        values = [int(v) for v in re.findall(r"\d+", group)]
        if len(values) < 2 or values[1] == 2 ** 32:
            continue
        s.write(f"_case_{values[0]}:\n")
        body = values[2:]
        for i in range(0, len(body), 4):
            s.write("\t.inst 0x%08x\n" % int.from_bytes(bytes(body[i:i + 4]), "little"))
PY
clang -arch arm64 -c "$out/disasm.s" -o "$out/disasm.o"
otool -tv "$out/disasm.o" > "$out/disasm.txt"
clang -arch arm64 -O2 -Wall -Wextra -Werror -I "$out" -o "$out/floats" "$here/floats.c" -lm
"$out/floats" "$out/cases.nf" "$@"
