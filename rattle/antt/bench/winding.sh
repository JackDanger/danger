#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Winding numbers of long loops on the circle, through the surface library: int_loop (±N) is an
# N-deep composite at S¹, helix of it N V types in a formal composite of types, and winding coerces
# pos zero through all of it to the numeral ±N (lib/src/Circle/LoopSpace.antt says how;
# lib/src/Circle/Winding.antt pins small cases). This is hit-cover.core.antt's measurement with the real
# integers and a real equivalence (suc_equiv, by iso_to_equiv) in place of Bool and an abstract one,
# and the negative direction — V's coercion from 1 to 0, through the fiber's center — as well.
#
#   bench/winding.sh BIN N…        e.g.  bench/winding.sh target/release/antt 100 1000
#
# For each N: the kernel steps of admitting `refl` at  winding (int_loop (±N)) ≡ ±N  (the conversion
# that forces the whole computation; from `antt report`), then /usr/bin/time's wall clock and peak
# memory of `antt nf` printing the numeral, whose answer is checked. The program is one module of a
# scratch project that mounts lib/.
set -euo pipefail
BIN=${1:?usage: winding.sh BIN N…}; shift
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
mkdir "$OUT/src"
ln -s "$HERE/../lib" "$OUT/lib"
echo '{ "name": "bench", "mounts": { "std": "lib" } }' > "$OUT/antt-project.json"
for N in "$@"; do printf 'mod W%s\nmod W%spos\nmod W%sneg\n' "$N" "$N" "$N"; done > "$OUT/src/Lib.antt"
for N in "$@"; do touch "$OUT/src/W$N.antt" "$OUT/src/W${N}pos.antt" "$OUT/src/W${N}neg.antt"; done
LIMIT=1000000000
for N in "$@"; do
  F=$OUT/src/W$N.antt
  # N in unary from its binary digits: n := dbl n, plus one for a set bit
  t=zero; bits=""; m=$N
  while (( m > 0 )); do bits="$(( m % 2 ))$bits"; m=$(( m / 2 )); done
  for (( k = 0; k < ${#bits}; k++ )); do
    t="dbl ($t)"; if [[ ${bits:k:1} == 1 ]]; then t="suc ($t)"; fi
  done
  cat > "$F" <<EOF
from std.Path use ◌≡◌, refl, ◌∙⁻¹◌
from std.Nat use ℕ, zero, suc
from std.Int use ℤ, pos, negsuc
from std.Circle.LoopSpace use int_loop, winding
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))
abbrev n : ℕ
n = $t
abbrev posN : ℤ
posN = winding (int_loop (pos n))
abbrev negN : ℤ
negN = winding (int_loop (negsuc n))
posN-computes : posN ≡ pos n
posN-computes = refl
negN-computes : negN ≡ negsuc n
unfolding ◌∙⁻¹◌
negN-computes = refl
EOF
  "$BIN" report --no-cache --step-limit $LIMIT "$F" | N=$N python3 -c '
import json, os, sys
ok = True
for d in json.load(sys.stdin)["declarations"]:
    if d["name"].endswith("-computes"):
        print("N = %s %s: %s, %s kernel steps" % (os.environ["N"], d["name"], d["status"], format(d["steps"]["kernel"], ",")))
        ok = ok and d["status"] == "admitted"
sys.exit(0 if ok else 1)
'
  for d in pos neg; do
    # a file with only this direction's definition, so that nf's time is this computation's
    G=$OUT/src/W$N$d.antt
    if [[ $d == neg ]]; then ctor=negsuc; other=posN; else ctor=pos; other=negN; fi
    grep -v -e '-computes' -e '^unfolding' -e "$other" "$F" > "$G"
    /usr/bin/time -f "       nf ${d}N: %es %MKB" "$BIN" nf --no-cache --step-limit $LIMIT "$G" ${d}N > "$OUT/nf"
    # the numeral prints as pos (suc (… zero))
    got=$(grep -o '(suc ' "$OUT/nf" | wc -l || true)
    if head -c 40 "$OUT/nf" | grep -q "^$ctor " && [[ $got -eq $N ]]; then
      echo "       = $ctor $got ✓"
    else
      echo "       WRONG: $(head -c 80 "$OUT/nf")… ($got sucs)"; exit 1
    fi
  done
done
