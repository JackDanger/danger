#!/bin/bash
# run-cases.sh OUT [cases options]: the harness cases of backend-a64's A64.antt.
#   gen_cases.py writes OUT/project (an antt project with Cases.antt) and OUT/project/cases.h,
#   `antt nf` computes the code of every case, and OUT/cases runs them all (cases.c).
# BACKEND (default: this repo's bootstrap/backend-a64) is the backend project to test; any copy
# with absolute mounts works. ANTT (default: build/cargo-mac/release/antt) and ANTT_CACHE_DIR are
# passed to antt. Options after OUT go to OUT/cases: --runs N, --seed S, --only ID, -v,
# --write-words DIR.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
out=${1:?usage: run-cases.sh OUT [cases options]}
shift
mkdir -p "$out"
out=$(cd "$out" && pwd)
backend=$(cd "${BACKEND:-$repo/bootstrap/backend-a64}" && pwd)
antt=${ANTT:-$repo/build/cargo-mac/release/antt}
project="$out/project"
rm -rf "$project"
python3 -I "$here/gen_cases.py" "$project"
cat > "$project/antt-project.json" <<JSON
{
  "name": "A64Cases",
  "mounts": {
    "RattleMiniA64": "$backend",
    "Rattle.assembler": "$repo/build/mounts/assembler",
    "Rattle.object": "$repo/build/mounts/object",
    "native": "$repo/antt/lib/native",
    "std": "$repo/antt/lib"
  },
  "native-extensions": ["nat", "char", "string"]
}
JSON
(cd "$project" && TERM=dumb "$antt" check src/Cases.antt > "$out/check.log" 2>&1) || {
  cat "$out/check.log"
  echo "run-cases.sh: antt check of Cases.antt failed" >&2
  exit 1
}
(cd "$project" && TERM=dumb "$antt" nf src/Cases.antt cases > "$out/cases.nf" 2> "$out/nf.log") || {
  cat "$out/nf.log"
  echo "run-cases.sh: antt nf failed" >&2
  exit 1
}
clang -arch arm64 -O2 -Wall -Wextra -Werror -I "$project" -o "$out/cases" "$here/cases.c"
"$out/cases" "$out/cases.nf" "$@"
