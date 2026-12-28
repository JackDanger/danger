#!/bin/bash
# build.sh OUT: builds OUT/runword (see runword.c), natively for arm64 macOS.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: build.sh OUT}
mkdir -p "$out"
clang -arch arm64 -O2 -Wall -Wextra -Werror -o "$out/runword" "$here/runword.c"
