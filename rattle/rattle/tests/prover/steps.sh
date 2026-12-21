# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# What the scripts here share. Each sources it, with a scratch folder and each library's name and folder as arguments.
set -euo pipefail

work=$1
shift
libraries=()
while (($#)); do
  libraries+=(--logic "$1=$2")
  shift 2
done
logic=(--logic-hashes "$LOGIC_HASHES" "${libraries[@]}")
mkdir -p "$work"

# step STEP CRATE ARGUMENT..., where $library names the crates that count as the library's.
step() {
  "$RATTLE" "$1" --crate-name "$2" --library-crates "$library" --threads 8 --output "$work/$2.$1" "${@:3}"
}

# fails COMMAND...: it has to exit with 1, and not for a fault of the compiler's. Its errors go to $work/errors.
fails() {
  local status=0
  "$@" 2> "$work/errors" || status=$?
  [ $status = 1 ] && ! grep -q "compiler bug." "$work/errors"
}
