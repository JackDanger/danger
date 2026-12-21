#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Builds programs with other limits than the build's, at each level and with no proofs, and runs them.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
here=$(realpath -s "$(dirname "$0")")
core=$here/../../library/core/src/lib.rt
mkdir -p "$1"
cd "$1"

# step STEP CRATE ARGUMENT...
step() {
    "$rattle" "$1" --library-crates core --crate-name "$2" --output "$2.$1" "${limits[@]}" "${@:3}"
}

# exits STATUS ROOT LEVEL...
exits() {
    local level status
    for level in "${@:3}"; do
        step build app --unproved $level "core=$core" "app=$2,core"
        ./app.build && status=0 || status=$?
        [[ $status == "$1" ]] || { echo "$level, ${limits[*]}: $2 exited with $status"; exit 1; }
    done
}

levels=(--baseline '' '-O3 --whole-program')

limits=(--max-type-depth 300)
exits 0 "$here/nested.rt" "${levels[@]}"
limits=(--max-type-depth 299)
exits 133 "$here/nested.rt" "${levels[@]}"

sed 's/300/20000/; s/301/20001/' "$here/nested.rt" > deeper.rt
limits=(--max-type-depth 20000)
exits 0 deeper.rt "${levels[@]}"

limits=()
exits 42 "$here/many_generics.rt" "${levels[@]}"

# Proving its bound takes a chain of 60 impls, each for a larger type.
{
    echo 'trait Step0 {} impl<T> Step0 for T {} fn needs<T: Step60>() {} fn main() -> u8 { needs::<u8>(); 0 }'
    for ((n = 1; n <= 60; n++)); do echo "trait Step$n {} impl<T> Step$n for T where *const T: Step$((n - 1)) {}"; done
} > chain.rt
limits=(--max-type-depth 30 --search-depth 70)
step mir app chain.rt
limits=(--max-type-depth 30 --search-depth 50)
! step mir app chain.rt 2> errors && grep -q 'too large or deep' errors || { echo "the search should give up"; exit 1; }

# The largest depth is allowed.
limits=(--max-type-depth 4294967295)
exits 0 chain.rt --baseline
