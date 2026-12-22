#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# listing.sh OUTPUT: builds compiler/cli/listing as ../../bootstrap.sh builds stage 1, with only antt.
# Run it after that script, which builds antt and writes the generated crates.

set -euo pipefail
shopt -s inherit_errexit
output=$(realpath -m "$1")
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh

rm -rf build/without-antt "$output".{work,cache}
export ANTT_CACHE_DIR=$output.cache
bootstrap/recheck/without-antt.sh build/without-antt
for crate in $(crates compiler/cli/listing); do
  echo "$(name "$crate") $PWD/$(root "$crate")" $(for below in $(dependencies "$crate"); do name "$below"; done)
done | sed "s|/compiler/antt/src/|/build/without-antt/|" > "$output.crates"

# Each job takes up to 4 GiB.
fit=$(awk '/^MemAvailable/ { print ($2 < 4.3e6 ? 1 : int($2 / 4.3e6)) }' /proc/meminfo)
JOBS=${JOBS:-$((fit < $(nproc) ? fit : $(nproc)))} WORK=$output.work SKIPPED=$PWD/bootstrap/skipped UNCOMPILED=$PWD/bootstrap/uncompiled \
  reference/stage0/stage0.sh --unproved "$output.crates" "$output"
