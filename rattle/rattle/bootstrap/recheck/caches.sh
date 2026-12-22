#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# caches.sh FOLDER: lists, in order, the caches that `bazel build //FOLDER` left as it proved that program.

set -euo pipefail
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh
bin=$(realpath "${BIN:-bazel-bin}")

ls -d "$bin"/bazel/checked_linux_logic "$bin"/compiler/*logic 2> /dev/null
for crate in $(crates "$1"); do
  own=$bin/${crate%:*}/$(name "$crate")
  # A verdict type checks its own part of each crate of the library.
  for step in contracts theorem $([[ $crate = library/* ]] || echo typing) verdict; do
    [ ! -d "$own.$step.cache" ] || echo "$own.$step.cache"
  done
done
