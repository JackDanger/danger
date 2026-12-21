#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# build.sh COMPILER FOLDER OPTION..: builds the compiler, in a copy of the tree, under $RUN_UNDER.
set -euo pipefail
source bootstrap/steps.sh
: "${RUN_UNDER:?name a sandbox for the unproved compiler}"

mkdir -p "$2"
optimize "$1" "$2" "${@:3}"
link "$1" "$2" rattle --image $image
