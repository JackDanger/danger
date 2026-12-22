#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run COMMAND…: runs it with antt as a Cargo workspace of its own, as in `tools/workspace/run cargo build --release -p antt`.
set -euo pipefail
unset CDPATH
from=$PWD
cd "$(dirname "$0")/../.."
antt=$PWD
# shellcheck source=/dev/null
source tools/workspace/own-workspace.sh
trap 'cd "$antt"; leave_own_workspace' EXIT
own_workspace
cd "$from"
"$@"
