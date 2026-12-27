#!/bin/bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
shopt -s inherit_errexit

usage() {
  cat << 'EOF2'
usage: dev/fastloop.sh COMPILER

Builds a dev compiler from this checkout with a trusted COMPILER, as build/fast/rattle.

It is stage 3 of bootstrap.sh alone: no prover, no O3 and no comparison of stages. As in Bazel's
dev build, a crate's object takes its own bodies and the exports of the crates below it. A step runs
again only when the contents of its inputs or the compiler changed, so after an edit it redoes only
what the edit reaches, and crates of one depth in the graph compile together. JOBS caps how many
steps run at once; it defaults to the number of processors.

Bazel's rules run it in place of build/rattle with --//bazel:rattle=//build/fast:dev, and
dev/smoke.sh checks it without Bazel.

Nothing checks what it makes. Iterate with it; prove with ./bootstrap.sh before you push.
EOF2
}

case ${1:-} in -h | --help) usage; exit 0 ;; esac
[ $# -eq 1 ] || { usage >&2; exit 2; }
given=$(realpath "$1")
cd "$(dirname "$0")/.."
exec python3 dev/fastloop.py "$given"
