#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Miri over src/raw.rs, the crate's file of unsafe code: its own tests (src/raw/tests.rs), under both aliasing
# models, on Linux's road and on that of other systems. crates/antt-appendvec/miri.sh says where to run it.
#
#   kernels/judge/miri.sh       # run; when green, record it in kernels/judge/miri-checked (commit it)
#   kernels/judge/miri.sh key   # print the key, which devloop.sh compares with the record; needs no Miri
set -euo pipefail
cd "$(dirname "$0")/../.."
CRATE=kernels/judge
RECORD=$CRATE/miri-checked
MANIFEST=Cargo.toml LOCK=Cargo.lock
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml LOCK=tools/workspace/workspace.lock

# The two files and this one, and of the workspace what antt-appendvec's key takes. The crate's other files cost no run.
key() {
  {
    sha256sum "$CRATE/src/raw.rs" "$CRATE/src/raw/tests.rs" "$CRATE/miri.sh" \
      && awk '
        # the tables kept whole; the libc entry kept to its end, be it one line, an inline table
        # broken over several, or a [workspace.dependencies.libc] table
        /^\[/ { keep = /^\[workspace\.package\]|^\[profile\.|^\[workspace\.dependencies\.libc\]/; libc = 0 }
        /^libc[[:space:]]*=/ { libc = 1 }
        (keep || libc) && !/^[[:space:]]*(#|$)/ { print }
        libc && !/[{\[,][[:space:]]*(#.*)?$/ { libc = 0 }' "$MANIFEST" \
      && grep -A3 '^name = "libc"$' "$LOCK" \
      && rustc --version
  } | sha256sum | cut -d' ' -f1
}
if [[ $# -eq 1 && $1 == key ]]; then
  key
  exit 0
fi
if [[ $# -ne 0 ]]; then
  echo "usage: kernels/judge/miri.sh [key]" >&2
  exit 2
fi

if ! cargo miri --version >/dev/null 2>&1 \
  || { command -v rustup >/dev/null && ! rustup component list --installed | grep '^rust-src' >/dev/null; }; then
  echo "miri.sh: this toolchain lacks the miri or the rust-src component. Run: rustup component add miri rust-src. On a machine that times antt, do so under a separate RUSTUP_HOME." >&2
  exit 2
fi
# (a fresh directory, so that no other checkout's program is run)
unset CARGO_UNSTABLE_FINE_GRAIN_LOCKING CARGO_BUILD_BUILD_DIR
CARGO_TARGET_DIR=$(mktemp -d "${TMPDIR:-/tmp}/antt-judge-miri.XXXXXX")
export CARGO_TARGET_DIR
# shellcheck source=/dev/null
source tools/workspace/own-workspace.sh
trap 'rm -rf -- "$CARGO_TARGET_DIR"; leave_own_workspace' EXIT
own_workspace

SEEDS=0..16
BEFORE=$(key)
COMMON="-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check"
# The tests whose names hold $2, on the road $1, under the two models side by side.
both() {
  local road=$1 flags=$3 stacked
  MIRIFLAGS="$COMMON $flags" cargo miri test -q -p antt-judge --lib ${road:+"$road"} "raw::tests::$2" &
  stacked=$!
  MIRIFLAGS="$COMMON $flags -Zmiri-tree-borrows" cargo miri test -q -p antt-judge --lib ${road:+"$road"} "raw::tests::$2"
  wait "$stacked"
}
for road in "" "--config=tools/cfg/any-unix.toml"; do
  echo "== miri $road"
  both "$road" "" ""
  both "$road" threads "-Zmiri-many-seeds=$SEEDS"
done
if [[ "$(key)" != "$BEFORE" ]]; then
  echo "miri.sh: the files changed while Miri ran; nothing recorded. Run it again." >&2
  exit 1
fi
{
  echo "$BEFORE"
  echo "Miri passed on src/raw.rs with this key on $(date -u +%Y-%m-%d) ($(cargo miri --version), $(rustc --version)): its tests under Stacked Borrows and under Tree Borrows, with and without tools/cfg/any-unix.toml, each with $COMMON; those with threads over seeds $SEEDS. Written by kernels/judge/miri.sh; a claim by whoever ran it, which the gate checks for staleness and cannot check for truth."
} >"$RECORD"
echo "miri green (antt-judge's raw.rs); recorded in $RECORD: key $BEFORE"
