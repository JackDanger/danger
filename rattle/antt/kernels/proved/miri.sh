#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Miri over the unsafe code of the proved kernel: the tests of antt-proved-store and small sessions of this crate, under both
# aliasing models. A tree holds an address as a number, so provenance is not strict. crates/antt-appendvec/miri.sh says where to run it.
#
#   kernels/proved/miri.sh       # run; when green, record it in kernels/proved/miri-checked (commit it)
#   kernels/proved/miri.sh key   # print the key, which devloop.sh compares with the record; needs no Miri
set -euo pipefail
cd "$(dirname "$0")/../.."
CRATE=kernels/proved STORE=kernels/proved/store
RECORD=$CRATE/miri-checked
MANIFEST=Cargo.toml
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml

# The files that make, lend and empty heaps, their tests and this script; the edition, the profiles and the compiler.
key() {
  {
    sha256sum "$STORE"/src/{hint,life,pool,raw}.rs "$STORE"/src/{raw,life}/*.rs "$CRATE"/src/{lib,shelf}.rs "$CRATE"/{tests/*.rs,miri.sh} \
      && awk '/^\[/ { keep = /^\[workspace\.package\]|^\[profile\./ } keep && !/^[[:space:]]*(#|$)/' "$MANIFEST" \
      && rustc --version
  } | sha256sum | cut -d' ' -f1
}
if [[ $# -eq 1 && $1 == key ]]; then
  key
  exit 0
fi
if [[ $# -ne 0 ]]; then
  echo "usage: kernels/proved/miri.sh [key]" >&2
  exit 2
fi

if ! cargo miri --version >/dev/null 2>&1 \
  || { command -v rustup >/dev/null && ! rustup component list --installed | grep '^rust-src' >/dev/null; }; then
  echo "miri.sh: this toolchain lacks the miri or the rust-src component. Run: rustup component add miri rust-src. On a machine that times antt, do so under a separate RUSTUP_HOME." >&2
  exit 2
fi
# (a fresh directory, so that no other checkout's program is run)
unset CARGO_UNSTABLE_FINE_GRAIN_LOCKING CARGO_BUILD_BUILD_DIR
CARGO_TARGET_DIR=$(mktemp -d "${TMPDIR:-/tmp}/antt-proved-miri.XXXXXX")
export CARGO_TARGET_DIR
# shellcheck source=/dev/null
source tools/workspace/own-workspace.sh
trap 'rm -rf -- "$CARGO_TARGET_DIR"; leave_own_workspace' EXIT
own_workspace

SEEDS=0..8
BEFORE=$(key)
# (no address is used twice, so that a tree which has ended cannot be read as a newer one)
COMMON="-Zmiri-permissive-provenance -Zmiri-symbolic-alignment-check -Zmiri-address-reuse-rate=0"
# With the flags $1, the tests that the other arguments choose, under the two models side by side.
both() {
  local stacked
  MIRIFLAGS="$COMMON $1" cargo miri test -q -p antt-proved-store -p antt-proved --lib --tests -- "${@:2}" &
  stacked=$!
  MIRIFLAGS="$COMMON $1 -Zmiri-tree-borrows" cargo miri test -q -p antt-proved-store -p antt-proved --lib --tests -- "${@:2}"
  wait "$stacked"
}
both "" --skip threads
both "-Zmiri-many-seeds=$SEEDS" threads
if [[ "$(key)" != "$BEFORE" ]]; then
  echo "miri.sh: the files changed while Miri ran; nothing recorded. Run it again." >&2
  exit 1
fi
{
  echo "$BEFORE"
  echo "Miri passed with this key ($(cargo miri --version), $(rustc --version)): the tests under Stacked Borrows and under Tree Borrows, each with $COMMON; those with threads over seeds $SEEDS. Written by kernels/proved/miri.sh; a claim by whoever ran it, which the gate checks for staleness and cannot check for truth."
} >"$RECORD"
echo "miri green (the proved kernel); recorded in $RECORD: key $BEFORE"
