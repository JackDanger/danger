#!/bin/bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
shopt -s inherit_errexit

usage() {
  cat << 'EOF2'
usage: dev/seed.sh COMPILER BASE WORKTREE

Builds a seed compiler for this checkout, as build/fast/seed, when COMPILER cannot compile this
checkout's library because the library uses an attribute, lang item or intrinsic that only this
checkout's compiler knows.

COMPILER is the trusted compiler, BASE the commit it was built from, and WORKTREE a scratch
directory. The script checks out this checkout's HEAD at WORKTREE, puts BASE's library in place of
its own, and builds that tree with dev/fastloop.sh and COMPILER: this checkout's compiler over a
library COMPILER can read. Then dev/fastloop.sh build/fast/seed builds this checkout itself.

A new WORKTREE starts from this checkout's build folder, so only what the library reaches is
compiled again; its image is marked newer than its sources, which are this checkout's own.

The seed is a dev compiler, so nothing checks it either. ./bootstrap.sh build/fast/seed proves the
checkout from it.
EOF2
}

case ${1:-} in -h | --help) usage; exit 0 ;; esac
[ $# -eq 3 ] || { usage >&2; exit 2; }
given=$(realpath "$1")
base=$2
cd "$(dirname "$0")/.."
here=$(git rev-parse HEAD)
tree=$(realpath -m "$3")
[ -d "$tree" ] || git worktree add --detach "$tree" "$here"
git -C "$tree" checkout --quiet --force --detach "$here"
git -C "$tree" checkout "$base" -- rattle/library
git -C "$tree" diff --name-only --diff-filter=A "$base" "$here" -- rattle/library | while read -r file; do
  rm -f -- "$tree/$file"
done
if [ ! -d "$tree/rattle/build" ]; then
  mkdir -p "$tree/rattle/build"
  for part in cargo mounts stage2 fast; do
    [ ! -d "build/$part" ] || cp -a "build/$part" "$tree/rattle/build/"
  done
  find "$tree/rattle/build/cargo" -path '*/release/image' -exec touch {} +
fi
"$tree/rattle/dev/fastloop.sh" "$given"
mkdir -p build/fast
cp "$tree/rattle/build/fast/rattle" build/fast/seed.new
mv build/fast/seed.new build/fast/seed
echo "build/fast/seed is this checkout's compiler built over $base's library."
