#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Fails if a compiler that writes only to its stage's folder can get a file out of it.

set -euo pipefail
cd "$(dirname "$0")/.."
source bootstrap/steps.sh

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export RUN_UNDER=bash

# attempt COMMANDS: links with a compiler that runs them in its stage's folder.
attempt() {
  rm -rf "$work"/{stage,outside}
  mkdir "$work"/{stage,outside}
  touch "$work/outside/kept"
  echo "cd $work/stage; $1" > "$work/compiler"
  (link "$work/compiler" "$work/stage" program) 2> /dev/null || true
  [ "$(ls "$work/outside")" = kept ] && [ ! -x "$work/outside/kept" ] || { echo "this got out: $1" >&2; exit 1; }
}

attempt 'ln -s ../outside program; mkdir program.link'
attempt 'ln -s ../outside program; touch program.link'
attempt 'ln -s ../outside/kept program.link'
