#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Modified by Jack Danger for Danger, 2026

# mir.sh COMPILER FOLDER: prints the file of MIR that the compiler's step `mir` makes of that program.
# Leave THREADS at 1 for a compiler that antt built.

set -euo pipefail
shopt -s inherit_errexit
compiler=$(realpath "$1")
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh

words=() folders=()
for crate in $(crates "$2"); do
  words+=("$(name "$crate")=$(root "$crate")$(for below in $(dependencies "$crate"); do printf ,%s "$(name "$below")"; done)")
  folders+=("$(dirname "$(root "$crate")")")
done
find "${folders[@]}" -name '*.rt' -o -name '*.rs' | tar c --format=ustar --dereference --hard-dereference -T - |
  ${RUN_UNDER:-} "$compiler" mir --threads "${THREADS:-1}" --library-crates core,os,access,heap,global,alloc,std "${words[@]}"
