#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# train.sh PROGRAM LLVM_PROFDATA PROFILE [CORE]: has PROGRAM, an antt built with counters, check antt's own libraries, and writes the counts to PROFILE.
# CORE, an antt-core built with counters, checks the checked files again.
set -euo pipefail
program=$(realpath -s "$1")
work=$(mktemp -d)
trap 'kill $(jobs -p) 2>/dev/null || true; wait; rm -rf "$work"' EXIT
# Project files name libraries by relative paths, which Bazel's links would lead astray.
cp -rL "$(dirname "$0")"/../../{lib,port} "$work"

declare -A folders again
for folder in "$work"/{lib,lib/native-text,lib/reals-classical,port/*}/; do
  folder=${folder%/}
  # One thread each, since threads overwrite each other's counts.
  ANTT_CACHE_DIR=$folder/cache LLVM_PROFILE_FILE=$work/%p.profraw \
    "$program" check -j 1 "$folder" >"$folder/log" 2>&1 &
  folders[$!]=${folder#"$work"/}
done
for check in "${!folders[@]}"; do
  wait "$check" || {
    echo "\`antt check ${folders[$check]}\` ended with status $?, so there is no profile. Its last lines:" >&2
    tail -n 20 "$work/${folders[$check]}/log" >&2
    exit 1
  }
done
if (($# > 3)); then
  for folder in "${folders[@]}"; do
    LLVM_PROFILE_FILE=$work/%p.profraw "$4" --kernel both --allow-native-ext nat,char,string \
      --allow-axioms Prim.Axiom.lem,Prim.Axiom.ac "$work/$folder/cache" >"$work/$folder/log" 2>&1 &
    again[$!]=$folder
  done
  for check in "${!again[@]}"; do
    wait "$check" || {
      echo "\`antt-core\` on the checked files of ${again[$check]} ended with status $?, so there is no profile. Its last line:" >&2
      tail -n 1 "$work/${again[$check]}/log" >&2
      exit 1
    }
  done
fi
# -sparse: a function that never ran is compiled as without a profile.
"$2" merge -sparse -o "$3" "$work"/*.profraw
