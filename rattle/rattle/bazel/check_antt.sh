#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Modified by Jack Danger for Danger, 2026

# Takes ANTT JOBS FOLDER OUT AXIOM,.. FOLDER=PROJECT.. -- CHECKED.., and checks the library that is placed at FOLDER.
# Each CHECKED is the OUT of a library below it, which antt takes on trust.
set -euo pipefail

antt=$1 jobs=$2 folder=$3 out=$4
IFS=, read -ra axioms <<< "Prim.Axiom.lem,Prim.Axiom.ac,$5"
shift 5
layout=()
while [ "$1" != -- ]; do
  layout+=("$1")
  shift
done
shift

# Any other path could place a library where the search for axioms doesn't look.
for path in "$folder" "${layout[@]%%=*}"; do
  if [[ ! $path =~ ^[[:alnum:]_-]+(/[[:alnum:]_-]+)*$ ]]; then
    echo "$path: a library's folder has to be a relative path of letters, digits, - and _" >&2
    exit 1
  fi
done

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$(dirname "$0")/lay_out.sh" "$work/tree" "${layout[@]}"

# antt accepts whichever axioms a project file lists. A backslash could spell that key another way.
projects=$(find "$work/tree" -name antt-project.json -exec cat {} +)
for name in "${axioms[@]}"; do
  projects=${projects//"\"$name\""/}
done
projects=$(sed -zE 's/"axioms": *\[[,[:space:]]*\]//g' <<< "$projects")
if [[ $projects =~ axioms|\\ ]]; then
  echo "$folder: a project file can't have a backslash, or any \"axioms\" but ${axioms[*]}" >&2
  exit 1
fi

mkdir "$work/cache"
for checked; do
  find "$PWD/$checked" -name '*.oantt' -exec ln -sft "$work/cache" {} +
done

antt=$PWD/$antt
step_limit_args=()
if [ -n "${ANTT_STEP_LIMIT:-}" ]; then
  step_limit_args=(--step-limit "$ANTT_STEP_LIMIT")
fi
if ! said=$(cd "$work/tree" && ANTT_CACHE_DIR=$work/cache "$antt" check "${step_limit_args[@]}" -j "$jobs" "$folder/src" 2>&1); then
  grep -v ' 0 rejected, 0 with holes$' <<<"$said" >&2
  exit 1
fi
# Only the antt that rechecks a release prints such lines.
grep '^KERNELS' <<<"$said" >&2 || true
find "$work/cache" -maxdepth 1 -type f -name '*.oantt' -exec mv -t "$out" {} +
