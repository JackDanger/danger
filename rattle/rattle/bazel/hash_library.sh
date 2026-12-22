#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes NAME FOLDER PATH.., and prints the line that compiler/proving/known-logic expects.
set -euo pipefail

name=$1 folder=$2
shift 2

zero=$(mktemp)
trap 'rm "$zero"' EXIT
printf '\0' > "$zero"

# One process for all of the files.
contents() {
  local all=()
  for path; do all+=("$folder/$path" "$zero"); done
  cat -- "${all[@]}" < /dev/null
}

length=$(contents "$@" | wc -c)
prefix=$(for byte in {0..7}; do printf '\\x%02x' $((length >> 8 * byte & 255)); done)
hash=$({ printf %b "$prefix"; contents "$@"; } | sha256sum)
echo "$name" "${hash%% *}" "$@"
