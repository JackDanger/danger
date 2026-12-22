#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes MODE BIN REPOSITORY COMPILER INPUTS OUTPUTS COMMAND FOLDER ARGUMENT.., where INPUTS and OUTPUTS
# list files. REPOSITORY is Bazel's name for this workspace, which is empty unless another module is the root.
#
# FOLDER holds a step's outputs under a hash of the compiler, the arguments and every input. It leaves
# out the command and the environment, which the rules fix.
set -euo pipefail
shopt -s inherit_errexit
export LC_ALL=C

mode=$1 bin=$2 repository=$3 compiler=$4 inputs=$5 outputs=$6 command=$7 folder=$8
shift 8

# Prints each word with its paths as they are when this workspace is the root, and with BIN for Bazel's
# output folder, whose name depends on options that no proof reads.
portable() {
  set -- "${@//"external/$repository/"/}"
  set -- "${@//"external/$repository+"/external/+}"
  printf '%s\0' "${@//"$bin/"/BIN/}"
}

if sed "s|^$bin/||; s/^.//" "$inputs" | grep -F -e "external/$repository/" -e "external/$repository+" >&2; then
  echo "error: that input's path would get another's hash" >&2
  exit 1
fi

if printf '%s\n' "$@" | grep -F BIN/ >&2; then
  echo "error: that argument would get another's hash" >&2
  exit 1
fi

sums=$(xargs -d '\n' sha256sum -- < "$inputs")
mapfile -t sums <<< "$sums"
key=$({ sha256sum < "$compiler"; portable $# "$@"; portable "${sums[@]}" | sort -z; } | sha256sum)
key=${key%% *}
entry=$folder/$key.tar

bin+=${repository:+/external/$repository}
mapfile -t results < "$outputs"
results=("${results[@]#"$bin/"}")

# Only files and folders, with names that stay below the folder that they are unpacked in.
has_only_files() {
  local members names
  members=$(tar -tvf "$entry") && names=$(tar --absolute-names -tf "$entry") &&
    ! grep -q '^[^-d]' <<< "$members" && ! grep -qE '^/|(^|/)\.\.(/|$)' <<< "$names"
}

if [ "$mode" = record ]; then
  bash -c "$command" - "$@"
  # The step can write here too.
  rm -rf "$folder"
  mkdir "$folder"
  # An entry ends with its own hash, so one that is cut or renamed shows.
  last=$(mktemp -d)
  trap 'rm -r "$last"' EXIT
  echo "$key" > "$last/key"
  tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --mode=u=rwX,go=rX,a-st --hard-dereference \
    -cf "$entry" -C "$bin" "${results[@]}" -C "$last" key
  has_only_files || { echo "error: ${results[0]} has a link or a special file" >&2; exit 1; }
elif [ -f "$entry" ]; then
  has_only_files || { echo "error: $entry has a link, a special file or a name that leaves its folder" >&2; exit 1; }
  [ "$(tar -xOf "$entry" key)" = "$key" ] || { echo "error: $entry is damaged" >&2; exit 1; }
  # What was unpacked is checked again, before it gets its place.
  taken=$(mktemp -d -p "$bin")
  trap 'rm -rf "$taken"' EXIT
  tar --no-same-owner --no-same-permissions -mxf "$entry" -C "$taken" "${results[@]}"
  [ -z "$(find "$taken" ! -type d ! \( -type f -links 1 \))" ] || { echo "error: $entry hides a link or a special file" >&2; exit 1; }
  for result in "${results[@]}"; do
    rm -rf "${bin:?}/$result"
    mv "$taken/$result" "$bin/$result"
  done
else
  echo "error: build/checked has no ${results[0]} for this compiler, source and options" >&2
  echo "Unpack the release's there, or build with --define checked=off to check it yourself." >&2
  exit 1
fi
