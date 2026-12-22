#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# claim.sh PROGRAM FOLDER: lays out the claim, and the crates that it cites under the names that the prover uses.

set -euo pipefail
shopt -s inherit_errexit

here=$(dirname "$(realpath "$0")") root=$(realpath "$here/../..") out=$(realpath "$2")
export LC_ALL=C

libraries=$(find -L "$root"/{logic,compiler,antt/lib,antt/port} -name antt-project.json -not -path '*/tests/*' |
  while read -r file; do
    printf '"%s": "%s",\n' "$(grep -om1 '"name": *"[^"]*' "$file" | sed 's/.*"//')" "${file%/*}"
  done)

# library NAME SOURCES: it mounts the crates before it, and the libraries that its files name.
library() {
  local named
  named=$(grep -RhoE '\b(Rattle[A-Za-z0-9]+|X86|X86User|std|native|text|reals|mathlib|seplogic)\.[A-Z]' "$2" | sed 's/..$//' | sort -u || :)
  mkdir -p "$out/$1"
  printf '{"name": "%s", "src": "%s", "mounts": {\n%s%s}, "native-extensions": ["nat", "char", "string"]}\n' "$1" "$2" \
    "$(for it in $named; do grep "^\"$it\"" <<< "$libraries" || :; done)" "$below" > "$out/$1/antt-project.json"
}

# crate_library CRATE PART: its sources are in place already.
crate_library() {
  below+="\"Rattle.$1.${2//-/.}\": \".\""
  library "Rattle-$1-$2" "$out/Rattle-$1-$2/src"
  below=${below%\".\"}"\"$out/Rattle-$1-$2\","
}

# The compiler makes these from a crate's source. Here they are written out, to be read beside it.
written() {
  [ -e "$here/types/$1-$2.antt" ] || return 0
  install -D -m 644 "$here/types/$1-$2.antt" "$out/Rattle-$1-$2/src/Lib.antt"
  crate_library "$@"
}

below=
while read -r crate folder; do
  written "$crate" types
  mkdir -p "$out/Rattle-$crate-specs"
  cp -rL "$root/$folder/specs" "$out/Rattle-$crate-specs/src"
  [ ! -d "$root/$folder/lemmas" ] || cp -rLT "$root/$folder/lemmas" "$out/Rattle-$crate-specs/src/Lemmas"
  crate_library "$crate" specs
  written "$crate" crate-declarations
done < <(tac "$here/claims/$1.crates")

mkdir -p "$out/Claim/src"
cp "$here/claims/$1.antt" "$out/Claim/src/Wanted.antt"
printf 'pub mod Wanted\npub mod All\n' > "$out/Claim/src/Lib.antt"
echo 'use Claim.Wanted' > "$out/Claim/src/All.antt"
below=${below%,}
library Claim "$out/Claim/src"
