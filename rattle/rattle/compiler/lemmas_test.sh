#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Fails if a clause or a spec names a module of some crate's lemmas/, which a reader of specs may skip.
# A path also names each module on the way, since those decide what it means.
set -euo pipefail
export LC_ALL=C

lemmas=$(find -L compiler tools -name BUILD.bazel | while read -r build; do
  folder=${build%/*}
  [ -d "$folder/src" ] && [ -d "$folder/lemmas" ] || continue
  crate=$(sed -En 's/^    name = "(\w+)",/\1/p' "$build" | sed -n 1p)
  find -L "$folder/lemmas" -name '*.antt' -printf "Rattle.$crate.specs.Lemmas.%P\n"
done | sed 's/\.antt$//; s,[./]Lib$,,; s|/|.|g' | sort)
[ -n "$lemmas" ]

# Only one proof may say that antt accepted a project. A lemma here could pass that on to any other.
[ -d compiler/antt/accepted/specs ]
passing=$(find -L compiler/antt/lemmas compiler/antt/accepted/lemmas 2>/dev/null || true
  grep -RlE '\baccept\b' compiler/antt/specs || true
  grep -RlE '\bmod ' compiler/antt/accepted/specs || true)
[ -z "$passing" ] || { echo "These could pass on \`accept\`:"$'\n'"$passing"; exit 1; }

# No proof may learn that `AnttMayPanic` holds. Only its own module could tell, or another of that name.
marker=$(grep -vE '^(--.*|)$' compiler/antt/specs/Panics.antt)
others=$(grep -RlE '\bAnttMayPanic( :| =|[,}].* as )|as AnttMayPanic' compiler tools --include='*.antt' --include='*.rt' | grep -vx compiler/antt/specs/Panics.antt || true)
[ "$marker" = $'pub AnttMayPanic : Type 0\nAnttMayPanic = Unit {0}\nis_true : AnttMayPanic\nunfolding AnttMayPanic\nis_true = tt' ] && [ -z "$others" ] ||
  { echo "Keep \`AnttMayPanic\` true and opaque."; exit 1; }

trusted() {
  find -L compiler tools ! -path '*/examples/*' \( -name '*.rt' -o -path '*/specs/*.antt' \) -print0 | xargs -0 cat
}

whole='Rattle\.\w+\.specs\.Lemmas(\.[A-Z]\w*)+'
short=$(trusted | sed -E "s/$whole//g" | { grep -E '\bLemmas(\.[A-Z{]| as )|\b(use|from) \S*\bLemmas([ )]|$)|specs\.\{[^}]*\bLemmas\b' || true; })
[ -z "$short" ] || { echo "Write each module's whole path:"$'\n'"$short"; exit 1; }

# A file can name its children by their last word, unless it only lists them.
parents=$(find -L compiler tools -path '*/specs/Lemmas*.antt' | while read -r file; do
  children=${file/specs\/Lemmas/lemmas}
  [ -d "${children%.antt}" ] && grep -qvE '^((pub )?mod \w+|mod \w+ \{[^{}]*\} where|--.*|)$' "$file" && echo "$file" || true
done)
[ -z "$parents" ] || { echo "Move the children of these to specs/Lemmas/:"$'\n'"$parents"; exit 1; }

paths=$(trusted | grep -oE "$whole" | sort -u)

# Whoever imports such a list can reach its children by a short path.
lists=$(awk -F. '{ path = $1; for (i = 2; i < NF; i++) print path = path "." $i }' <<< "$lemmas" | sort -u)
found=$(printf '%s\n' "$lists" "$paths" | sort | uniq -d)
[ -z "$found" ] || { echo "Import a child of these by its whole path:"$'\n'"$found"; exit 1; }

named=$(echo "$paths" | awk -F. '{ path = $1; for (i = 2; i <= NF; i++) print path = path "." $i }' | sort -u)
found=$(printf '%s\n' "$lemmas" "$named" | sort | uniq -d)
[ -z "$found" ] || { echo "Move these to specs/Lemmas/, with what they import:"$'\n'"$found"; exit 1; }
