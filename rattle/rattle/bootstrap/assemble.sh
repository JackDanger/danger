#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# assemble.sh OUTPUT: compiles the MIR in this folder's module Whole, a `Source`, to an executable.
#
# The program has the statics that it reaches, or those whose ids are in the file `statics`, in order.

set -euo pipefail
shopt -s inherit_errexit

here=$(dirname "$(realpath "$0")") output=$(realpath "$1")
export imports=$here/imports
source "$here/modules.sh"
rm -f "$output"

# Hints for the backend, which checks them. Each round surveys the items that the last one found.
survey() {
  echo "$2" | evaluate "$1" 'List String' "${@:3}"
  tr ';' '\n' < "$1" | grep -oE '(needs|code|stub|missing|constant|data|zeros|local) [^"]*[^" ]' > "$1.lines" || [ $? = 1 ]
}
survey_batch() { survey "Survey$1" "survey Whole [ $(paste -sd, "$1") ]" Whole; }
export -f survey survey_batch

rm -f _* Survey* Entries* Piece* Count src/{StepSurvey,StepPiece,Entries}*
sed -Ei '/Survey|Piece|Entries|Compiled/d' src/Lib.antt
survey SurveyRuntime "survey_runtime"
survey SurveyMain "first_need Whole" Whole
[ ! -e statics ] || sed 's/^/needs static_item /' statics > SurveyStatics.lines
: > seen
for ((round = 1000; ; round++)); do
  sed -n 's/^needs //p' Survey*.lines | sort -u | comm -23 - seen > new
  [ -s new ] || break
  count=$(wc -l < new)
  echo "survey: $count items" >&2
  sort -o seen seen new
  lines=$(((count + JOBS - 1) / JOBS))
  split --lines=$((lines < 40 ? 40 : lines > ${BATCH:=300} ? BATCH : lines)) new "_${round}_"
  printf '%s\n' "_${round}_"* | each survey_batch
done

# Each line has an item's kind, hash, size, alignment and count of pointers, and then the item.
cat Survey*.lines | grep -v '^needs' | sort -u | sort -s -k2,2n > items
if grep '^missing' items | cut -d' ' -f6- | sed 's/^/error: the program needs, and has no MIR or layout for, /' | grep . >&2; then exit 1; fi
if cut -d' ' -f2 items | uniq -d | sed 's/^/error: two items have the hash /' | grep . >&2; then exit 1; fi
grep '^stub' items | cut -d' ' -f6- > stubs || :
echo "$(wc -l < stubs) functions aren't compiled, and overflow if they are called; $PWD/stubs lists them" >&2

# Writes a module of entries for each batch, and the term for the hints.
awk -v batch="$BATCH" -v bytes="${BATCH_BYTES:-300000}" '
  function pages(size) { return (int(size / 4096) + 1) * 4096 }
  function entries(low, high,   middle) {
    if (low > high) return "no_entries"
    middle = int((low + high) / 2)
    return "(entry " entries(low, middle - 1) " " key[middle] " (at (" item[middle] ") " offset[middle] ") " entries(middle + 1, high) ")"
  }
  function batches(low, high,   middle) {
    if (low == high) return term[low]
    middle = int((low + high + 1) / 2)
    return "(split " batches(low, middle - 1) " " first_key[middle] " " start[middle] " " batches(middle, high) ")"
  }
  function lay(section, cursor,   low, n, i, w, count) {
    low = made + 1
    for (i = 1; i <= lines[section] || made < low; ) {
      start[++made] = cursor; count = 0
      for (n = 0; n < batch && cursor - start[made] < bytes && i <= lines[section]; i++) {
        split(line[section, i], w, " ")
        key[++n] = w[2]; offset[n] = int((cursor + w[4] - 1) / w[4]) * w[4]
        item[n] = substr(line[section, i], length(w[1] w[2] w[3] w[4] w[5]) + 6)
        cursor += slot(w[3], w[4]); count += 24 * w[5]
      }
      first_key[made] = key[1]
      print entries(1, n) > ("Entries" made); close("Entries" made)
      term[made] = "(batch (record { start = " start[made] "; end = " cursor "; pointers = " count "; entries = λ _. Entries" made " }))"
    }
    return batches(low, made)
  }
  function slot(size, align,   room) { room = int((size + align + 14) / 16) * 16; return room < 16 ? 16 : room }
  { section = $1 == "stub" ? "code" : $1; line[section, ++lines[section]] = $0; size[section] += slot($3, $4); pointers += 24 * $5 }
  END {
    rodata = 4096 + pages(pointers); text = rodata + pages(size["constant"]); data = text + pages(size["code"])
    bss = data + pages(size["data"]); locals = bss + pages(size["zeros"]) + 4096
    printf "record { sizes = record { pointers = %d; rodata = %d; text = %d; variables = %d; bss = %d; locals = %d };",
      pointers, size["constant"], size["code"], size["data"], size["zeros"], size["local"]
    printf " rodata = %s; text = %s;", lay("constant", rodata), lay("code", text)
    printf " variables = %s; bss = %s; locals = %s }\n", lay("data", data), lay("zeros", bss), lay("local", locals)
  }' items > Layout
for entries in Entries*; do define "$entries" Entries < "$entries"; done
define Layout Hints Entries* < Layout
# The ids go in a search tree, which has to be given them out of order.
[ -e statics ] && listed=$(cat statics) || listed=$(sed -n '/ static_item 2001$/d; s/.* static_item //p' items |
  awk '{ print NR * 7919 % 10007, $1 }' | sort -n | cut -d' ' -f2)
list $listed | define Statics 'List ℕ'

# The theorem's other premise.
printf '%s\n' 'from Build.Whole use value as Whole' 'from RattleLanguage.Target use x86_64' 'from std.Path use refl, ◌≡◌' \
  'pub value : Whole.declarations.target ≡ x86_64' 'value = refl' > src/Target.antt
grep -qx 'pub mod Target' src/Lib.antt || echo 'pub mod Target' >> src/Lib.antt
"$ANTT" check --step-limit 400000000000 --memory-limit 256GiB src/Target.antt > target.log 2>&1 || { cat target.log >&2; exit 1; }

# The theorem, for the modules that the pieces are computed from, in the same cache.
cp "$here/Compiled.antt" src
echo 'pub mod Compiled' >> src/Lib.antt
"$ANTT" check --step-limit 400000000000 --memory-limit 256GiB src/Compiled.antt > proof.log 2>&1 || { cat proof.log >&2; exit 1; }

# The executable. The backend's theorem is about these pieces, in order, if each has a value.
piece() {
  echo "piece Whole Statics Layout $1" | evaluate "Piece$1" 'Option (List ℕ)' Whole Statics Layout
  [ "$(grep -c '' "Piece$1")" = 1 ] && grep -qxE 'some (\[\]|\(([0-9]+ ∷ )+\[\]\))' "Piece$1" ||
    { echo "error: piece $1 has no value" >&2; return 1; }
}
export -f piece
echo "piece_count Layout" | evaluate Count ℕ Layout
[ "$(grep -c '' Count)" = 1 ]
grep -qxE "[0-9]+" Count
echo "code: $(cat Count) pieces" >&2
seq 0 $(($(cat Count) - 1)) | each piece
for ((index = 0; index < $(cat Count); index++)); do
  { grep -oE '[0-9]+' "Piece$index" || [ $? = 1 ]; } | xargs -r printf '%016X\n'
done | sed -E 's/(..)(..)(..)(..)(..)(..)(..)(..)/\8\7\6\5\4\3\2\1/' | basenc --base16 --decode > executable
chmod +x executable
mv executable "$output"
