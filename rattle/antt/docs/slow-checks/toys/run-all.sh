#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# usage: bash run-all.sh PATH-TO-ANTT
#
# Prints the figures and the words that docs/slow-checks.md and its entries quote. RESULTS.txt is that output
# for the antt that gave them, so  bash run-all.sh PATH-TO-ANTT | diff RESULTS.txt -  says what has moved since.
# It needs jq, uses no network, and writes only under a temporary directory, which it removes.
set -u

if [[ $# -ne 1 ]]; then
  echo "usage: bash run-all.sh PATH-TO-ANTT" >&2
  exit 2
fi
if ! command -v jq > /dev/null; then
  echo "run-all.sh: jq is needed" >&2
  exit 2
fi
ANTT=$(realpath -- "$1" 2> /dev/null)
if [[ ! -x "$ANTT" ]] || [[ -d "$ANTT" ]]; then
  echo "run-all.sh: $1 is not an executable file" >&2
  exit 2
fi
# antt ignores a relative ANTT_CACHE_DIR in favor of the user's own cache, so the directory is made absolute.
TMP=$(mktemp -d) || exit 1
TMP=$(realpath -- "$TMP")
trap 'rm -rf -- "$TMP"' EXIT
cd -- "$(dirname -- "${BASH_SOURCE[0]}")" || exit 1
export ANTT_CACHE_DIR="$TMP/cache"

# A fifth of the default, so that the toys that are meant to be refused end soon.
AT=(--step-limit 10000000)

# The report of src/FILE.antt under the flags given, or else under AT; each is made once.
report() { # FILE [antt flags]
  local file=$1 kept
  shift
  [[ $# -eq 0 ]] && set -- "${AT[@]}"
  kept="$TMP/$file$(printf '%s' "$*" | tr -c 'a-zA-Z0-9' '_').json"
  [[ -f "$kept" ]] || "$ANTT" report --no-cache "$@" "src/$file.antt" > "$kept"
  cat "$kept"
}

# shellcheck disable=SC2016  # $re, $f and $s are jq's
ROW='.declarations[] | select(.name | test($re)) | .steps as $s
  | [$f, .name, ([.status, .errors[0].kind // empty] | join(" ")), $s.elaboration, $s.kernel, $s.largest_task.kernel,
     ($s.phases | to_entries | sort_by(-.value) | .[0:3]
      | map("\(.key) \(.value * 100 / ([$s.elaboration, 1] | max) | floor)%") | join(" ")),
     .memory.elaboration_peak_charged_bytes, .memory.kernel_peak_charged_bytes]
  | @tsv'
rows() { # FILE REGEX [antt flags]
  local file=$1 regex=$2
  shift 2
  report "$file" "$@" | jq -r --arg f "$file${*:+ $*}" --arg re "$regex" "$ROW"
}

sums() { # FILE REGEX
  report "$1" | jq -r --arg f "$1" --arg re "$2" '.declarations | map(select(.name | test($re)))
    | [$f, "the sum over \($re)", (map(.steps.elaboration) | add), (map(.steps.kernel) | add)] | @tsv'
}

# Entry 0's declarations, summed by the sizes in their names.
by_sizes() { # FILE
  report "$1" | jq -r --arg f "$1" '
    def sizes: .name | sub("^[ws]"; "") | sub("_h[0-9]+$"; "");
    .declarations | map(select(.name != "trans")) | group_by(sizes) | .[]
    | [$f, (.[0] | sizes), (map(.steps.elaboration) | add), (map(.steps.kernel) | add)] | @tsv'
}

# The first error and the notes of one declaration.
words() { # FILE NAME [antt flags]
  local file=$1 name=$2
  shift 2
  report "$file" "$@" | jq -r --arg f "$file${*:+ $*}" --arg n "$name" '.declarations[] | select(.name == $n)
    | (.errors[0:1][] | "\($f) \($n): \(.kind): \(.message)"), (.notes[] | "\($f) \($n): note: \(.message)")'
}

# The first row of one table of steps.spent.
spent() { # FILE NAME TABLE [antt flags]
  local file=$1 name=$2 table=$3
  shift 3
  report "$file" "$@" | jq -rc --arg f "$file" --arg n "$name" --arg t "$table" \
    '.declarations[] | select(.name == $n) | .steps.spent[$t][0] | del(.span) | "\($f) \($n) \($t): \(.)"'
}

# Look 2 of the index: the definitions that were unfolded for NAME.
# shellcheck disable=SC2016  # $0 is awk's
RECORD_OF='/^record/ { p = 0; split($0, a, " — "); k = split(a[2], b, ", "); for (i = 1; i <= k; i++) if (b[i] == n) p = 1 } p'
look2() { # FILE NAME
  "$ANTT" check "${AT[@]}" "src/$1.antt" > /dev/null 2>&1
  printf '%s %s: ' "$1" "$2"
  "$ANTT" print "$ANTT_CACHE_DIR/records/toys.$1.decls.oantt" | awk -v n="$2" "$RECORD_OF" \
    | grep -o '^  body  *[^ ]*' | sed 's/^  body  *toys\.[A-Za-z0-9]*\.//' | paste -s -d ' '
}

# A project under TMP that holds the toys named, and whatever the caller adds to its src.
project() { # NAME TOY…
  local dir="$TMP/$1" toy
  shift
  mkdir -p "$dir/src"
  cp antt-project.json "$dir/"
  : > "$dir/src/Lib.antt"
  for toy in "$@"; do
    cp "src/$toy.antt" "$dir/src/"
    echo "mod $toy" >> "$dir/src/Lib.antt"
  done
  echo "$dir"
}

echo "A row: file, declaration, status, E, K, the largest kernel task, the largest phases of E, peak bytes of elaboration and of the kernel."

echo "--- the index: what a limit says"
words E4Whole whole
words E4Whole whole --memory-limit 256MiB
words E9Tree simp17 --step-limit 50000000
power=$(project power)
printf 'use Prim.Native.Nat.{ℕ, ◌+◌, ◌^◌}\n\nt : Id ℕ (2 ^ 2000000000) (2 ^ 2000000000 + 0)\nt = refl\n' > "$power/src/Lib.antt"
for limit in 50000000 50000000000; do
  "$ANTT" report --no-cache --allow-native-ext nat --step-limit "$limit" "$power/src/Lib.antt" | jq -r '.declarations[].errors[0].message'
done

echo "--- the index, a chain (declaration, E, K, zonking steps, unknowns created)"
report ZonkAllOrNothing \
  | jq -r '.declarations[] | select(.name | test("[0-9]$")) | [.name, .steps.elaboration, .steps.kernel, .steps.phases.zonking, .counters.metas_created] | @tsv'

echo "--- the index, look 2"
look2 E5OneProdLast plain
look2 E5OneBoxLast plain
look2 E5UseBoxLast long_line
echo "(antt check --timings on the core text of E5OneProdLast's plain: item, kind, steps, interfaces read, bodies read, their names)"
"$ANTT" print --standalone --no-cache src/E5OneProdLast.antt plain > "$TMP/plain.core.antt" 2> /dev/null
"$ANTT" check --timings -j 1 "$TMP/plain.core.antt" 2> /dev/null | grep 'plain' | cut -f1,2,4-6,8

echo "--- entry 0 (H_V_S, E, K: H helpers, V further variables, S uses of trans in each)"
by_sizes E0Where
by_sizes E0Section
rows E0Where '^w8_4_8$'
rows E0Mutual '^(block|lifted12)'
sums E0Mutual '^(g|lifted)'
rows E0Shut '^(under|lifted)'
report E0Section | jq -r '.declarations[] | select(.name == "s8_4_8_h2") | "unused by \(.name): \(.block_parameters.unused | join(" "))"'

echo "--- entry 1"
rows E1Fun '^(fun|written|go|helper|partly)'
words E1Fun fun12
words E1Fun fun16
rows E1Slow '^slow(8|16|18)$'
rows E1Written '^(written|ends|partly)16$'
rows E1Clause '16$'

echo "--- entry 2"
rows E2Long '^(by|body|hoisted|nested)'
rows E2Recursive '^(sum|seen)'
words E2Recursive sum_refused
rows E2Many '^(bare|clauses|named)'
words E2Many bare64 --step-limit 10000
rows E2Index '^flip'
rows E2Clause '^f[0-9]'

echo "--- entry 4"
rows E4Whole '^(short|whole)$'
rows E4Whole '^whole$' --step-limit 50000000
rows E4Cut '^(split|seg.|half.|whole)$'
sums E4Cut .
sums E4Doubling .
rows E4Place '^(as|in)_'
"$ANTT" nf --no-cache src/E4Shared.antt big 2>&1
shared=$(project shared E4Shared)
(cd "$shared" && { "$ANTT" nf --shared --no-cache src/E4Shared.antt big > src/Value.antt; } 2>&1)
printf 'use toys.E4Shared.{Tree}\nuse toys.E4Shared\nuse toys.Value\n\nsame : Id Tree E4Shared.big Value.big\nsame = refl\n' > "$shared/src/Same.antt"
printf 'mod Same\nmod Value\n' >> "$shared/src/Lib.antt"
"$ANTT" report --no-cache "$shared/src/Same.antt" | jq -r --arg f Same --arg re same "$ROW"

echo "--- entry 5"
for file in E5UseBoxLast E5UseProdLast; do rows "$file" '(line|opens|lemma)$'; done
for file in E5OneBoxLast E5OneProdLast; do rows "$file" '(plain|opens|lemmas?)$'; done
rows E5Refused '^same$'
words E5Refused same
echo "(file, declaration, E, K, from the cache that a check of the whole directory left)"
whole=$(project whole E5Base E5Box E5Prod E5UseBoxLast E5UseProdLast)
ANTT_CACHE_DIR="$whole/cache" "$ANTT" check "${AT[@]}" "$whole" > /dev/null 2>&1
for file in E5UseBoxLast E5UseProdLast; do
  ANTT_CACHE_DIR="$whole/cache" "$ANTT" report "${AT[@]}" "$whole/src/$file.antt" \
    | jq -r --arg f "$file" '.declarations[] | select(.name | test("line$")) | [$f, .name, .steps.elaboration, .steps.kernel, "reused \(.reused)"] | @tsv'
done

echo "--- entry 7"
rows E7Open '^o[0-9]'
rows E7Open '^o24$' --step-limit 50000000
words E7Open o24
for file in E7Function E7Elim E7Let; do rows "$file" '^o[0-9]'; done
rows E7Value '^[co][0-9]'
for file in E7Fuel E7FuelLet E7FuelElim; do rows "$file" '^c[0-9]'; done
rows E7Field '^first'

echo "--- entry 9"
rows E9Tree '^(simp|in_clause|over|by)'
rows E9Tree '^simp17$' --step-limit 50000000
spent E9Tree simp12 tactic_calls
spent E9Tree simp17 tactic_calls --step-limit 50000000
