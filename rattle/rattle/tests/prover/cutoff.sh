#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Editing a proof that a crate's contracts rest on changes nothing that another crate reads. In return, the
# verdict has to refuse steps from two builds.
source "$(dirname "$0")/steps.sh"
mkdir -p "$work"/{first,second,third}

# step BUILD STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
}

# An antt file with this name, and this text after the usual imports.
antt() {
  printf 'from Prim.Native.Nat use ℕ, ◌≤◌\n%s\n' "$2" > "$work/$1.antt"
  echo "$work/$1.antt"
}

tactic='pub at_least_zero : (n : ℕ) → 0 ≤ n
at_least_zero _ = omega
pub ruleset default_tactic = (at_least_zero)'

# Sets $source, from BUILD CRATE DEPENDENCY...
name_inputs() {
  local name
  source=("$work/$1/$2.rt") below=()
  for name in "${@:3}"; do
    source+=(--interface "$work/$1/$name.interface")
    below+=(--contracts "$work/$1/$name.contracts")
  done
}

# theorem BUILD CRATE DEPENDENCY...
theorem() {
  name_inputs "$@"
  proving_step "$1" theorem "$2" "${source[@]}" "${below[@]}" --contracts "$work/$1/$2.contracts" \
    --antt "Lib.antt=$(antt proofs "$tactic")"
}

# prove BUILD CRATE SOURCE SPECS LAWS DEPENDENCY...
prove() {
  echo "$3" > "$work/$1/$2.rt"
  name_inputs "$1" "$2" "${@:6}"
  step "$1" interface "$2" "${source[@]}"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}" \
    --antt "Lib.antt=$(antt specs "$4")" --antt "../proofs/Impls.antt=$(antt laws "$5")"
  theorem "$1" "$2" "${@:6}"
}

# Takes theorems, each as BUILD/CRATE.
verdict() {
  proving_step first verdict app --fuel 0 --no-fallback $(printf "$work/%s.theorem " "$@")
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

lemma() { printf 'pub lemma : 1 ≤ 2\nlemma = %s\n' "$1"; }
lemma_from() { printf 'from Rattle.%s.specs use lemma as other\n' "$1" && lemma other; }
law() { printf 'pub impl-Small-for-u8-is_small : 1 ≤ 9\nimpl-Small-for-u8-is_small = %s\n' "$1"; }

library='#[lang = "prelude"] pub mod prelude {}
pub trait Small { ghost is_small: { 1 ≤ 9 }; }
impl Small for u8 {}'
program='fn seven<T: lib::Small>() -> u8 { 7 } fn main() -> u8 { seven::<u8>() }'

step first logic lib "${logic[@]}"
prove first lib "$library" "$(lemma omega)" "$(law omega)"
prove first app "$program" '' '' lib
verdict first/lib first/app

# New proofs of the law and of the lemma, with a new helper. The program isn't proved again.
helper=$'helper : 1 ≤ 5\nhelper = omega\n'
prove second lib "$library" "$(lemma 'let h : 1 ≤ 2 = omega in h')" "$helper$(law 'omega only helper')"
for file in contracts{,.below,.layouts}; do
  cmp "$work"/{first,second}/"lib.$file"
done
verdict second/lib first/app

# Neither proof may rest on an axiom of its own.
refused axiom proving_step third contracts lib "$work/first/lib.rt" \
  --antt "../proofs/Impls.antt=$(antt laws $'axiom anything : 1 ≤ 9\n'"$(law anything)")"

# Two lemmas, each proved from the other in some build.
prove first one '' "$(lemma omega)" '' lib
prove first other '' "$(lemma_from one)" '' lib one
prove second other '' "$(lemma omega)" '' lib
prove second one '' "$(lemma_from other)" '' lib other
verdict first/{lib,one,other,app}
verdict second/{lib,other,one} first/app
refused 'one build' verdict first/lib second/one first/other first/app

# A new statement makes another build, even if the program doesn't use it.
prove third lib "$library" "$(lemma omega)"$'\npub more : 2 ≤ 3\nmore = omega' "$(law omega)"
refused 'one build' verdict third/lib first/app

# The contracts step's records can't be another build's, or empty, or missing.
records=$work/second/lib.contracts.records
cp "$work/third/lib.contracts.records" "$records"
theorem second lib
refused 'one build' verdict second/lib first/app

: > "$records"
refused damaged theorem second lib

rm "$records"
refused "$records" theorem second lib
