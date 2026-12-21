#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The invariants may import a module of proofs/, unless it leads to a goal or back to them.
source "$(dirname "$0")/steps.sh"

step() {
  "$RATTLE" "$1" --crate-name app --library-crates app --threads 8 --output "$work/$1" "${logic[@]}" --untracked "${@:2}"
}

# Takes each module of proofs/ and its text.
prove() {
  local files=()
  while (($#)); do
    echo "$2" > "$work/${1//\//-}.antt"
    files+=(--antt "$1.antt=$work/${1//\//-}.antt")
    shift 2
  done
  step theorem --contracts "$work/contracts" "${files[@]}" "$work/lib.rt"
}

# Takes the file at fault, the words that the error has, and then those.
refused() {
  if ! fails prove "${@:3}" || ! grep -qF "/$1.antt" "$work/errors" || ! grep -qF "$2" "$work/errors"; then
    echo "expected an error in $1 with: $2"
    cat "$work/errors"
    exit 1
  fi
}

echo 'pub struct Unused;' > "$work/lib.rt"
step contracts "$work/lib.rt"
use='use Rattle.app.crate'
both=$'pub mod A\npub mod B'

prove Invariants "$use.proofs.A.Inner" Lib "$both" A $'pub mod Inner\n'"$use.needs" A/Inner "$use.proofs.B" B "$use.given"
prove Invariants "$use.proofs.A.Inner"$'\n'"$use.proofs.B" Lib "$both" A 'pub mod Inner' A/Inner '' B "$use.proofs.A"
for name in "Mid'dle" "End'"; do
  prove Invariants "$use.proofs.$name" Lib "pub mod $name" "$name" ''
done

refused Invariants 'cites no goal' Invariants "$use.needs"
refused B 'cites no goal' Invariants "$use.proofs.A" Lib "$both" A "$use.proofs.B" B "$use.goals"
refused A-Inner 'cites no goal' Invariants "$use.proofs.A" Lib 'pub mod A' A 'pub mod Inner' A/Inner "$use.needs"
refused A 'cites no goal' Invariants "$use.proofs.A" Lib 'pub mod A' A "$use.invariants"
refused Invariants 'is in none of them' Invariants "$use.proofs" Lib ''
refused Invariants 'import each other' Invariants "$use.proofs.A" Lib "$both" \
  A $'pub mod Inner\n'"$use.proofs.B" A/Inner '' B "$use.proofs.A.Inner"
