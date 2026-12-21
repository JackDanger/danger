#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A proof uses only the axioms that its step names, every step above has to name them, and the verdict lists them.
source "$(dirname "$0")/../steps.sh"
logic=(--logic-hashes "$work/hashes" "${libraries[@]}")

mkdir -p "$work/added"
cat > "$work/added/Lib.antt" << 'END'
from Prim.Axiom use lem
from Prim.Native.Nat use ◌≤◌
from native.Bridge use le_prop
axiom pub postulate : 1 ≤ 9
pub classically : 1 ≤ 9
classically = elim (lem (1 ≤ 9) le_prop) [ yes it ↦ it | no _ ↦ omega ]
END
{ cat "$LOGIC_HASHES"; bash "$(dirname "$0")/../../../bazel/hash_library.sh" Added "$work/added" Lib.antt; } > "$work/hashes"
logic+=(--logic "Added=$work/added")
lem=(--axiom Prim.Axiom.lem) ac=(--axiom Prim.Axiom.ac) postulate=(--axiom Added.postulate)
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1, from ${*:2}"
    cat "$work/errors"
    exit 1
  fi
}

# Gives the library's lemma, its law and a lemma in its proofs, each as a proof of 1 ≤ 9.
write() {
  local form=$'use Added\nfrom Prim.Native.Nat use ◌≤◌\npub %s : 1 ≤ 9\n%s = %s\n'
  printf "$form" lemma{,} "$1" > "$work/specs.antt"
  printf "$form" impl-Small-for-u8-is_small{,} "$2" > "$work/laws.antt"
  printf "$form" helper{,} "$3" > "$work/proofs.antt"
}

contracts() {
  proving_step contracts lib "$work/lib.rt" --antt "Lib.antt=$work/specs.antt" --antt "../proofs/Impls.antt=$work/laws.antt" "$@"
}

theorem() {
  proving_step theorem lib "$work/lib.rt" --contracts "$work/lib.contracts" --antt "Lib.antt=$work/proofs.antt" "$@"
}

program() {
  proving_step theorem app "$work/app.rt" --interface "$work/lib.interface" --contracts "$work/lib.contracts" "$@"
}

verdict() {
  proving_step verdict app --fuel 0 "$work"/{lib,app}.theorem "$@"
}

echo '#[lang = "prelude"] pub mod prelude {}
pub trait Small { ghost is_small: { 1 ≤ 9 }; }
impl Small for u8 {}' > "$work/lib.rt"
echo 'fn main() -> u8 { 7 }' > "$work/app.rt"
step interface lib "$work/lib.rt"

refused 'rests on the axiom `Added.postulate`' step logic lib "${logic[@]}" "${lem[@]}"
refused 'rests on the axiom `Prim.Axiom.lem`' step logic lib "${logic[@]}" "${postulate[@]}"
step logic lib "${logic[@]}" "${lem[@]}" "${postulate[@]}"

# check AXIOM PROOF STATEMENT. Each step keeps its cache, so the refusals also follow runs that had the axiom.
check() {
  local used="rests on the axiom \`$1\`" below="was made with the axiom \`$1\`" proofs

  for proofs in "$2 omega" "omega $2"; do
    write $proofs omega
    contracts --axiom "$1"
    refused "$below" theorem
    refused "$below" program
    refused "$used" contracts
    refused "$used" contracts "${ac[@]}"
  done

  # Only the library's theorem has it, and the program needs nothing that uses it.
  write omega omega "$2"
  contracts
  program
  theorem --axiom "$1"
  verdict --axiom "$1" 2> "$work/notes"
  for list in notes app.verdict.axioms; do
    [ "$(sed -n "/^axiom $1, in /{n;p}" "$work/$list")" = "    $3" ]
  done

  refused "$below" verdict "${ac[@]}"
  [[ ! -e $work/app.verdict && ! -e $work/app.verdict.axioms ]]
  refused "$below" proving_step typing lib "$work/lib.theorem"
  refused "$used" theorem
}

check Prim.Axiom.lem Added.classically 'axiom "Prim.Axiom.lem" {ℓ} : "Prim.Axiom.Lem" {ℓ}'
check Added.postulate Added.postulate 'axiom "Added.postulate" : "Prim.Native.Nat.◌≤◌" (\nat 1) (\nat 9)'

# A crate can't declare one, and a step can name only the logic's.
write omega omega omega
echo 'axiom pub lem : ⊥' >> "$work/proofs.antt"
refused 'rests on the axiom' theorem "${lem[@]}"
for name in Rattle.lib.crate.proofs.lem Rattle-lib-crate-proofs.lem Missing.lem; do
  refused "the logic declares no axiom" theorem --axiom $name
done

# A program that uses none of its logic's axioms has no list.
write omega omega omega
theorem
verdict
[ ! -e "$work/app.verdict.axioms" ]

# A verdict lists nothing that it can't state.
for name in Added.classically Prim.Axiom.other; do
  refused "the logic declares no axiom" verdict --axiom $name
  [ ! -e "$work/app.verdict" ]
done

# A step takes an axiom's module only as the logic step left it.
write omega omega Added.postulate
cp "$work/lib.logic/Added.oantt" "$work/kept"
for spoil in rm 'truncate -s 9'; do
  theorem "${postulate[@]}"
  $spoil "$work/lib.logic/Added.oantt"
  for name in verdict theorem; do
    rm -rf "$work"/{lib.theorem,app.verdict}.cache
    refused "as the logic step checked it" $name "${postulate[@]}"
  done
  rm -rf "$work"/{lib.theorem,app.verdict}.cache
  cp "$work/kept" "$work/lib.logic/Added.oantt"
done
theorem "${postulate[@]}"
verdict "${postulate[@]}" 2> "$work/notes"
