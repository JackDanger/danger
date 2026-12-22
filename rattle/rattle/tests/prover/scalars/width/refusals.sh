#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A crate is proved for both widths, and no proof can pick one.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

step() {
  "$RATTLE" "$1" --crate-name lib --library-crates lib --threads 8 --output "$work/lib.$1" "${@:2}"
}

proving_step() {
  step "$@" "$work/lib.rt" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

header='from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where'
imports='use Rattle.lib.crate.needs as needs
from RattleLanguage.Target use x86_64
use RattleStatements.ThisTarget as Stated
from std.Logic use inl, inr'
answer='pub add {𝓁} : needs.add-needs {𝓁}
add = record {
  overflow_add-result = λ known. omega only (known.requires, known.target-width)
}'

# prove BOUND HEADER ANSWER, for a sum that is below the bound.
prove() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
#[total] pub fn add(a: usize, b: usize) -> usize requires { a + b < $1 } { a + b }
${more:-}
END
  printf '%s\n' "$2" "$imports" "$3" > "$work/proofs.antt"
  proving_step contracts &&
    proving_step theorem --contracts "$work/lib.contracts" --antt "Lib.antt=$work/proofs.antt"
}

# refused MESSAGE COMMAND...
refused() {
  if "${@:2}" 2> "$work/errors" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

step logic "${logic[@]}"
prove '2 ^ usize_bits' "$header" "$answer"

# The second bound is enough only at 64 bits.
by_cases='pub add {𝓁} : needs.add-needs {𝓁}
add = record {
  overflow_add-result = λ known. elim Stated.usize_bits_cases [
    | inl narrow ↦ omega only (known.requires, rw narrow at known.target-width)
    | inr wide ↦ omega only (known.requires, rw wide at known.target-width)
  ]
}'
prove '2 ^ 32' "$header" "$by_cases"
refused 'inl narrow' prove '2 ^ 64' "$header" "$by_cases"

# An answer for one target.
refused 'this_target' prove '2 ^ usize_bits' '' "from RattleGenerated.Prelude use ThisTarget
instance abbrev pub wide : ThisTarget
wide = record { target = x86_64 }
$answer"

refused 'start the file with these lines' prove '2 ^ usize_bits' '' "$answer"
more='pub trait Wide { ghost is_wide: { usize_bits ≡ 64 }; }' \
  refused 'a member for the width' prove '2 ^ usize_bits' "$header" "$answer"
