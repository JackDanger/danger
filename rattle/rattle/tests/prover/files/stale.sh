#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A verdict refuses a theorem that was proved over an older spec of a crate below it.
source "$(dirname "$0")/../steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# Only its lemmas tell what an abstract definition is, and an interface has neither one's body.
write_specs() {
  local unfolding=$'\nunfolding Small'
  if [[ $kind == abbrev ]]; then unfolding=; fi
  cat > "$work/specs.antt" << END
from Prim.Native.Nat use ℕ, ◌≤◌

${kind/abstract/} pub Small : ℕ → Type 0
Small x = x ≤ $1

pub is_small : {x : ℕ} → x ≤ $1 → Small x$unfolding
is_small it = it

pub at_most_$1 : {x : ℕ} → Small x → x ≤ $1$unfolding
at_most_$1 it = it
END
  sed -i 's/^ pub/pub/' "$work/specs.antt"
}

# answer CRATE FUNCTION OWNER LEMMA TERM
answer() {
  cat > "$work/proofs.antt" << END
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.$1.crate.needs as needs
from Rattle.$3.specs use $4

pub $2-returns {𝓁} : needs.$2-returns-goal {𝓁}
$2-returns = λ known. $4 $5
END
}

# share CRATE SOURCE SPECS DEPENDENCY...
share() {
  local source=("$work/$1.rt") below=() name
  echo "$2" > "$work/$1.rt"
  for name in "${@:4}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done
  step interface "$1" "${source[@]}"
  proving_step contracts "$1" "${source[@]}" "${below[@]}" $3
  proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
    --antt "Lib.antt=$work/proofs.antt" $sliced
}

# own CRATE LIMIT DEPENDENCY...
own() {
  local prelude=
  if [[ $1 == lib ]]; then prelude=$standard; fi
  write_specs "$2"
  answer "$1" small "$1" is_small omega
  share "$1" "$prelude pub fn small() -> u8 ensures { specs.Small result } { 7 }" \
    "--antt Lib.antt=$work/specs.antt" "${@:3}"
}

# prove_app CALL DEPENDENCY...
prove_app() {
  local below=() name
  echo "unsafe extern \"C\" { safe fn htonl(x: u32) -> u32; }
fn main() -> u8 ensures { result ≤ 9 } { $foreign $1 }" > "$work/app.rt"
  for name in "${@:2}"; do
    below+=(--interface "$work/$name.interface" --contracts "$work/$name.contracts")
  done
  proving_step theorem app "$work/app.rt" "${below[@]}" --antt "Lib.antt=$work/proofs.antt"
}

# told MESSAGE CRATE..., where no message means that antt accepts. A conditional verdict then misses its image.
told() {
  local theorems=() options=() name message=$1
  for name in "${@:2}" app; do theorems+=("$work/$name.theorem"); done
  if [[ -n $foreign ]]; then
    options=(--image "$work/no image" --axiom app)
    message=${1:-no image}
  fi
  if proving_step verdict app "${options[@]}" "${theorems[@]}" 2> "$work/errors"; then
    [[ -z $message ]] && return
  elif [[ -n $message ]] && grep -qF -- "$message" "$work/errors"; then
    return
  fi
  echo "$kind $sliced $foreign, over ${*:2}: expected: $message"
  cat "$work/errors"
  exit 1
}

step logic lib "${logic[@]}"
# A foreign function needs a library that has this type.
standard='#[lang = "prelude"] pub mod prelude {} #[lang = "option"] pub enum Option<T> { None, Some(T) }'
tactic='pub from native.List use lengths as default_tactic'

for kind in abbrev abstract; do
  for sliced in '' --sliced; do
    for foreign in '' 'let _any = htonl(1);'; do
      own lib 9
      answer app main lib at_most_9 known.small.ensures.value
      prove_app 'lib::small()' lib
      told '' lib
      own lib 99
      told 'one build' lib

      echo "$tactic" > "$work/proofs.antt"
      share lib "$standard" ''
      own low 9 lib
      answer app main low at_most_9 known.small.ensures.value
      prove_app 'low::small()' lib low
      told '' lib low
      own low 99 lib
      told 'one build' lib low

      own low 9 lib
      answer high small low at_most_9 known.small.ensures.value
      share high 'pub fn small() -> u8 ensures { result ≤ 9 } { low::small() }' '' lib low
      echo "$tactic" > "$work/proofs.antt"
      prove_app 'high::small()' lib high
      told '' lib low high
      own low 99 lib
      told 'one build' lib low high
    done
  done
done
