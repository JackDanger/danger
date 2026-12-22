#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A function that is passed by name keeps its contract, so a bound is no way around it.
source "$(dirname "$0")/steps.sh"
library=core

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

core=$(dirname "$0")/../../library/core
step logic core "${logic[@]}"
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

callers='fn apply<F: FnOnce(u8) -> u8 + Drop>(f: F, x: u8) requires { F-FnOnce.pre f x } {}
#[total] fn any<F: FnOnce(u8) -> u8 + Unconditional>(f: F) -> u8 { f(0) }'

# Takes a crate's source, words that the errors about its function `user` have, and maybe that one's answers.
refused() {
  local source=(--interface "$work/core.interface" --contracts "$work/core.contracts" "$work/app.rt")
  echo "$1 $callers" > "$work/app.rt"
  proving_step contracts app "${source[@]}"

  if (($# > 2)); then
    printf '%s\n' 'from RattleGenerated.Prelude use ThisTarget' 'mod proofs ⦃this_target : ThisTarget⦄ where' 'from Rattle.app.crate.needs use user-needs' \
      'pub user {𝓁} : user-needs {𝓁}' "user = record { $3 }" > "$work/Lib.antt"
    source+=(--antt "Lib.antt=$work/Lib.antt")
  fi
  if ! fails proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${only[@]}" ||
    ! grep -qF -- "$2" "$work/errors"; then
    echo "expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
}

only=(--only user)
positive='fn f(x: u8) -> u8 requires { 0 < x } { x }'
refused "$positive fn user() { apply(f, 0); }" 'goal apply-requires'
refused "$positive fn user() { apply(f, 0); }" 'Lib.antt:5' 'apply-requires = λ _. tt'
refused "$positive fn user() { apply(f, 0); }" 'Lib.antt:5' 'apply-requires = λ _. record { lower = omega }'
refused "$positive fn user() { any(f); }" 'may have a `requires` as `Unconditional`'

refused '#[never_panics] fn f(x: u8) -> u8 { x } #[total] fn user() { any(f); }' 'goal any-ends'
refused 'fn f(x: u8) -> u8 { x } #[never_panics] fn user() { any(f); }' 'goal any-allowed'
refused '#[unconfined] fn f(x: u8) -> u8 { x } fn user() { any(f); }' 'may do any IO'

long='fn f(_a: u8, _b: u8, _c: u8, _d: u8, _e: u8, _f: u8, _g: u8, _h: u8, _i: u8, _j: u8, _k: u8, _l: u8, _m: u8, _n: u8, _o: u8, _p: u8, x: u8) -> u8'
refused "$long requires { 0 < x } { x } fn user() { let _p = f; }" 'over 16 parameters'
refused "$long ensures { ⊤ } { x } fn user() { let _p = f; }" 'over 16 parameters'

refused 'fn f(x: u8) -> u8 ghost n: { ℕ } { x } fn user() { any(f); }' 'a function with ghost parameters'
refused 'fn f(x: u8) -> u8 requires* { ftrue } { x } fn user() { any(f); }' 'a function with starred clauses'
refused 'fn f(x: u8) -> u8 always io { ⊤ } { x } fn user() { any(f); }' 'is about IO or locks'

# A closure's clause is checked even if nothing uses or keeps it.
false_clause='|x: u8| -> u8 ensures { ⊥ } { x }'
only=()
refused "static X: u8 = { let f = $false_clause; 1 };" 'X-closure-1'
refused "static X: fn(u8) -> u8 = $false_clause;" 'X-closure-1'
refused "const X: fn(u8) -> u8 = $false_clause;" 'X-closure-1'
refused "const X: u8 = { let f = $false_clause; 1 };" 'never called'
