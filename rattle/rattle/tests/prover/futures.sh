#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A goal's text doesn't apply an `async fn`'s clauses to its future.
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

cat > "$work/app.rt" << 'END'
async fn same(n: u8) -> u8 ensures { result ≡ n } { n }

async fn user() -> u8 ensures { result ≡ 3 } {
    let first = same(1);
    let second = same(2);
    first.await
}
END
source=(--interface "$work/core.interface" --contracts "$work/core.contracts" "$work/app.rt")
proving_step contracts app "${source[@]}"
fails proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" --only user

if ! grep -qF 'Promises same-first.result (λ result. ⟦result ≡ n⟧ where n = 1)' "$work/errors" ||
  ! grep -qF 'drop-second : ' "$work/errors" || grep -qF 'drop-second : ⟦result' "$work/errors"; then
  cat "$work/errors"
  exit 1
fi

# A trait's generic method can have a future as its bound only if no impl can replace it.
extension='use core::future::Future;
pub trait Pairs: Future { METHOD pair<B: Future>(self, other: B) -> (Self, B) { (self, other) } }'
echo "${extension/METHOD/fn}" > "$work/app.rt"
fails proving_step contracts app "${source[@]}"
grep -qF 'or write `final fn`' "$work/errors"

echo "${extension/METHOD/final fn}" > "$work/app.rt"
proving_step contracts app "${source[@]}"
proving_step theorem app "${source[@]}" --contracts "$work/app.contracts"

echo 'use core::future::Future;
pub trait Pairs<B: Future>: Future { fn pair(self, other: B) -> (Self, B) { (self, other) } }' > "$work/app.rt"
proving_step contracts app "${source[@]}"
proving_step theorem app "${source[@]}" --contracts "$work/app.contracts"
