-- expect: accept
-- nf: r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Course-of-values recursion at an indexed vector whose index is matched by its OWN pattern in every clause. Split left
-- to right the index goes first, the vector's match re-binds that pattern's field, and the call, deep at the vector only,
-- is not structural. A function refused so is tried once more with the argument every recursive call decreases on
-- split first (matches §4.10): the vector, which determines the index.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev fr : {A : Type 0} {n : ℕ} → Vec A n → ℕ
fr {n = zero} vnil = zero
fr {n = suc zero} (vcons x vnil) = zero
fr {n = suc (suc n)} (vcons x (vcons y rest)) = suc (fr rest)

abbrev r : ℕ
r = fr (vcons zero (vcons zero (vcons zero (vcons zero (vcons zero vnil)))))
