-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Both coercions run along p, so u's type is the type asked for.

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

ok : (A B : Type 0) (p q : Path (Type 0) A B) (n : ℕ) (x : Vec A n) (Q : Vec B n → Type 0)
  → Q (tcoe 0 1 (z. Vec (p @ z)) ⟨n⟩ x) → Q (tcoe 0 1 (z. Vec (p @ z)) ⟨n⟩ x)
ok = λ A B p q n x Q u. u
