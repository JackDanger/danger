-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A definition used at level arguments is its body with those levels put for its parameters
-- (docs/kernel/theory.md, row Δ1). Asked of a tcoe in a definition's body: its line, the index that it carries
-- and its argument (docs/kernel/theory-data.md, row N6). Its argument is a variable applied, so it is stuck.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

viaTcoe {u} : (A : Type (u + 1) → 𝕀 → Type 0) (m : Type (u + 1) → ℕ)
  (xs : (X : Type (u + 1)) → Vec (A X 0) (m X)) → Vec (A (Type u) 1) (m (Type u))
viaTcoe = λ A m xs. tcoe 0 1 (z. Vec (A (Type u) z)) ⟨m (Type u)⟩ (xs (Type u))

sameTcoe : (A : Type 6 → 𝕀 → Type 0) (m : Type 6 → ℕ) (xs : (X : Type 6) → Vec (A X 0) (m X)) →
  Path (Vec (A (Type 5) 1) (m (Type 5))) (viaTcoe {5} A m xs)
    (tcoe 0 1 (z. Vec (A (Type 5) z)) ⟨m (Type 5)⟩ (xs (Type 5)))
sameTcoe = λ A m xs. ⟨_⟩ tcoe 0 1 (z. Vec (A (Type 5) z)) ⟨m (Type 5)⟩ (xs (Type 5))
