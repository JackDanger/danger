-- expect: accept
-- nf: three
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §1.2 verbatim, as far as today's elaborator takes the page's words:
-- List with its level parameter after the name, and `length` as an `elim` λ naming the
-- hypothesis of an unnamed field, `_ ∷ (_ → n)` (§2.3; docs/elaborator/s4 §4.10). `map`, ◌++◌
-- and `map-++` of §1.2 are held back
-- — the fixity line is the page's without ◌++◌.
--   The pinned normal form counts a three-element list.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where       -- {ℓ}: level parameters, right after the name (§2.2)
  []  : List A
  ◌∷◌ : A → List A → List A

abbrev length {ℓ} : {A : Type ℓ} → List A → ℕ
length = elim [ [] ↦ zero | _ ∷ (_ → n) ↦ suc n ]          -- a hypothesis for an unnamed field

abbrev three : ℕ
three = length (zero ∷ zero ∷ zero ∷ [])
