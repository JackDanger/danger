-- expect: accept
-- nf: coeComposite
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Total-space coercion through a formal composite at an indexed sort (docs/kernel/kan-data.md
-- "Coercion", rule 1; Cavallo–Harper Lemma 6.7): the composite is homogeneous in its indices, so
-- coe pushes through it componentwise — cap and tube each coerced (here each a vcons, rebuilt
-- inside its backward fcoe) — and the result is again an fhcom, at the moved index, inside the
-- one outer fcoe. `lenComposite` checks that the eliminator still computes through all of it:
-- the length of the coerced composite of one-element vectors is the numeral 1 by conversion.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

one : ℕ
one = suc zero

single : (A : Type 0) → A → Vec A one
single = λ A x. vcons zero x vnil

coeComposite : (A : 𝕀 → Type 0) (x y : A 0) (p : Path (A 0) x y) (j : 𝕀) → Vec (A 1) one
coeComposite = λ A x y p (j : 𝕀).
  coe 0 1 (z. Vec (A z) one)
    (hcom 0 1 (Vec (A 0) one) [j = 0 ↦ k. single (A 0) (p @ k)] (single (A 0) x))

len : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len = λ A n v. elim Vec {0} A (λ _ _. ℕ) zero (λ m x xs ih. suc ih) n v

lenComposite : (A : 𝕀 → Type 0) (x y : A 0) (p : Path (A 0) x y) (j : 𝕀)
             → Path ℕ (len (A 1) one (coeComposite A x y p j)) one
lenComposite = λ A x y p (j : 𝕀). ⟨_⟩ one
