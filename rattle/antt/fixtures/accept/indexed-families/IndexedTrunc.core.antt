-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An indexed sort with a RECURSIVE path constructor — propositional truncation per index:
-- sq n x y i : Tr A n with faces the recursive arguments x, y : Tr A n (the closed boundary
-- grammar, docs/kernel/signatures.md R2/R4; faces typed at the target's index, cf.
-- reject/indexed-families/PathConstructorFaceWrongFiber.core.antt). The loop method is a dependent path
-- between the HYPOTHESES of x and y (docs/kernel/eliminators.md: in the dependent boundary
-- interpretation "recursive variables [are read] as their hypothesis variables"), and ι on
-- `sq … r` is `(m_sq …) @ r` (docs/kernel/hits.md "This stage"). sq-β pins that at a variable i
-- against the method applied by hand; face0 pins that the constructor computes to its face.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Tr (A : Type 0) : ℕ → Type 0 where
  inc : (n : ℕ) → A → Tr A n
  sq  : (n : ℕ) → (x : Tr A n) → (y : Tr A n) → (i : 𝕀) → Tr A n [i = 0 ↦ x | i = 1 ↦ y]

-- recursion into a family of "propositions" given by a constant-path witness
rec : (A : Type 0) (B : ℕ → Type 0) (f : (n : ℕ) → A → B n)
    → (bprop : (n : ℕ) (b c : B n) → Path (B n) b c)
    → (n : ℕ) → Tr A n → B n
rec = λ A B f bprop n t.
  elim Tr {0} A (λ n _. B n) (λ n a. f n a) (λ n x hx y hy. bprop n hx hy) n t

sq-β : (A : Type 0) (B : ℕ → Type 0) (f : (n : ℕ) → A → B n)
     → (bprop : (n : ℕ) (b c : B n) → Path (B n) b c)
     → (n : ℕ) (x y : Tr A n) (i : 𝕀)
     → Path (B n) (rec A B f bprop n (sq A n x y i))
                  (bprop n (rec A B f bprop n x) (rec A B f bprop n y) @ i)
sq-β = λ A B f bprop n x y (i : 𝕀). ⟨_⟩ rec A B f bprop n (sq A n x y i)

-- the faces compute: sq at 0 is x
face0 : (A : Type 0) (n : ℕ) (x y : Tr A n) → Path (Tr A n) (sq A n x y 0) x
face0 = λ A n x y. ⟨_⟩ x
