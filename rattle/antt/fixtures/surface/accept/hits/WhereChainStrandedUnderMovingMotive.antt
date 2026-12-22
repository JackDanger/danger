-- expect: accept
-- nf: r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A lifted `where`-bound function whose support still holds a DEAD entry after pruning (
-- matches §13.6): the helper's body is a chain of solved implicits
-- (`dup`'s `{A}`, each naming the previous: §5.9's auxiliary candidates), which stay folded at lift time
-- with their whole-context spines — so the support keeps `x : Susp2 (T b)`, superseded beneath `north2` and
-- moved by `merid2`'s motive (`b ↦ b'`). The compiled case naming the helper is then a stranded reference
-- under that motive, and the clause compiler's `cases_stranded` reads the motive's goal back through it.
-- Companion of WhereInLiftedCaseUnderMovingMotive, whose helper's support is
-- now empty and so no longer strands.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)
abbrev T : Bool → Type 0
T = elim [ true ↦ ℕ | false ↦ Bool ]
abbrev fstN : ℕ → (A : Type 0) → A → ℕ
fstN x A a = x
abbrev one : ℕ
one = suc zero
abbrev two : ℕ
two = suc one
abbrev three : ℕ
three = suc two

data Susp2 (A : Type 0) : Type 0 where
  north2 south2 : Susp2 A
  merid2 : (c : Bool) (i : 𝕀) → Susp2 A [ i = 0 ↦ north2 | i = 1 ↦ south2 ]
abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
Pair A B = (P : Type ℓ) → (A → B → P) → P
abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
dup a = λ P p. p a a

abbrev h : (b : Bool) → Susp2 (T b) → ℕ → ℕ
h b north2 zero = hlp zero where
  hlp : ℕ → ℕ
  hlp k = let x0 = k in let x1 = dup x0 in let x2 = dup x1 in let x3 = dup x2 in let x4 = dup x3 in let x5 = dup x4 in let x6 = dup x5 in let x7 = dup x6 in let x8 = dup x7 in let x9 = dup x8 in let x10 = dup x9 in x0
h b north2 (suc n) = zero
h b south2 zero = zero
h b south2 (suc n) = zero
h b (merid2 true i) zero = zero
h b (merid2 true i) (suc n) = zero
h b (merid2 false i) zero = zero
h b (merid2 false i) (suc n) = zero
abbrev probe : (i : 𝕀) → ℕ
probe i = h true (merid2 true i) one
abbrev r : ℕ
r = h false north2 zero
