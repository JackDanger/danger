-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A `mutual` block of FUNCTIONS over a 5+2+2-constructor mutual family, and lemmas about them that
-- hold by `rfl'` after ι on the left and one unfolding per recursive call on the right: each
-- member's eliminator is bound OUTSIDE its arguments (`let e = elim P⃗ m⃗ in λ t. e t`), so two
-- unfoldings of a member share their cases and meet by identity — the cost guard
-- crates/antt/tests/mutual_confirmation_cost.rs bounds the block's confirmation and the lemmas
-- (matches §11, §13).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Eq' (a : ℕ) : ℕ → Type 0 where
  rfl' : Eq' a a
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)
mutual
  data A : Type 0 where
    a0 : ℕ → A
    a1 : A → B → C → ℕ → A
    a2 : B → C → ℕ → A
    a3 : C → ℕ → A
    a4 : ℕ → A
  data B : Type 0 where
    b0 : ℕ → B
    b1 : A → B → C → ℕ → B
  data C : Type 0 where
    c0 : ℕ → C
    c1 : A → B → C → ℕ → C
abbrev mutual
  sizeA : A → ℕ
  sizeA (a0 x0) = suc (x0)
  sizeA (a1 x0 x1 x2 x3) = suc (sizeA x0 + sizeB x1 + sizeC x2 + x3)
  sizeA (a2 x0 x1 x2) = suc (sizeB x0 + sizeC x1 + x2)
  sizeA (a3 x0 x1) = suc (sizeC x0 + x1)
  sizeA (a4 x0) = suc (x0)
  sizeB : B → ℕ
  sizeB (b0 x0) = suc (x0)
  sizeB (b1 x0 x1 x2 x3) = suc (sizeA x0 + sizeB x1 + sizeC x2 + x3)
  sizeC : C → ℕ
  sizeC (c0 x0) = suc (x0)
  sizeC (c1 x0 x1 x2 x3) = suc (sizeA x0 + sizeB x1 + sizeC x2 + x3)
abbrev unf_a0 : (x0 : ℕ) → Eq' (sizeA (a0 x0)) (suc (x0))
unf_a0 x0 = rfl'
abbrev unf_a1 : (x0 : A) (x1 : B) (x2 : C) (x3 : ℕ) → Eq' (sizeA (a1 x0 x1 x2 x3)) (suc (sizeA x0 + sizeB x1 + sizeC x2 + x3))
unf_a1 x0 x1 x2 x3 = rfl'
abbrev unf_a2 : (x0 : B) (x1 : C) (x2 : ℕ) → Eq' (sizeA (a2 x0 x1 x2)) (suc (sizeB x0 + sizeC x1 + x2))
unf_a2 x0 x1 x2 = rfl'
abbrev unf_a3 : (x0 : C) (x1 : ℕ) → Eq' (sizeA (a3 x0 x1)) (suc (sizeC x0 + x1))
unf_a3 x0 x1 = rfl'
abbrev unf_a4 : (x0 : ℕ) → Eq' (sizeA (a4 x0)) (suc (x0))
unf_a4 x0 = rfl'
abbrev unf_b0 : (x0 : ℕ) → Eq' (sizeB (b0 x0)) (suc (x0))
unf_b0 x0 = rfl'
abbrev unf_b1 : (x0 : A) (x1 : B) (x2 : C) (x3 : ℕ) → Eq' (sizeB (b1 x0 x1 x2 x3)) (suc (sizeA x0 + sizeB x1 + sizeC x2 + x3))
unf_b1 x0 x1 x2 x3 = rfl'
abbrev unf_c0 : (x0 : ℕ) → Eq' (sizeC (c0 x0)) (suc (x0))
unf_c0 x0 = rfl'
abbrev unf_c1 : (x0 : A) (x1 : B) (x2 : C) (x3 : ℕ) → Eq' (sizeC (c1 x0 x1 x2 x3)) (suc (sizeA x0 + sizeB x1 + sizeC x2 + x3))
unf_c1 x0 x1 x2 x3 = rfl'
