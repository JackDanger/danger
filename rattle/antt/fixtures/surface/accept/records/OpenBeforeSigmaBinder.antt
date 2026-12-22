-- expect: accept
-- nf: TT
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §2.2 "record" (open): an opened OPERATOR applied before a `×` binder in the same sequence must take the
-- opened value at THAT application's depth, not the depth at the sequence's end (the binder `(b : ℕ) ×` stays in scope for the
-- rest of the sequence). With two monoids in scope — M adds, N keeps its right operand — `one · one` under `open N` must
-- compute by N: one. Read at the wrong depth the opened value is M (the next parameter out) and the first component says two.
-- (Guards against rebuilding the value at the end-of-sequence depth.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≡◌
abbrev ◌≡◌ : ℕ → ℕ → Type 0
a ≡ b = Path ℕ a b

pub record Monoid (A : Type 0) : Type 0 where
  infixl 7 ◌·◌
  pub ε : A
  pub ◌·◌ : A → A → A

abbrev ℕ+ : Monoid ℕ
ℕ+ = record { ε = zero; ◌·◌ = ◌+◌ }

abbrev K : Monoid ℕ
K = record { ε = zero; ◌·◌ = λ x y. y }

abbrev one : ℕ
one = suc zero

mod _ (M N : Monoid ℕ) where
  open N use ◌·◌

  abbrev T : Type 0
  T = one · one ≡ one × (b : ℕ) × b · one ≡ b

abbrev TT : Type 0
TT = T ℕ+ K
