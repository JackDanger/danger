-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Calls ONE constructor deep at or beside a course-of-values memo node (matches §11.7): `g1 l` at the memo node itself
-- (the other clause recurses two deep on the OTHER field), `nh m false` on another row than the deep call, `leak false m`
-- in a branch without a memo beside a branch that binds one. `half`, `third` and an indexed family's `vhalf` go two and
-- three deep.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

-- three deep
abbrev third : ℕ → ℕ
third zero = zero
third (suc zero) = zero
third (suc (suc zero)) = zero
third (suc (suc (suc n))) = suc (third n)

data T : Type 0 where
  leaf : T
  node : T → T → T

abbrev g1 : T → ℕ
g1 leaf = zero
g1 (node l leaf) = suc (g1 l)
g1 (node l (node a b)) = g1 l + g1 a

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

data Bool : Type 0 where
  true false : Bool

-- one deep at the memo node, the other clauses' deep call on another row
abbrev nh : ℕ → Bool → ℕ
nh zero b = zero
nh (suc m) true = nh m false
nh (suc zero) false = zero
nh (suc (suc n)) false = suc (nh n false)

-- one deep in a branch WITHOUT a memo, beside a sibling branch that binds one for the same
-- argument (the memo is per path, not per variable): the ordinary hypothesis serves the call
abbrev leak : Bool → ℕ → ℕ
leak true zero = zero
leak true (suc zero) = zero
leak true (suc (suc n)) = suc (leak true n)
leak false zero = zero
leak false (suc m) = suc (leak false m)

abbrev vhalf : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vhalf vnil = zero
vhalf (vcons x vnil) = zero
vhalf (vcons x (vcons y rest)) = suc (vhalf rest)

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

-- the clause holds for an open argument
abbrev agree : (n : ℕ) → Path ℕ (half (suc (suc n))) (suc (half n))
agree n = λ _. suc (half n)

abbrev ten : ℕ
ten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
abbrev v4 : Vec ℕ (suc (suc (suc (suc zero))))
v4 = vcons zero (vcons zero (vcons zero (vcons zero vnil)))

-- 5 + 3 + 2 + 2 + 4 + 3  (g1: left subtree node (node leaf leaf) leaf ↦ 2, so g1 l + g1 leaf = 2;
-- nh 9 true = nh 8 false = 4; leak false 3 = 3)
abbrev results : ℕ
results = half ten + third ten + g1 (node (node (node leaf leaf) leaf) (node leaf leaf)) + vhalf v4 + nh (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) true + leak false (suc (suc (suc zero)))
