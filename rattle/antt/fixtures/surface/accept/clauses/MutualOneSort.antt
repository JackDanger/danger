-- expect: accept
-- nf: answers
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two functions of one `mutual` block that match on ONE type, `even` and `odd` on ℕ (matches §11.9, "Several functions on one
-- sort"). ℕ's eliminator has one motive, so the two are compiled as one elimination into the pair of their values, as Lean compiles
-- them: `even n` is its component `.0`, `odd n` its component `.1`, and in `suc`'s case `odd n` is `.1` of the hypothesis for `n`.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ _. x

abbrev mutual
  even : ℕ → Bool
  even zero    = true
  even (suc n) = odd n
  odd : ℕ → Bool
  odd zero    = false
  odd (suc n) = even n

-- each clause holds by computation, at a variable too
even-suc : (n : ℕ) → even (suc n) ≡ odd n
even-suc n = refl

odd-suc-suc : (n : ℕ) → odd (suc (suc n)) ≡ odd n
odd-suc-suc n = refl

abbrev four : ℕ
four = suc (suc (suc (suc zero)))

abbrev answers : Bool × Bool × Bool × Bool
answers = (even four , odd four , even (suc four) , odd (suc four))
