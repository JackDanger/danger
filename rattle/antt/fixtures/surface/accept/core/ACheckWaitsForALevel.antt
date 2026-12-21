-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/elaborator/s4 §4.5. Each `q` is checked once `z` has decided the level of `v`'s type.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data L {ℓ} : Type ℓ where
  l : L

data At {ℓ} (A : Type ℓ) : ℕ → Type ℓ where
  at : (n : ℕ) → A → At A n

abbrev Here {ℓ} : {A : Type ℓ} → A → ℕ → Type ℓ
Here {A = A} u n = At A n

abbrev Small : Type 0
Small = L

a_tactic : (x y : ℕ) → x ≡ y → ℕ
a_tactic x y e = let v : L = l in let q : Here v x = rw e (at y v) in let z : Small = v in zero

through_another_level : (x y : ℕ) → x ≡ y → ℕ
through_another_level x y e =
    let v : L = l in
    let w : L = v in
    let q : Here w x = rw e (at y w) in
    let z : Small = v in
    zero

a_motive : ℕ
a_motive =
    let v : L = l in
    let e : Id L v l = refl in
    let q : ℕ = elim e as (λ k _. ℕ) [ refl ↦ zero ] in
    let z : Small = v in
    zero
