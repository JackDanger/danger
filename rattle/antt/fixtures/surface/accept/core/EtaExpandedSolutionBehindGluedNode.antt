-- expect: accept
-- nf: t1z
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An η-expanded solution behind a glued node: refl's implicit endpoint is solved from the first
-- endpoint to `λ n. ?f w n` with {f} still open; at the second endpoint the pair is that glued
-- solution against `?f w` at a Π type, which is conversion's η to decide (`?f w n ≡ ?f w n`) —
-- the handler must see the λ THROUGH the glued node, not read `λ n. ?f w n` back as ?f's own
-- solution ("?f occurs in itself"). Also two binders (t3) and inside a Σ endpoint (t4).
-- (unify.rs `through_solved`.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = Path A a b

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev sucf : ℕ → ℕ
sucf n = suc n

data W (f : ℕ → ℕ) : Type 0 where
  mkW : W f

data W2 (g : ℕ → ℕ → ℕ) : Type 0 where
  mkW2 : W2 g

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

-- refl's implicit ?a meets {f} twice while f is still open: ?a := λ n. ?f n from the first
-- endpoint, then ?a ≡ ?f at ℕ → ℕ (an η-instance); f is fixed afterward by the W argument
abbrev k3 : {f : ℕ → ℕ} → Path (ℕ → ℕ) (λ n. f n) f → W f → ℕ
k3 e w = zero

abbrev t1 : W sucf → ℕ
t1 w = k3 refl w

abbrev k4 : {f : ℕ → ℕ} → Path (ℕ → ℕ) f (λ n. f n) → W f → ℕ
k4 e w = zero

abbrev t2 : W sucf → ℕ
t2 w = k4 refl w

abbrev k5 : {g : ℕ → ℕ → ℕ} → Path (ℕ → ℕ → ℕ) (λ m n. g m n) g → W2 g → ℕ
k5 e w = zero

abbrev t3 : W2 add → ℕ
t3 w = k5 refl w

abbrev k6 : {f : ℕ → ℕ} → Path ((h : ℕ → ℕ) × ℕ) (λ n. f n , zero) (f , zero) → W f → ℕ
k6 e w = zero

abbrev t4 : W sucf → ℕ
t4 w = k6 refl w

abbrev t1z : ℕ
t1z = t1 mkW
