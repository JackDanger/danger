-- expect: accept
-- nf: onLoop
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Definitions BY CLAUSES over higher inductive types (spec s4 §4.10, s6): a path constructor's
-- pattern binds its dimensions after its fields, `f (loop i) = e`, exactly as an `elim` case does,
-- and the clause is the cube the kernel's method is — its faces compared with the point clauses'
-- values. Structural recursion through a path constructor's recursive fields is by call
-- (`squash (idT A x) (idT A y) i`) or by named hypothesis, and a call that keeps an argument
-- matched by a path constructor (`halve (loop i) n`) resolves like any other: the clause check's
-- left side and the call's kept argument are the constructor's LINE — its constant at the type's
-- parameters.
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev double : S¹ → S¹
double base = base
double (loop i) = hcom 0 1 (loop i) [ i = 0 ↦ j. base | i = 1 ↦ j. loop j ]

abbrev onLoop : Path {0} S¹ base base
onLoop = λ i. double (loop i)

data ∥◌∥ (A : Type 0) : Type 0 where
  inc    : A → ∥ A ∥
  squash : (x y : ∥ A ∥) → (i : 𝕀) → ∥ A ∥ [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev idT : (A : Type 0) → ∥ A ∥ → ∥ A ∥
idT A (inc a) = inc a
idT A (squash x y i) = squash (idT A x) (idT A y) i

abbrev rec : (A P : Type 0) → ((u v : P) → Path {0} P u v) → (A → P) → ∥ A ∥ → P
rec A P prop f (inc a) = f a
rec A P prop f (squash x y i) = prop (rec A P prop f x) (rec A P prop f y) i

-- recursion on a later argument, the circle's argument kept as matched
abbrev halve : S¹ → ℕ → ℕ
halve base zero = zero
halve base (suc n) = halve base n
halve (loop i) zero = zero
halve (loop i) (suc n) = halve (loop i) n

-- a two-dimensional constructor by clauses (the torus's surface sent to the circle's loop)
data T² : Type 0 where
  pt : T²
  p : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  q : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]

abbrev proj₁ : T² → S¹
proj₁ pt = base
proj₁ (p i) = loop i
proj₁ (q _) = base
proj₁ (surf i j) = loop i
