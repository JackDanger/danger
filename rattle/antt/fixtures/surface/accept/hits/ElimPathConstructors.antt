-- expect: accept
-- nf: onLoop
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`refl'` writes its motive, `as (λ x. Path {0} S¹ x x)`: an `elim` on a variable in scope
-- does not refine its goal: matches §12.3.)
-- Eliminating higher inductive types with `elim` (spec s4 §4.10; docs/kernel/eliminators.md): a
-- path constructor's case binds its dimensions after its fields, `loop i ↦ e`, and is a cube over
-- them — the kernel's method is typed by the extension type whose faces are the boundary's own
-- eliminations, so `e` at `i = 0` must BE the `base` case's value by computation (checked on
-- the abstraction: ElimBoundaryMismatch in reject/). Recursive fields of a path constructor take
-- hypothesis names like any other (`squash (x → hx) (y → hy) i`); a 2-dimensional constructor
-- binds two (`surf i j`); `_` is allowed for a dimension. `onLoop` pins that the torus's
-- projection sends its `p` line to the circle's loop, by computation.
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev double : S¹ → S¹
double = elim [ base ↦ base | loop i ↦ hcom 0 1 (loop i) [ i = 0 ↦ j. base | i = 1 ↦ j. loop j ] ]

data T² : Type 0 where
  pt : T²
  p : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  q : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]

abbrev proj₁ : T² → S¹
proj₁ = elim [ pt ↦ base | p i ↦ loop i | q _ ↦ base | surf i j ↦ loop i ]

abbrev onLoop : Path {0} S¹ base base
onLoop = λ i. proj₁ (p i)

data ∥◌∥ (A : Type 0) : Type 0 where
  inc    : A → ∥ A ∥
  squash : (x y : ∥ A ∥) → (i : 𝕀) → ∥ A ∥ [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev rec : (A P : Type 0) → ((u v : P) → Path {0} P u v) → (A → P) → ∥ A ∥ → P
rec A P prop f = elim [ inc a ↦ f a | squash (x → hx) (y → hy) i ↦ prop hx hy i ]

-- a local `elim` whose goal mentions the scrutinee: the motive abstracts it, so the `loop` case
-- is checked at `Path S¹ (loop i) (loop i)`
abbrev refl' : (s : S¹) → Path {0} S¹ s s
refl' s = elim s as (λ x. Path {0} S¹ x x) [ base ↦ λ _. base | loop i ↦ λ _. loop i ]
