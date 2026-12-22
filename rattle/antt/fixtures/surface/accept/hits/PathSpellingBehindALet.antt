-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A definition that spells a path type may reach the extension type behind a `let`
-- (docs/elaborator/s4 §4.9, as built: the head definition's body is δβζ-unfolded on terms). The
-- `let` may be unused, may name the family, or may name an endpoint: what is read is the body
-- with the `let` unfolded. Each constructor below is a path constructor: it is matched with a
-- dimension, and its ends are the points written. In the second half the `let` is met while
-- arguments are still waiting (under applications; between two λ), or swaps the endpoints' names;
-- there each `w…` holds the constructor as declared against the kernel's own unfolding of the type as
-- written, and `runs` takes only a line from `u1` to `u0`, so that each use of it holds both ends.
abbrev Idle : (A : Type 0) → A → A → Type 0
Idle A a b = let q : Type 1 = Type 0 in (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fam : (A : Type 0) → A → A → Type 0
Fam A a b = let F : Type 0 = A in (i : 𝕀) → F [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev End : (A : Type 0) → A → A → Type 0
End A a b = let e : A = b in (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ e ]

-- behind a second definition too
abbrev Twice : (A : Type 0) → A → A → Type 0
Twice A a b = let q : Type 1 = Type 0 in Idle A a b

data S : Type 0 where
  base : S
  loop : Idle S base base

data T : Type 0 where
  t0 t1 : T
  tf : Fam T t0 t1
  te : End T t1 t0
  tt : Twice T t0 t0

abbrev turn : S → S
turn base = base
turn (loop i) = loop i

abbrev flip : T → T
flip t0 = t1
flip t1 = t0
flip (tf i) = te i
flip (te i) = tf i
flip (tt i) = t1

-- the `let` under the applications, its function's endpoints the other way round
abbrev Under : (A : Type 0) → A → A → Type 0
Under A a b = (let f : (X : Type 0) → X → X → Type 0 = λ X x y. (i : 𝕀) → X [ i = 0 ↦ x | i = 1 ↦ y ] in f) A b a

-- the `let` between two λ, with one argument still to come
abbrev Mid : (A : Type 0) → A → A → Type 0
Mid = λ A a. let e : A = a in λ b. (i : 𝕀) → A [ i = 0 ↦ b | i = 1 ↦ e ]

-- three that swap the two endpoints' names
abbrev Swap : (A : Type 0) → A → A → Type 0
Swap A a b = let t : A = a in let a : A = b in let b : A = t in (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data U : Type 0 where
  u0 u1 : U
  cu : Under U u0 u1
  cm : Mid U u0 u1
  cs : Swap U u0 u1

abbrev wu : Under U u0 u1
wu = λ i. cu i

abbrev wm : Mid U u0 u1
wm = λ i. cm i

abbrev ws : Swap U u0 u1
ws = λ i. cs i

-- all three run from u1 to u0
abbrev runs : (c : (i : 𝕀) → U [ i = 0 ↦ u1 | i = 1 ↦ u0 ]) → U
runs c = c 0

abbrev ru : U
ru = runs (λ i. cu i)

abbrev rm : U
rm = runs (λ i. cm i)

abbrev rs : U
rs = runs (λ i. cs i)
