-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The cap type of a box is read under the face of each side.

data B : Type 0 where
  tt : B
  ff : B

U : Type 0
U = {}

symbol υa

axiom A : Type 0

axiom a : A

axiom f : (i : 𝕀) → A

axiom P : A → Type 0

axiom Q : (x : A) → P x → Type 0

axiom F : (i j : 𝕀) → Type 0

axiom G : (i j k : 𝕀) → Sub (Type 0) [k = 0 ↦ B]

axiom pa : P a

sealed c : Sub A [Υ υa ↦ a]

idP : (x : A) → P x → P x
idP = λ x y. y

an : (T : Type 0) → T → B
an = λ T x. tt

axiom h : (i : 𝕀) → B

axiom e : Equiv {0} U B

T : 𝕀 → Type 0
T = λ (i : 𝕀). V i U B (the (Equiv {0} U B) e)

t : (i : 𝕀) (x y : U) (w : T i) → B
t = λ (i : 𝕀) x y w. an (hcom 0 1 (Type 0) [i = 0 ↦ z. U] (T i)) (box 0 1 (T i) [i = 0 ↦ (z. U) x] w)
