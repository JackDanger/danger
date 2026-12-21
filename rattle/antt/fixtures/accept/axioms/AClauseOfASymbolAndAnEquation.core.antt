-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A clause of a symbol and an equation opens a sealed constant in a term that does not name the dimension.

axiom A : Type 0

axiom a : A

axiom s : A → A

axiom P : A → Type 0

ida : A → A
ida = λ x. x

symbol υa

sealed c : Sub A [Υ υa ↦ a]

U : Type 0
U = {}

t : (i : 𝕀) → P (s c) → U
t = λ (i : 𝕀) x. let y : P (s (ida c)) = x in let z : [i = 0 ∧ Υ υa] → P (s a) = λ [i = 0 ∧ Υ υa]. x in record {}
