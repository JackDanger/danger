-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The nearby text that is well typed.

axiom A : Type 0

data D : Type 0 where
  c : A → D

t : (a : A) → (Q : D → Type 0) → (φ : 𝔽) → Q (hcom 0 1 D [φ ↦ i. c a] (c a)) → Q (c (hcom 0 1 A [φ ↦ i. a] a))
t = λ a Q (φ : 𝔽) y. y
