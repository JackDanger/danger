-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two checkable arguments of one type that do not commute: `h (g a)` is `c`, and `g (h a)` would be `d`. Each
-- has to reach its own field (docs/kernel/hits.md, "External arguments are bound").
-- (The derivation binds no argument of an earlier path constructor: its method takes each as it is given.)
data K (A : Type 0) : Type 0 where
  pt : A → K A
  ln : (h g : A → A) → (a : A) → (x : 𝕀) → K A [x = 0 ↦ pt (h (g a)) | x = 1 ↦ pt a]
  sq : (c d a : A) → (x y : 𝕀) → K A
         [ x = 0 ↦ pt c
         | x = 1 ↦ pt a
         | y = 0 ↦ ln A [⊤ ↦ λ b. c] [⊤ ↦ λ b. d] a x
         | y = 1 ↦ ln A [⊤ ↦ λ b. c] [⊤ ↦ λ b. d] a x ]
