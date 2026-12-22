-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A path constructor with thirteen fields, the type of each mentioning the one before it twice, is
-- given thirteen arguments wrapped in systems. The declaration
-- installs all the same
-- (docs/kernel/hits.md, "External arguments are bound").
-- (The derivation binds no argument of an earlier path constructor: its method takes each as it is given.)
data K (A : Type 0) : Type 0 where
  pt : A → K A
  ln : (x0 : A) → (x1 : Path (A) x0 x0) → (x2 : Path (Path (A) x0 x0) x1 x1) → (x3 : Path (Path (Path (A) x0 x0) x1 x1) x2 x2) → (x4 : Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) → (x5 : Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) → (x6 : Path (Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) x5 x5) → (x7 : Path (Path (Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) x5 x5) x6 x6) → (x8 : Path (Path (Path (Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) x5 x5) x6 x6) x7 x7) → (x9 : Path (Path (Path (Path (Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) x5 x5) x6 x6) x7 x7) x8 x8) → (x10 : Path (Path (Path (Path (Path (Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) x5 x5) x6 x6) x7 x7) x8 x8) x9 x9) → (x11 : Path (Path (Path (Path (Path (Path (Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) x5 x5) x6 x6) x7 x7) x8 x8) x9 x9) x10 x10) → (x12 : Path (Path (Path (Path (Path (Path (Path (Path (Path (Path (Path (Path (A) x0 x0) x1 x1) x2 x2) x3 x3) x4 x4) x5 x5) x6 x6) x7 x7) x8 x8) x9 x9) x10 x10) x11 x11) → (x : 𝕀) → K A [x = 0 ↦ pt x0 | x = 1 ↦ pt x0]
  sq : (a : A) → (x y : 𝕀) → K A
         [ x = 0 ↦ pt a
         | x = 1 ↦ pt a
         | y = 0 ↦ ln A [⊤ ↦ a] [⊤ ↦ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] x
         | y = 1 ↦ ln A [⊤ ↦ a] [⊤ ↦ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] [⊤ ↦ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ a] x ]
