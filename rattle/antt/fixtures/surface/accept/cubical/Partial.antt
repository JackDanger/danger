-- expect: accept
-- nf: atZero
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Partial elements and cubical subtypes (s4 §4.3, §4.5, §4.8): a system checked against
-- `[φ] → A` is a partial element, each face elaborated under its own cofibration; applying it
-- where the context entails φ inserts the proof; a term checked against `A [φ ↦ u]` is wrapped
-- in the kernel's in_s (the boundary is the kernel's check) and unwrapped by out_s on use. The
-- subtype under an interval binder is written parenthesized, `(i : 𝕀) → (A [ φ ↦ u ])`:
-- without the parentheses it would be the extension type (s4 §4.3; s9 D24).
data Bool : Type 0 where
  true false : Bool

abbrev ends : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
ends i = [ i = 0 ↦ true | i = 1 ↦ false ]

abbrev atZero : Bool
atZero = ends 0

abbrev pinned : (i : 𝕀) → (Bool [ i = 0 ↦ true ])
pinned i = true

abbrev read : (i : 𝕀) → Bool
read i = pinned i
