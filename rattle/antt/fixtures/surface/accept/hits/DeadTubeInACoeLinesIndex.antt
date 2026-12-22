-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An index in the line of an `fcoe` in a face is an ordinary term too, and is elaborated under the face: its tube on i = 0, inside the
-- face i = 1, is a dead position. Nothing of the tube's body is elaborated, the kernel is handed `[]` in its place, and a note at the
-- body says so (docs/kernel/cubical.md "Dead positions", "Surface text"). With `[ ]` written there: AnEmptySystemInACoeLinesIndex.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev ign : ℕ → ℕ → ℕ
ign a n = n

data E : ℕ → Type 0 where
  ept : (n : ℕ) → E n
  mv : (x y : ℕ) (p : (i : 𝕀) → ℕ [ i = 0 ↦ x | i = 1 ↦ y ]) (i : 𝕀) → E y
         [ i = 0 ↦ ept y | i = 1 ↦ fcoe 0 1 (z. E (ign (hcom 0 1 zero [ i = 0 ↦ w. zero ]) (p z))) (ept x) ]
