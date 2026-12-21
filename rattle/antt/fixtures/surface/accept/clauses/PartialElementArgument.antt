-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A PARTIAL-ELEMENT argument `[ i = 0 ] → ℕ` is a pretype, so at a split it is pinned like a
-- cubical subtype or a cofibration (matches §15.2: whatever the kernel's sort
-- judgment calls a pretype): kept outside the motive, before or after the matched argument, and
-- repeated as it is by a recursive call.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev k : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ
k i u = zero

abbrev g : (t : ℕ) (i : 𝕀) (u : [ i = 0 ] → ℕ) → ℕ
g zero i u = k i u
g (suc n) i u = suc (g n i u)

abbrev h : (i : 𝕀) (u : [ i = 0 ] → ℕ) (t : ℕ) → ℕ
h i u zero = zero
h i u (suc n) = suc (h i u n)

abbrev «use» : ℕ
«use» = g (suc (suc zero)) 0 ([ 0 = 0 ↦ zero ])
