-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- As `DeadTubeInACoeLinesIndex`, with the dead tube's body written `[ ]`, which is what stands for any text there: no note is given.
-- The line's start is computed under the face, where the index has a value.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pl : ℕ → ℕ → ℕ
pl zero n = n
pl (suc m) n = suc (pl m n)

data E : ℕ → Type 0 where
  ept : (n : ℕ) → E n
  mv : (x y : ℕ) (p : (i : 𝕀) → ℕ [ i = 0 ↦ x | i = 1 ↦ y ]) (i : 𝕀) → E y
         [ i = 0 ↦ ept y | i = 1 ↦ fcoe 0 1 (z. E (pl (hcom 0 1 zero [ i = 0 ↦ w. [ ] ]) (p z))) (ept x) ]
