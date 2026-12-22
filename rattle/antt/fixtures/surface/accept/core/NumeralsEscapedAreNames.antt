-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Escaped, what is read bare as a numeral is a name, wherever a name stands (docs/elaborator/s2 §2.1).
-- The bare spelling stays the number.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev «0x2» : ℕ
«0x2» = 5

abbrev apart : Id (ℕ × ℕ) («0x2», 0x2) (5, 2)
apart = refl

data «0b6a» {«1_0»} («0o9» : Type «1_0») : Type «1_0» where
  «0x» : «0b6a» «0o9»
  «0X1» : {«0b» : ℕ} → Id ℕ «0b» «0b» → «0o9» → «0b6a» «0o9»

abbrev «1_» : «0b6a» ℕ → ℕ
«1_» «0x» = zero
«1_» («0b6a».«0X1» {«0b» = «0b1»} _ «0xg») = «0b1»

abbrev computes : (e : Id ℕ 3 3) → Id ℕ («1_» («0X1» {«0b» = 3} e zero)) 3
computes e = refl

record R : Type 0 where
  «0x1» : ℕ
  «0x0» : Id ℕ «0x1» «0x1»

abbrev r : R
r = record { «0x1» = 7; «0x0» = refl }

abbrev field : Id ℕ r.«0x1» (R.«0x1» r)
field = refl

abbrev under : (ℕ × ℕ) → ℕ
under = λ «0x0». «0x0».0x1
