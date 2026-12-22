-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/cubical/LinesAreTheValuesOfAnImplicitFamilyAtAWrittenLevel.antt: the extension type with no
-- faces is a type, so `B n` is `(i : 𝕀) → ℕ [ ]`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev app0 : {B : ℕ → Type 0} → ((n : ℕ) → B n) → ℕ
app0 f = zero
abbrev t : ((n : ℕ) → (i : 𝕀) → ℕ [ ]) → ℕ
t f = app0 f
