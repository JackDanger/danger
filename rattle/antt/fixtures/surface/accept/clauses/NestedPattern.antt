-- expect: accept
-- nf: d
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A nested pattern is a second split on the field (matches §4.5); under `suc (suc n)` the call
-- `deep (suc n)` is the OUTER split's hypothesis, read through the inner split's refinement of
-- its field (matches §11.8; surface-syntax §2.3's "one constructor deep per split").
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev deep : ℕ → ℕ
deep zero = zero
deep (suc zero) = suc zero
deep (suc (suc n)) = suc (deep (suc n))

abbrev d : ℕ
d = deep (suc (suc (suc zero)))
