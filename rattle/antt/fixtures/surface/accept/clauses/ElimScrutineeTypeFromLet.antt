-- expect: accept
-- nf: annotated
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The accepted twins of reject/clauses/ElimScrutineeTypeUndetermined.antt: an `elim` on a
-- `let`-bound (or directly written) application whose implicit index is determined — written,
-- or read off the `let`'s annotation — splits as usual, its one case binding the field.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data AtN : ℕ → Type 0 where
  hereN : (v : ℕ) → AtN v

abbrev mkN : {v : ℕ} → AtN v
mkN {v} = hereN v

abbrev given : ℕ
given = let a = mkN {v = suc zero} in elim a [ hereN v ↦ v ]

abbrev annotated : ℕ
annotated = let a : AtN (suc zero) = mkN in elim a [ hereN v ↦ v ]

abbrev direct : ℕ
direct = elim (mkN {v = zero}) [ hereN v ↦ suc v ]
