-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The eliminator's type is checked when the declaration is installed. It reads "an `fhcom` face as `com` in the motive along
-- its filler" (docs/kernel/hits.md, "This stage"), the motive at the indices of the composition's type, in order and without
-- the parameters. T has one of each; U has two indices of two types.

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Unit : Type 0 where
  tt : Unit

data T (A : Type 0) : ℕ → Type 0 where
  pt : T A zero
  cell : (i : 𝕀) → T A zero [i = 0 ↦ hcom 0 1 (T A zero) [] pt | i = 1 ↦ pt]

data U : ℕ → Unit → Type 0 where
  pu : U zero tt
  cu : (i : 𝕀) → U zero tt [i = 0 ↦ hcom 0 1 (U zero tt) [] pu | i = 1 ↦ pu]

end : (A : Type 0) → Path (T A zero) (cell A 1) pt
end = λ A. ⟨_⟩ pt
