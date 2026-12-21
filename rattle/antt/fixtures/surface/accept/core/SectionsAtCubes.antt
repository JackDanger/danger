-- expect: accept
-- nf: corners
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Sections whose places fall at an n-ary extension type of the operator (docs/elaborator/s4 §4.5
-- "an operator section" (1)): the n places there — written dimensions or open — are ONE application
-- at all n dimensions (docs/kernel/extension-types.md §2), an open one taking the dimension the
-- type checked against binds, else a fresh binder of the λ. The squares here depend on one of
-- their two dimensions, so which dimension lands where shows in the normal form: `(b ⊞◌⊞◌)` at
-- 1, 0 is the i = 1 face of an i-dependent square, `b`; at 0, 1 it is `a`.
data Seg : Type 0 where
  a b : Seg
  seg : (i : 𝕀) → Seg [ i = 0 ↦ a | i = 1 ↦ b ]

infix 5 ◌⊟◌ ◌⊞◌⊞◌ ◌⊠◌⊠◌
abbrev ◌⊟◌ : (i j : 𝕀) → Seg [ i = 0 ↦ a | i = 1 ↦ b ]
◌⊟◌ = λ i j. seg i

-- an open place followed by a written dimension in one group, and the other way round
abbrev col : (i : 𝕀) → Seg [ i = 0 ↦ a | i = 1 ↦ b ]
col = (◌⊟ 0)

abbrev row : (j : 𝕀) → Seg [ j = 0 ↦ a | j = 1 ↦ a ]
row = (0 ⊟◌)

abbrev ◌⊞◌⊞◌ : Seg → (i j : 𝕀) → Seg [ i = 0 ↦ a | i = 1 ↦ b ]
◌⊞◌⊞◌ = λ s i j. seg i

abbrev ◌⊠◌⊠◌ : Seg → (i j : 𝕀) → Seg [ j = 0 ↦ a | j = 1 ↦ b ]
◌⊠◌⊠◌ = λ s i j. seg j

-- two open places against the square itself: both dimensions from the type
abbrev sq : (i j : 𝕀) → Seg [ i = 0 ↦ a | i = 1 ↦ b ]
sq = (a ⊞◌⊞◌)

-- … and against two lines
abbrev lines : (i : 𝕀) → (j : 𝕀) → Seg
lines = (a ⊠◌⊠◌)

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

-- two fresh dimension binders under an unannotated let (their order), one written after two open
abbrev corners : List Seg
corners = (let s = (b ⊞◌⊞◌) in s 1 0) ∷ (let s = (b ⊞◌⊞◌) in s 0 1)
  ∷ (let s = (b ⊠◌⊠◌) in s 1 0) ∷ (let s = (b ⊠◌⊠◌) in s 0 1)
  ∷ (◌⊞◌⊞ 0) a 1 ∷ (◌⊠◌⊠ 1) a 0 ∷ col 1 ∷ row 1 ∷ sq 1 1 ∷ lines 0 1 ∷ []
