-- expect: accept
-- nf: diagonal
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The torus in the surface language (Cavallo–Harper, CHTT IV §7.2; docs/kernel/extension-types.md
-- §7; docs/elaborator/s4 §4.9): a constructor may take several dimensions after its fields, and a
-- face of its boundary may apply an EARLIER PATH constructor at dimension terms — here `q j` and
-- `p i` — which the elaborator hands to the kernel as that constructor's constant applied to the
-- declaration's parameters, its fields and those dimensions. The faces must agree where two hold
-- (at the corner i = 0 ∧ j = 0 both are pt, by a path constructor computing to its face at its
-- endpoint) — the kernel's premise on the signature. In a term, `surf i j` is the square; against
-- the square's extension type one λ binds both dimensions; applied at both dimensions at once a
-- variable of that type computes to its faces.
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data T² : Type 0 where
  pt : T²
  p : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  q : (j : 𝕀) → T² [ j = 0 ↦ pt | j = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]

-- the square's own extension type, and surf as its element (both spellings of the λ)
abbrev SurfT : Type 0
SurfT = (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]

abbrev surfE : SurfT
surfE = λ i j. surf i j

abbrev surfE' : SurfT
surfE' i j = surf i j

-- the faces and a corner, by computation on the constructor …
abbrev face-i0 : (j : 𝕀) → Path {0} T² (surf 0 j) (q j)
face-i0 j = λ _. q j

abbrev face-j1 : (i : 𝕀) → Path {0} T² (surf i 1) (p i)
face-j1 i = λ _. p i

abbrev corner : Path {0} T² (surf 0 1) pt
corner = λ _. pt

-- … and on a VARIABLE of the square's type, through the boundary its application carries
abbrev varFace : (s : SurfT) (j : 𝕀) → Path {0} T² (s 1 j) (q j)
varFace s j = λ _. q j

abbrev varCornerLater : (s : SurfT) (i j : 𝕀) → [ i = 0 ] → [ j = 1 ] → Path {0} T² (s i j) pt
varCornerLater s i j = λ _. pt

-- the diagonal of the square is a loop at pt (nothing is prescribed there: surf k k is a value)
abbrev diagonal : Path {0} T² pt pt
diagonal = λ k. surf k k

-- the square as an element of the NESTED path type too (a different type; the same two λs)
abbrev surfP : (i : 𝕀) → (Path {0} T² (p i) (p i)) [ i = 0 ↦ λ j. q j | i = 1 ↦ λ j. q j ]
surfP = λ i j. surf i j
