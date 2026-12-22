-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An implicit line of types `{L : (i : 𝕀) → Type ℓ [ ]}` is never solved by a line of pretypes
-- (docs/elaborator/s5-metavariables.md §5.9, the sort step). Here `L i` would be the cubical subtype `ℕ [ i = 0 ↦ zero ]`.
-- That candidate is refused and `L` stays open, so the mode switch goes on to its coercion, a subtype where its base is
-- expected: `L i` is `ℕ` and the body is `out_s (s i)`. The same over two dimensions (`t2`).
-- Guards against both ending in "unsolved".
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev p {ℓ} : {L : (i : 𝕀) → Type ℓ [ ]} → ((i : 𝕀) → L i) → ℕ
p x = zero
abbrev t : (s : (i : 𝕀) → (ℕ [ i = 0 ↦ zero ])) → ℕ
t s = p (λ i. s i)
abbrev p2 {ℓ} : {L : (i j : 𝕀) → Type ℓ [ ]} → ((i j : 𝕀) → L i j) → ℕ
p2 x = zero
abbrev t2 : (s : (i j : 𝕀) → (ℕ [ i = 0 ↦ zero ])) → ℕ
t2 s = p2 (λ i j. s i j)
