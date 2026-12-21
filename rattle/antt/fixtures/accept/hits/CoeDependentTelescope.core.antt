-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A higher constructor over a DEPENDENT two-field telescope (`(a : A) (b : B a)`) with both fields
-- in its faces, coerced along a line on which A and B both move: the fields are coerced along the
-- telescope at the earlier field's FILLER (`b` along `z. M z (coe r z L a)` — docs/kernel/kan-data.md
-- "Coercion": "each field along its type at the filler of the earlier fields"; Cavallo–Harper,
-- CHTT Part IV Fig. 8's mcoe), and the face at stage z of the correction reads those fillers. Under
-- i = 0 the coercion is coe of `pair a b`, which is the explicitly coerced pair (`dmove0x` states
-- it with the dependent line written out); i = 1 and the diagonal likewise; `path2` swaps which
-- face uses the fields. All by restricting after building.

data DPair (A : Type 0) (B : A → Type 0) : Type 0 where
  pair : (a : A) → (b : B a) → DPair A B
  pt   : DPair A B
  path : (a : A) → (b : B a) → (i : 𝕀) → DPair A B [i = 0 ↦ pair a b | i = 1 ↦ pt]
  path2 : (a : A) → (b : B a) → (i : 𝕀) → DPair A B [i = 0 ↦ pt | i = 1 ↦ pair a b]

dmove : (L : 𝕀 → Type 0) (M : (z : 𝕀) → L z → Type 0) (r s : 𝕀) (a : L r) (b : M r a) (i : 𝕀) → DPair (L s) (M s)
dmove = λ L M (r s : 𝕀) a b (i : 𝕀). coe r s (z. DPair (L z) (M z)) (path (L r) (M r) a b i)

-- under i=0: coe of (pair a b)
dmove0 : (L : 𝕀 → Type 0) (M : (z : 𝕀) → L z → Type 0) (r s : 𝕀) (a : L r) (b : M r a) (i : 𝕀) (u : DPair (L s) (M s))
       → Path (DPair (L s) (M s)) (dmove L M r s a b i) u → [i = 0]
       → Path (DPair (L s) (M s)) (coe r s (z. DPair (L z) (M z)) (pair a b)) u
dmove0 = λ L M (r s : 𝕀) a b (i : 𝕀) u α. λ [i = 0]. α

-- and that is the explicit dependent coercion of the fields
dmove0x : (L : 𝕀 → Type 0) (M : (z : 𝕀) → L z → Type 0) (r s : 𝕀) (a : L r) (b : M r a) (i : 𝕀) (u : DPair (L s) (M s))
       → Path (DPair (L s) (M s)) (dmove L M r s a b i) u → [i = 0]
       → Path (DPair (L s) (M s)) (pair (coe r s (z. L z) a) (coe r s (z. M z (coe r z (z'. L z') a)) b)) u
dmove0x = λ L M (r s : 𝕀) a b (i : 𝕀) u α. λ [i = 0]. α

dmove1 : (L : 𝕀 → Type 0) (M : (z : 𝕀) → L z → Type 0) (r s : 𝕀) (a : L r) (b : M r a) (i : 𝕀) (u : DPair (L s) (M s))
       → Path (DPair (L s) (M s)) (dmove L M r s a b i) u → [i = 1]
       → Path (DPair (L s) (M s)) pt u
dmove1 = λ L M (r s : 𝕀) a b (i : 𝕀) u α. λ [i = 1]. α

dmoveD : (L : 𝕀 → Type 0) (M : (z : 𝕀) → L z → Type 0) (r s : 𝕀) (a : L r) (b : M r a) (i : 𝕀) (u : DPair (L s) (M s))
       → Path (DPair (L s) (M s)) (dmove L M r s a b i) u → [r = s]
       → Path (DPair (L r) (M r)) (path (L r) (M r) a b i) u
dmoveD = λ L M (r s : 𝕀) a b (i : 𝕀) u α. λ [r = s]. α

d2 : (L : 𝕀 → Type 0) (M : (z : 𝕀) → L z → Type 0) (r s : 𝕀) (a : L r) (b : M r a) (i : 𝕀) → DPair (L s) (M s)
d2 = λ L M (r s : 𝕀) a b (i : 𝕀). coe r s (z. DPair (L z) (M z)) (path2 (L r) (M r) a b i)
d2-1 : (L : 𝕀 → Type 0) (M : (z : 𝕀) → L z → Type 0) (r s : 𝕀) (a : L r) (b : M r a) (i : 𝕀) (u : DPair (L s) (M s))
       → Path (DPair (L s) (M s)) (d2 L M r s a b i) u → [i = 1]
       → Path (DPair (L s) (M s)) (pair (coe r s (z. L z) a) (coe r s (z. M z (coe r z (z'. L z') a)) b)) u
d2-1 = λ L M (r s : 𝕀) a b (i : 𝕀) u α. λ [i = 1]. α
