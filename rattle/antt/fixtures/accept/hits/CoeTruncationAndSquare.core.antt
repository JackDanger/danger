-- expect: accept
-- nf: tmove
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The correction of fixtures/accept/hits/CoeSuspension.core.antt where it cannot be optimized away
-- (docs/kernel/kan-data.md "Coercion"; Cavallo–Harper, CHTT Part IV §6.3: the faces "may not commute
-- with coercion on the nose"): the propositional truncation's `squash x y i` has RECURSIVE
-- variables as faces, so along `z. Trunc (F z)` the tubes are `z. coe z 1 (coe 0 z x)` — two
-- coercions that no rule composes (no regularity) — around the rebuilt `squash (coe x) (coe y) i`;
-- the nf pins exactly that. Restricting after building: at i = 0 it IS `coe 0 1 x` (the tube's
-- far end), at r = s it is the constructor. Then a two-dimensional constructor in a parameterized
-- declaration (`sq`, whose faces are an earlier path constructor and points at a field): its
-- coercion's `i`-tubes are themselves corrected composites of `seg`, its `j`-tubes and corner the
-- rebuilt points — each checked by restriction, incl. the corner under a conjunction. Last, coe
-- THROUGH a composite at the truncation goes componentwise (Fig. 8's fhcom rule, Lemma 6.7): under
-- i = 1 it is coe of that tube's end.

data Trunc (A : Type 0) : Type 0 where
  inc    : A → Trunc A
  squash : (x : Trunc A) → (y : Trunc A) → (i : 𝕀) → Trunc A [i = 0 ↦ x | i = 1 ↦ y]

data Cyl (A : Type 0) : Type 0 where
  inl : A → Cyl A
  inr : A → Cyl A
  seg : (a : A) → (j : 𝕀) → Cyl A [j = 0 ↦ inl a | j = 1 ↦ inr a]
  sq  : (a : A) → (i j : 𝕀) → Cyl A [i = 0 ↦ seg A a j | i = 1 ↦ seg A a j | j = 0 ↦ inl a | j = 1 ↦ inr a]

tmove : (F : 𝕀 → Type 0) (x y : Trunc (F 0)) (i : 𝕀) → Trunc (F 1)
tmove = λ F x y (i : 𝕀). coe 0 1 (z. Trunc (F z)) (squash (F 0) x y i)

tmove0 : (F : 𝕀 → Type 0) (x y : Trunc (F 0)) (i : 𝕀) (u : Trunc (F 1)) → Path (Trunc (F 1)) (tmove F x y i) u
       → [i = 0] → Path (Trunc (F 1)) (coe 0 1 (z. Trunc (F z)) x) u
tmove0 = λ F x y (i : 𝕀) u α. λ [i = 0]. α
tmove1 : (F : 𝕀 → Type 0) (x y : Trunc (F 0)) (i : 𝕀) (u : Trunc (F 1)) → Path (Trunc (F 1)) (tmove F x y i) u
       → [i = 1] → Path (Trunc (F 1)) (coe 0 1 (z. Trunc (F z)) y) u
tmove1 = λ F x y (i : 𝕀) u α. λ [i = 1]. α

-- backward, and between variables
tback : (F : 𝕀 → Type 0) (r s : 𝕀) (x y : Trunc (F r)) (i : 𝕀) → Trunc (F s)
tback = λ F (r s : 𝕀) x y (i : 𝕀). coe r s (z. Trunc (F z)) (squash (F r) x y i)
tbackDiag : (F : 𝕀 → Type 0) (r s : 𝕀) (x y : Trunc (F r)) (i : 𝕀) (u : Trunc (F s)) → Path (Trunc (F s)) (tback F r s x y i) u
          → [r = s] → Path (Trunc (F r)) (squash (F r) x y i) u
tbackDiag = λ F (r s : 𝕀) x y (i : 𝕀) u α. λ [r = s]. α

cmove : (F : 𝕀 → Type 0) (a : F 0) (i j : 𝕀) → Cyl (F 1)
cmove = λ F a (i j : 𝕀). coe 0 1 (z. Cyl (F z)) (sq (F 0) a i j)
cmove-i0 : (F : 𝕀 → Type 0) (a : F 0) (i j : 𝕀) (u : Cyl (F 1)) → Path (Cyl (F 1)) (cmove F a i j) u
         → [i = 0] → Path (Cyl (F 1)) (coe 0 1 (z. Cyl (F z)) (seg (F 0) a j)) u
cmove-i0 = λ F a (i j : 𝕀) u α. λ [i = 0]. α
cmove-j1 : (F : 𝕀 → Type 0) (a : F 0) (i j : 𝕀) (u : Cyl (F 1)) → Path (Cyl (F 1)) (cmove F a i j) u
         → [j = 1] → Path (Cyl (F 1)) (inr (coe 0 1 (z. F z) a)) u
cmove-j1 = λ F a (i j : 𝕀) u α. λ [j = 1]. α
cmove-corner : (F : 𝕀 → Type 0) (a : F 0) (i j : 𝕀) (u : Cyl (F 1)) → Path (Cyl (F 1)) (cmove F a i j) u
         → [(i = 1) ∧ (j = 0)] → Path (Cyl (F 1)) (inl (coe 0 1 (z. F z) a)) u
cmove-corner = λ F a (i j : 𝕀) u α. λ [(i = 1) ∧ (j = 0)]. α

-- coe through a composite at the truncation
thru : (F : 𝕀 → Type 0) (x y : Trunc (F 0)) (i : 𝕀) → Trunc (F 1)
thru = λ F x y (i : 𝕀). coe 0 1 (z. Trunc (F z)) (hcom 0 1 (Trunc (F 0)) [i = 0 ↦ k. x | i = 1 ↦ k. squash (F 0) x y k] x)
thru1 : (F : 𝕀 → Type 0) (x y : Trunc (F 0)) (i : 𝕀) (u : Trunc (F 1)) → Path (Trunc (F 1)) (thru F x y i) u
      → [i = 1] → Path (Trunc (F 1)) (coe 0 1 (z. Trunc (F z)) y) u
thru1 = λ F x y (i : 𝕀) u α. λ [i = 1]. α
