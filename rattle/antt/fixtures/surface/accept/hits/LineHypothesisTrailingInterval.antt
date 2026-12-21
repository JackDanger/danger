-- expect: accept
-- nf: test
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A structural call beneath a path-constructor pattern in a function with an INTERVAL among its
-- arguments (`pI : S¹ → C → 𝕀 → ℕ`, clause `pI (loop k) (node c) i = pI (loop k) c i`; `eI`
-- has it first, before the higher-inductive argument). The hypothesis for `c` is bound while
-- `loop`'s cube is pending and is re-presented as a point (matches §14,
-- `represent_lines`): a definition `λ δ̄. …` over the split's context, here including the
-- dimension `i` — which must be bound by λ𝕀, not λ (guards against the kernel's refusal of the
-- definition: "binds a Term variable but its type's domain 𝕀 wants a Interval binder"). `sq`
-- has the interval between two term arguments and the call beneath two path-constructor
-- patterns (two pending cubes); `test` sums a few values.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data C : Type 0 where
  pt : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]

abbrev pI : S¹ → C → 𝕀 → ℕ
pI base (pt n) i = suc n
pI base (node c) i = pI base c i
pI base (seg n j) i = suc n
pI (loop k) (pt n) i = suc n
pI (loop k) (node c) i = pI (loop k) c i
pI (loop k) (seg n j) i = suc n

abbrev eI : 𝕀 → S¹ → C → ℕ
eI i base (pt n) = suc n
eI i base (node c) = eI i base c
eI i base (seg n j) = suc n
eI i (loop k) (pt n) = suc n
eI i (loop k) (node c) = eI i (loop k) c
eI i (loop k) (seg n j) = suc n

abbrev sq : S¹ → S¹ → C → 𝕀 → ℕ → ℕ
sq base base (pt n) i m = add n m
sq base base (node c) i m = sq base base c i m
sq base base (seg n j) i m = add n m
sq base (loop l) (pt n) i m = add n m
sq base (loop l) (node c) i m = sq base (loop l) c i m
sq base (loop l) (seg n j) i m = add n m
sq (loop k) base (pt n) i m = add n m
sq (loop k) base (node c) i m = sq (loop k) base c i m
sq (loop k) base (seg n j) i m = add n m
sq (loop k) (loop l) (pt n) i m = add n m
sq (loop k) (loop l) (node c) i m = sq (loop k) (loop l) c i m
sq (loop k) (loop l) (seg n j) i m = add n m

abbrev test : ℕ
test = add (pI (loop 0) (node (node (pt (suc zero)))) 1) (add (eI 1 (loop 0) (node (pt zero))) (sq (loop 1) (loop 0) (node (pt (suc zero))) 0 (suc zero)))
