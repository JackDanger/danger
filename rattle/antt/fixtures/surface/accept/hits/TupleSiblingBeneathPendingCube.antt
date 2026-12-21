-- expect: accept
-- nf: t1
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- SiblingFieldBeneathPendingCube's shape with the later sibling field a TUPLE pattern: under `ls (merid (suc m) k) (c ,
-- d) i` the untupling of the sibling `Sg` field beneath merid's pending cube re-binds the ℕ
-- split's hypothesis, whose type names the Susp split's earlier methods through merid's faces.
-- The oracle keeps those as `m v̄` over the live variables their types are typed under, so the
-- untupling's restated Π meets them at the tuple of the components; as bare variables the kernel
-- refused that Π ("`mnorth` has type `Path J (mqs north b) …` but is expected to have type `…
-- (mqs north record {0 = b₀; 1 = b₁}) …`"). The constructor
-- split on a sibling field in the same place still meets matches §11.5's one-term-per-face limit.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data J : Type 0 where
  ja jb : J
abbrev Sg : Type 0
Sg = (u : Susp ℕ) × Susp ℕ
data QS : Type 0 where
  qs : Susp ℕ → Sg → QS
  ls : (a : Susp ℕ) (b : Sg) (i : 𝕀) → QS [ i = 0 ↦ qs a b | i = 1 ↦ qs a b ]

abbrev f : QS → J
f (qs x y) = ja
f (ls north b i) = ja
f (ls south b i) = ja
f (ls (merid zero k) b i) = ja
f (ls (merid (suc m) k) (c , d) i) = ja

abbrev t1 : J
t1 = f (ls (merid (suc zero) 0) (north , south) 0)
abbrev t2 : (k i : 𝕀) → J
t2 k i = f (ls (merid (suc (suc zero)) k) (north , merid zero i) i)
