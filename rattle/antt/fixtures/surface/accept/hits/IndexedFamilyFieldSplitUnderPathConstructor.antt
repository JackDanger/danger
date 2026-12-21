-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- An INDEXED higher inductive family's own path constructor, matched by clauses. In the case of `ibp m b i` the equation `suc m ≗ n` solves an argument
-- that stands before the cube, so the cube goes behind it (matches §14.2). With a written motive: IndexedFamilyFieldSplitUnderPathConstructorTwin.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data IB : ℕ → Type 0 where
  ibz : IB zero
  ibs : (n : ℕ) (b : Bool) → IB (suc n)
  ibp : (n : ℕ) (b : Bool) (i : 𝕀) → IB (suc n) [ i = 0 ↦ ibs n b | i = 1 ↦ ibs n b ]
data IS : ℕ → Type 0 where
  isz : IS zero
  iss : (n : ℕ) → IS n → IS (suc n)
  isp : (n : ℕ) (x : IS n) (i : 𝕀) → IS (suc n) [ i = 0 ↦ iss n x | i = 1 ↦ iss n x ]
data IZ : ℕ → Type 0 where
  iz izz : IZ zero
  ip : (i : 𝕀) → IZ zero [ i = 0 ↦ iz | i = 1 ↦ izz ]
  isu : (n : ℕ) → IZ n → IZ (suc n)
data E : ℕ → Type 0 where
-- the field split beneath ibp's cube
abbrev w1 : (n : ℕ) → IB n → S¹
w1 n ibz = base
w1 n (ibs m b) = base
w1 n (ibp m true i) = loop i
w1 n (ibp m false i) = base
-- the index in the body
abbrev w2 : (n : ℕ) → IB n → ℕ
w2 n ibz = n
w2 n (ibs m b) = n
w2 n (ibp m true i) = n
w2 n (ibp m false i) = n
-- a later argument typed by the index
abbrev w3 : (n : ℕ) → IB n → Fin n → S¹
w3 n ibz y = base
w3 n (ibs m b) y = base
w3 n (ibp m true i) y = loop i
w3 n (ibp m false i) y = base
-- the index implicit
abbrev v3 : {n : ℕ} → IB n → S¹
v3 ibz = base
v3 (ibs m b) = base
v3 (ibp m true i) = loop i
v3 (ibp m false i) = base
-- an earlier Vec over the same index, matched after the family
abbrev v4 : (n : ℕ) → IB n → Vec Bool n → S¹
v4 n ibz vnil = base
v4 n (ibs m b) (vcons c v) = base
v4 n (ibp m true i) (vcons c v) = loop i
v4 n (ibp m false i) (vcons c v) = base
-- nested in a suspension's field: two cubes
abbrev v1 : (n : ℕ) → Susp (IB n) → S¹
v1 n north = base
v1 n south = base
v1 n (merid ibz j) = base
v1 n (merid (ibs m b) j) = base
v1 n (merid (ibp m true i) j) = base
v1 n (merid (ibp m false i) j) = base
-- a recursive call on isp's own recursive field
abbrev w5 : (n : ℕ) → IS n → ℕ
w5 n isz = zero
w5 n (iss m x) = suc (w5 m x)
w5 n (isp m x i) = suc (w5 m x)
-- a field-free path constructor at index zero
abbrev w7 : (n : ℕ) → IZ n → J
w7 n iz = ja
w7 n izz = jb
w7 n (ip i) = jp i
w7 n (isu m z) = ja
-- an empty later argument
abbrev w6 : (n : ℕ) → IB n → E n → J
w6 n ibz e = ja
w6 n (ibs m b) e = jb
w6 n (ibp m b i) e = elim e [ ]
abbrev code : S¹ → ℕ
code base = zero
code (loop i) = zero
abbrev probe : ℕ
probe = suc (code (w1 (suc zero) (ibp zero false 0)))
on_the_path : (i : 𝕀) → Id S¹ (w1 (suc zero) (ibp zero true i)) (loop i)
on_the_path i = refl
-- a refuted path constructor, at a fixed index
data Bag : ℕ → Type 0 where
  none : Bag zero
  put : (n : ℕ) → Bool → Bag n → Bag (suc n)
  swap : (n : ℕ) (x y : Bool) (t : Bag n) (i : 𝕀) → Bag (suc (suc n)) [ i = 0 ↦ put (suc n) x (put n y t) | i = 1 ↦ put (suc n) y (put n x t) ]
abbrev only : Bag (suc zero) → Bool
only (put n x t) = x
-- the neighbor's equation takes another step
data X : Bool → Type 0 where
  xa : (c : Bool) → X c
  xp : (i : 𝕀) → X true [ i = 0 ↦ xa true | i = 1 ↦ xa true ]
abbrev unlike : X true → S¹
unlike (xa c) = base
unlike (xp i) = loop i
-- the same step: the equation stays inside the cube, and a composition gets no tube from it
record ⊤ : Type 0 where
data U : ⊤ → Type 0 where
  ua : U (record {})
  up : (i : 𝕀) → U (record {}) [ i = 0 ↦ ua | i = 1 ↦ ua ]
abbrev alike : U (record {}) → S¹
alike ua = base
alike (up i) = loop i
at_a_composition : (i : 𝕀) → Id S¹ (alike (hcom 0 1 (up i) [ ])) (hcom 0 1 (loop i) [ ])
at_a_composition i = refl
