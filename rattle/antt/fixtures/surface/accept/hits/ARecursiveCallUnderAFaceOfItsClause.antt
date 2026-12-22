-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A recursive call in a path constructor's clause stands under a face of the clause's own dimension, in a tube or in a subtype's boundary.
data Tr (A : Type 0) : Type 0 where
  inc : A → Tr A
  sq : (x y : Tr A) (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev IsProp : Type 0 → Type 0
IsProp P = (x y : P) → (i : 𝕀) → P [ i = 0 ↦ x | i = 1 ↦ y ]

in-a-boundary : {A P : Type 0} → IsProp P → (A → P) → Tr A → P
in-a-boundary h f (inc a) = f a
in-a-boundary {P = P} h f (sq x y i) = let hh : P [ i = 0 ↦ in-a-boundary h f x | i = 1 ↦ in-a-boundary h f y ] = h (in-a-boundary h f x) (in-a-boundary h f y) i in hh

in-a-tube : {A P : Type 0} → IsProp P → (A → P) → Tr A → P
in-a-tube h f (inc a) = f a
in-a-tube h f (sq x y i) = hcom 0 1 (h (in-a-tube h f x) (in-a-tube h f y) i) [ i = 0 ↦ j. in-a-tube h f x | i = 1 ↦ j. in-a-tube h f y ]

data Seg : Type 0 where
  pt : Seg
  up : Seg → Seg
  seg : (x : Seg) (i : 𝕀) → Seg [ i = 0 ↦ up x | i = 1 ↦ up x ]

copy : Seg → Seg
copy pt = pt
copy (up x) = up (copy x)
copy (seg x i) = hcom 0 1 (seg (copy x) i) [ i = 0 ↦ j. up (copy x) | i = 1 ↦ j. up (copy x) ]

mutual
  data A : Type 0 where
    a0 : A
    ab : B → A
    pa : (b : B) (i : 𝕀) → A [ i = 0 ↦ ab b | i = 1 ↦ ab b ]

  data B : Type 0 where
    ba : A → B

mutual
  f : A → A
  f a0 = a0
  f (ab b) = ab (g b)
  f (pa b i) = hcom 0 1 (pa (g b) i) [ i = 0 ↦ j. ab (g b) | i = 1 ↦ j. ab (g b) ]

  g : B → B
  g (ba a) = ba (f a)

-- The call writes the path constructor, which on a face is the face's value.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Loops : Type 0 where
  base : Loops
  loop : ℕ → (i : 𝕀) → Loops [ i = 0 ↦ base | i = 1 ↦ base ]

on_a_face : Loops → Loops
on_a_face base = base
on_a_face (loop zero i) = base
on_a_face (loop (suc n) i) = hcom 0 1 (on_a_face (loop n i)) [ i = 0 ↦ j. on_a_face (loop n i) | i = 1 ↦ j. on_a_face (loop n j) ]

mod _ (k : 𝕀) where
  abbrev at_k : Loops → ℕ
  at_k base = zero
  at_k (loop zero i) = zero
  at_k (loop (suc n) i) = let r : ℕ = at_k (loop n k) in zero

abbrev at_0 : Loops → ℕ
at_0 base = zero
at_0 (loop zero i) = zero
at_0 (loop (suc n) i) = let r : ℕ = at_0 (loop n 0) in zero

instance_of_at_k : (x : Loops) → Id ℕ (at_k 0 x) (at_0 x)
instance_of_at_k x = refl

-- The call descends to a field that is a function, applied, beneath the path constructor.
data Ord : Type 0 where
  start : Ord
  lim : (ℕ → Ord) → Ord

data Rings : Type 0 where
  center : Rings
  ring : Ord → (i : 𝕀) → Rings [ i = 0 ↦ center | i = 1 ↦ center ]

beneath : Rings → Rings
beneath center = center
beneath (ring start i) = center
beneath (ring (lim g) i) = beneath (ring (g zero) i)
