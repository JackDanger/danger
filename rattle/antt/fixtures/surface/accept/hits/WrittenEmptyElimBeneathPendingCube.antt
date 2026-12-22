-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A case that no clause reaches, and that its own index equations do not refute, wants its
-- absurd clause written: matches §4.8. So `g (wl1 a i) y`, `h zero vnil (wc a) y` and `h zero vnil (wl1 a i) y` are written: leaving a
-- clause out is no second spelling.)
-- A clause whose whole body is `elim y [ ]` on one of its own pattern binders is an absurd clause: a split of `y` with no case written, each case of it refuted (matches §4.8).
-- Beneath a path constructor's pending cube its subtree has no face (§14.6). antt has no absurd pattern: `elim y [ ]` is its one spelling for both of cubical Agda's —
-- the absurd-pattern clause `f (merid a i) ()`, which Agda accepts, and the applied eliminator `f (merid a i) x = ⊥-elim x`, which it refuses at the faces — and it means the former.
-- Admitted here (cubical Agda 2.8.0 accepts each, written with absurd patterns): `merid`'s
-- clause written out over an empty later argument (`f`) or over its own empty field (`k2`);
-- `g` — `wc`, the one-dimensional `wl1` and the two-dimensional `wl2`, all written. Also admitted: the same
-- beneath a determined index (`h`); no cube pending (`k1`); an `elim` expression's cases on its own fields (`k3`).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data ⊥ : Type 0 where
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
data One : Type 0 where
  u1 : One
data Bool : Type 0 where
  true false : Bool
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data W (A : Type 0) : Type 0 where
  wc : A → W A
  wl1 : (a : A) (i : 𝕀) → W A [ i = 0 ↦ wc a | i = 1 ↦ wc a ]
  wl2 : (a : A) (i j : 𝕀) → W A [ i = 0 ↦ wl1 a j | i = 1 ↦ wl1 a j | j = 0 ↦ wc a | j = 1 ↦ wc a ]
data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
-- merid's clause written over the empty x
abbrev f : Susp Bool → Fin zero → J
f north x = ja
f south x = jb
f (merid a i) x = elim x [ ]
-- wc, wl1 and wl2 written
abbrev g : W One → Fin zero → J
g (wc a) y = elim y [ ]
g (wl1 a i) y = elim y [ ]
g (wl2 a i j) y = elim y [ ]
-- the same beneath a determined index (n ≔ zero by vnil), the empty type mentioning it
abbrev h : (n : ℕ) → Vec One n → W One → Fin n → J
h zero vnil (wc a) y = elim y [ ]
h zero vnil (wl1 a i) y = elim y [ ]
h zero vnil (wl2 a i j) y = elim y [ ]
h (suc k) xs w y = jb
-- always admitted, and unchanged: no cube pending; a field; an `elim` expression's own field
abbrev k1 : ⊥ → J
k1 x = elim x [ ]
abbrev k2 : Susp ⊥ → J
k2 north = ja
k2 south = jb
k2 (merid a i) = elim a [ ]
abbrev k3 : W (Fin zero) → J
k3 w = elim w [ wc y ↦ elim y [ ] | wl1 y i ↦ elim y [ ] | wl2 y i j ↦ elim y [ ] ]
abbrev probe : J
probe = h (suc zero) (vcons u1 vnil) (wc u1) fz
