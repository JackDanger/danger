-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A case that no clause reaches, and that its own index equations do not refute, wants its
-- absurd clause written: matches §4.8. So `kd2` and `kd3` have three each, as `kd2 north zero y = elim y [ ]`. Where the words below
-- tell how such a match is compiled, they tell of an earlier compiler.)
-- A split made INSIDE an opened path-constructor cube — one on a dependent indexed member
-- (`kd2`, `kd3`) — beneath a split on a later
-- argument that has an induction hypothesis. The outer split is made at the commuted cube type
-- (matches §14.4), so its
-- hypothesis is a line over the cube's dimension; when the cube opens that hypothesis is
-- re-presented as its POINT (matches §14.4), so the inner
-- node's motive, which must drag the hypothesis, drags a point of the point cases' shape and
-- meets them at the cube's faces by the extension type's boundary rule. Without the
-- re-presentation the inner motive dragged the line and the face compared it with `north`'s
-- point hypothesis: each of these was refused.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
abbrev FinS : Susp Bool → ℕ → Type 0
FinS north n = Fin n
FinS south n = Fin n
FinS (merid b i) n = Fin n

abbrev kd2 : (s : Susp Bool) → (m : ℕ) → FinS s m → ℕ
kd2 north zero y = elim y [ ]
kd2 north (suc m) fz = m
kd2 north (suc m) (fs y) = m
kd2 south zero y = elim y [ ]
kd2 south (suc m) fz = m
kd2 south (suc m) (fs y) = m
kd2 (merid a j) zero y = elim y [ ]
kd2 (merid a j) (suc m) fz = m
kd2 (merid a j) (suc m) (fs y) = m

data Box : Type 0 where
  box : ℕ → Box
abbrev unbox : Box → ℕ
unbox (box n) = n
abbrev kd3 : (s : Susp Bool) → (b : Box) → FinS s (unbox b) → ℕ
kd3 north (box zero) y = elim y [ ]
kd3 north (box (suc m)) fz = m
kd3 north (box (suc m)) (fs y) = m
kd3 south (box zero) y = elim y [ ]
kd3 south (box (suc m)) fz = m
kd3 south (box (suc m)) (fs y) = m
kd3 (merid a j) (box zero) y = elim y [ ]
kd3 (merid a j) (box (suc m)) fz = m
kd3 (merid a j) (box (suc m)) (fs y) = m

abbrev probe : (j : 𝕀) → ℕ
probe j = kd2 (merid true j) (suc (suc zero)) (fs fz)
