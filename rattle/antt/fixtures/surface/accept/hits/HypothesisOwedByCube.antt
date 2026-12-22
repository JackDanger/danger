-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A hypothesis among a cube's DEPENDENT members. Beneath `loop k` the split on `D s`'s field has a
-- hypothesis for `n` whose type mentions `s`, so the cube owes it with `n`; the later split on
-- the ℕ argument has a hypothesis for `m` that, beneath the cube's line, quantifies over both.
-- matches §11.8 supplies a member the cube owes as it stands re-bound in the cube — an earlier split's
-- hypothesis too, when the later split would not itself re-bind it (its value does not vary with
-- `m`): the cube re-bound it together with its field at the only instance in scope
-- (matches §11.8). Twin refused: reject/hits/CovaryingHypothesisOwedByCube (the earlier hypothesis varies
-- with the later split's variable). `hr0` calls through both hypotheses, each call written alike
-- under `base` and under `loop k`.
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

data D (s : S¹) : Type 0 where
  d0 : D s
  d1 : D s → D s

abbrev hn5 : Susp Bool → (s : S¹) → D s → ℕ → Bool
hn5 north s d0 m = true
hn5 north base (d1 n) zero = hn5 north base n zero
hn5 north base (d1 n) (suc m) = hn5 north base (d1 n) m
hn5 north (loop k) (d1 n) zero = hn5 north (loop k) n zero
hn5 north (loop k) (d1 n) (suc m) = hn5 north (loop k) (d1 n) m
hn5 south s d0 m = true
hn5 south base (d1 n) zero = hn5 south base n zero
hn5 south base (d1 n) (suc m) = hn5 south base (d1 n) m
hn5 south (loop k) (d1 n) zero = hn5 south (loop k) n zero
hn5 south (loop k) (d1 n) (suc m) = hn5 south (loop k) (d1 n) m
hn5 (merid a j) s d0 m = true
hn5 (merid a j) base (d1 n) zero = hn5 (merid a j) base n zero
hn5 (merid a j) base (d1 n) (suc m) = hn5 (merid a j) base (d1 n) m
hn5 (merid a j) (loop k) (d1 n) zero = hn5 (merid a j) (loop k) n zero
hn5 (merid a j) (loop k) (d1 n) (suc m) = hn5 (merid a j) (loop k) (d1 n) m

abbrev hn6 : (s : S¹) → D s → ℕ → Bool
hn6 s d0 m = true
hn6 base (d1 n) zero = hn6 base n zero
hn6 base (d1 n) (suc m) = hn6 base (d1 n) m
hn6 (loop k) (d1 n) zero = hn6 (loop k) n zero
hn6 (loop k) (d1 n) (suc m) = hn6 (loop k) (d1 n) m

abbrev hr0 : (s : S¹) → D s → ℕ → ℕ
hr0 s d0 m = m
hr0 base (d1 n) zero = hr0 base n zero
hr0 base (d1 n) (suc m) = suc (hr0 base (d1 n) m)
hr0 (loop k) (d1 n) zero = hr0 (loop k) n zero
hr0 (loop k) (d1 n) (suc m) = suc (hr0 (loop k) (d1 n) m)

abbrev probe : (j k : 𝕀) → Bool × Bool × ℕ
probe j k = (hn5 (merid true j) (loop k) (d1 (d1 d0)) (suc (suc zero)) , hn6 (loop k) (d1 (d1 d0)) (suc (suc zero)) , hr0 (loop k) (d1 (d1 d0)) (suc (suc zero)))
