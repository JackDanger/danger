-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A case that no clause reaches, and that its own index equations do not refute, wants its
-- absurd clause written: matches §4.8. So `f`, `f2`, `f4`, `f5` and `fq` have theirs, as `f (ln (fs y) i) = elim y [ ]`. Where the words
-- below tell how such a match is compiled, they tell of an earlier compiler.)
-- A path constructor's FIELD of an indexed family at constructor indices, matched by clauses
-- (rule 3, with cases): `ln : (x : Fin (suc zero)) (i : 𝕀) → C` with `f (ln fz i) = loop i`. No
-- pending cube owes the field, so — like a plain split — the
-- split is made at the cube's type and each case is a cube of its own, checked against `pt`'s
-- value at its own constructor; `fs y` is discharged by `y : Fin zero` (matches §14
-- "a rule-2 or rule-3 split with methods beneath a pending cube opens … only the
-- cubes that owe its variable"). Also: two
-- possible cases; the equations solving a sibling field `n`; two cubes deep; a later argument the
-- cube re-binds after the split; a field indexed by an argument pinned at the cube's split. (One
-- whose index equations stay STUCK is refused, in a clause and in an `elim` expression's nested pattern alike,
-- matches §7.8: reject/hits/StuckIndexedFieldBeneathPendingCube.antt.)
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data C : Type 0 where
  pt : C
  ln : (x : Fin (suc zero)) (i : 𝕀) → C [ i = 0 ↦ pt | i = 1 ↦ pt ]
abbrev f : C → S¹
f pt = base
f (ln fz i) = loop i
f (ln (fs y) i) = elim y [ ]
data C2 : Type 0 where
  pt2 : C2
  ln2 : (x : Fin (suc (suc zero))) (i : 𝕀) → C2 [ i = 0 ↦ pt2 | i = 1 ↦ pt2 ]
abbrev f2 : C2 → S¹
f2 pt2 = base
f2 (ln2 fz i) = loop i
f2 (ln2 (fs fz) i) = base
f2 (ln2 (fs (fs y)) i) = elim y [ ]
data C3 : Type 0 where
  pt3 : C3
  ln3 : (n : ℕ) (x : Fin (suc n)) (i : 𝕀) → C3 [ i = 0 ↦ pt3 | i = 1 ↦ pt3 ]
abbrev f3 : C3 → S¹
f3 pt3 = base
f3 (ln3 n fz i) = loop i
f3 (ln3 n (fs y) i) = base
abbrev f4 : Susp C → S¹
f4 north = base
f4 south = base
f4 (merid pt j) = loop j
f4 (merid (ln fz i) j) = loop j
f4 (merid (ln (fs y) i) j) = elim y [ ]
abbrev f5 : C → ℕ → S¹
f5 pt n = base
f5 (ln fz i) n = loop i
f5 (ln (fs y) i) n = elim y [ ]
-- the field indexed by the function's own argument `m`, pinned at `CP m`'s split (each case
-- determines it; the point case depends on it)
data P : Type 0 where
  p0 p1 : P
  l0 : (i : 𝕀) → P [ i = 0 ↦ p0 | i = 1 ↦ p0 ]
  l1 : (i : 𝕀) → P [ i = 0 ↦ p1 | i = 1 ↦ p1 ]
abbrev ptn : ℕ → P
ptn zero = p0
ptn (suc n) = p1
data CP (m : ℕ) : Type 0 where
  cp : CP m
  cl : (x : Fin m) (i : 𝕀) → CP m [ i = 0 ↦ cp | i = 1 ↦ cp ]
abbrev r2 : (m : ℕ) → CP m → P
r2 m cp = ptn m
r2 m (cl fz i) = l1 i
r2 m (cl (fs y) i) = l1 i
-- TWO indexed fields, the faces applied to both (`qp a`, `qp b`): after the split on `a` its
-- `fs` case's hypothesis is re-bound by matches §7 in the type oracle (where `qp`'s case is an opaque
-- assumption applied to `b`) and not in lowering (where it is `λ x. jb` and `b` disappears) — each
-- walk binds the split on `b`'s Ω in its own context order
data J : Type 0 where
  ja jb : J
  jq : (i : 𝕀) → J [ i = 0 ↦ jb | i = 1 ↦ jb ]
data Q (A : Type 0) : Type 0 where
  qp : A → Q A
  lnq : (a b : A) (i : 𝕀) → Q A [ i = 0 ↦ qp a | i = 1 ↦ qp b ]
abbrev fq : Q (Fin (suc (suc zero))) → J
fq (qp x) = jb
fq (lnq fz fz i) = jq i
fq (lnq fz (fs fz) i) = jb
fq (lnq (fs fz) fz i) = jb
fq (lnq (fs fz) (fs fz) i) = jq i
fq (lnq fz (fs (fs y)) i) = elim y [ ]
fq (lnq (fs fz) (fs (fs y)) i) = elim y [ ]
fq (lnq (fs (fs y)) b i) = elim y [ ]
abbrev code : S¹ → ℕ
code base = zero
code (loop i) = zero
abbrev probe : ℕ
probe = suc (code (f2 (ln2 (fs fz) 0)))
