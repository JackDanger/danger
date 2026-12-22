-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A case that no clause reaches, and that its own index equations do not refute, wants its
-- absurd clause written: matches §4.8. So `q6 n vnil (merid a i) x = elim x [ ]` is written. Where the words below tell how such a match
-- is compiled, they tell of an earlier compiler.)
-- A field of a path constructor matched by clauses beneath an EARLIER match on an indexed family
-- whose indices are determined (rule 2: `vnil` makes `n ≔ zero`) or solved (rule 3: `le-z` at
-- `Le m zero` solves `m ≔ zero`). The path constructor's cube is deferred there as
-- everywhere else (matches §14 "A cube entered while determined or
-- solved index definitions are in force is deferred like the rest"): the split on the field is made
-- at the cube's type and each of its cases is a cube of its own, checked against the point cases at
-- the faces separately — `merid true i ↦ loop i`, `merid false i ↦ base` each meet `base` at both
-- poles by computation. Those definitions were once re-issued on entry over the constructor
-- form, dimensions included, so the cube was entered at once, the field split stood inside it, and
-- both cases' one compiled term `elim_Bool … a`, stuck on `a` at `i = 0`, was a BoundaryMismatch
-- on a correct program (cubical Agda 2.8.0 accepts each of these written in its
-- syntax). Also: structural calls
-- through the field split beneath the deferred cube (the hypothesis's line taken at the dimension, `h @ i`); a path constructor
-- nested in the field (`merid (loop j) i`, two cubes); an empty argument the cube owes, `Fin n` with
-- `n ≔ zero`, which needs no `merid` clause (the empty eliminator goes through the cube, matches §4.8);
-- and the determined index standing AFTER the higher-inductive argument (its definition's type is
-- read past that column, which holds the variable until the cube opens). Kept eager, and so still
-- refused with a field split beneath (no fixture): a cube whose split variable a determined index
-- or solved variable in force NAMES, by value or by type — `t ≔ s` when `wrap s : Wrap t` was matched
-- first; `p : P n s` determined by a match on `W n s p` — since that
-- variable keeps the type it had at its split while a split beneath may re-bind what the type
-- mentions (matches §6.5).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data Le : ℕ → ℕ → Type 0 where
  le-z : {n : ℕ} → Le zero n
  le-s : {m n : ℕ} → Le m n → Le (suc m) (suc n)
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
-- determined: n ≔ zero by vnil, then merid's field
abbrev q1 : (n : ℕ) → Vec Bool n → Susp Bool → S¹
q1 n vnil north = base
q1 n vnil south = base
q1 n vnil (merid true i) = loop i
q1 n vnil (merid false i) = base
q1 n (vcons b v) s = base
-- solved: m ≔ zero by le-z's equations
abbrev q2 : (m : ℕ) → Le m zero → Susp Bool → J
q2 m le-z north = ja
q2 m le-z south = jb
q2 m le-z (merid true i) = jp i
q2 m le-z (merid false i) = jp i
-- structural calls through the field split beneath the deferred cube
abbrev halve : (n : ℕ) → Vec Bool n → Susp ℕ → S¹
halve n vnil north = base
halve n vnil south = base
halve n vnil (merid zero i) = loop i
halve n vnil (merid (suc m) i) = halve n vnil (merid m i)
halve n (vcons b v) s = base
abbrev depth : (n : ℕ) → Vec Bool n → Susp ℕ → ℕ
depth n vnil north = zero
depth n vnil south = zero
depth n vnil (merid zero i) = zero
depth n vnil (merid (suc m) i) = depth n vnil (merid m i)
depth n (vcons b v) s = zero
-- a path constructor nested in the field: two cubes
abbrev q5 : (n : ℕ) → Vec Bool n → Susp S¹ → S¹
q5 n vnil north = base
q5 n vnil south = base
q5 n vnil (merid base i) = base
q5 n vnil (merid (loop j) i) = base
q5 n (vcons b v) s = base
-- an empty owed argument, Fin n with n ≔ zero: no merid clause
abbrev q6 : (n : ℕ) → Vec Bool n → Susp Bool → Fin n → J
q6 n vnil north x = ja
q6 n vnil south x = jb
q6 n vnil (merid a i) x = elim x [ ]
q6 n (vcons b v) s x = ja
-- the determined index after the higher-inductive argument
abbrev q7 : (s : Susp Bool) (n : ℕ) → Vec Bool n → S¹
q7 north n vnil = base
q7 south n vnil = base
q7 (merid true i) n vnil = loop i
q7 (merid false i) n vnil = base
q7 s n (vcons b v) = base
abbrev code : S¹ → ℕ
code base = zero
code (loop i) = zero
abbrev probe : ℕ
probe = suc (code (q1 zero vnil (merid false 0)))
