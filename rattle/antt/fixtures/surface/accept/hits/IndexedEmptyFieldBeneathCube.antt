-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A case that no clause reaches, and that its own index equations do not refute, wants its
-- absurd clause written: matches §4.8. So each of the seven functions has the clause for its path constructor written, `g (merid x i) =
-- elim x [ ]`; such a clause is a split of the function's own tree with no case, and meets the cube's faces by its type (§3.8, §14.6). Where the
-- words below tell how such a match is compiled, they tell of an earlier compiler.)
-- An indexed family EMPTY at the field's indices, matched beneath a path constructor's pending cube
-- (matches §4.8, §14
-- "open a cube only for a variable it owes"). `merid`'s field `x : Fin zero` has no constructor at
-- index `zero` (both of `Fin`'s are refuted by no-confusion on the index), so `g` needs no `merid`
-- clause: the empty eliminator — here with rule 3's index equations and its no-confusion methods —
-- is made AT the cube's extension type and meets the faces `g north`, `g south` by typing. (Guards against
-- the case tree's exploratory entry into `Fin`'s constructors opening `merid`'s cube first, where
-- the empty eliminator, stuck on `x` inside it, failed the boundary check; the control with plain ⊥
-- never did.) Also: a later argument the motive generalizes, a second indexed family empty at its indices
-- (`Le (suc zero) zero`), and a family with no constructor at a VARIABLE index (rule 2) with a later
-- argument whose type names the index.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data ⊥ : Type 0 where
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data Le : ℕ → ℕ → Type 0 where
  le-z : {n : ℕ} → Le zero n
  le-s : {m n : ℕ} → Le m n → Le (suc m) (suc n)
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
abbrev g : Susp (Fin zero) → J
g north = ja
g south = jb
g (merid x i) = elim x [ ]
abbrev g⊥ : Susp ⊥ → J
g⊥ north = ja
g⊥ south = jb
g⊥ (merid x i) = elim x [ ]
abbrev h : Susp (Le (suc zero) zero) → ℕ → ℕ
h north n = n
h south n = suc n
h (merid x i) n = elim x [ ]
-- a family with no constructor at all, at a VARIABLE index (rule 2), the later argument's type
-- naming that index
data EN : ℕ → Type 0 where
abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = J
abbrev k : (n : ℕ) → Susp (EN n) → T n → T n
k n north t = t
k n south t = t
k n (merid x i) t = elim x [ ]
-- an OWED later argument whose family is empty only at the refined binding the cube gives it
-- (`Fin (cnt s)` with `cnt (merid b i) ↦ zero`; `E s` with every clause ↦ ⊥): the cube owing it
-- opens and it is discharged inside — through the cube (made into the cube's
-- type and taken at `i`), so the poles could as well be values
-- (`OwedEmptyArgumentThroughPendingCube`'s `gB`, `gC`); here they are the empty eliminator too
data Bool : Type 0 where
  true false : Bool
abbrev cnt : Susp Bool → ℕ
cnt north = zero
cnt south = zero
cnt (merid b i) = zero
abbrev gB : (s : Susp Bool) → Fin (cnt s) → J
gB north y = elim y [ ]
gB south y = elim y [ ]
gB (merid b i) y = elim y [ ]
abbrev E : Susp Bool → Type 0
E north = ⊥
E south = ⊥
E (merid b i) = ⊥
abbrev gC : (s : Susp Bool) → E s → J
gC north e = elim e [ ]
gC south e = elim e [ ]
gC (merid b i) e = elim e [ ]
-- (the values at the poles are unrelated: no path between them is owed, the line being empty)
abbrev count : Susp (Fin zero) → ℕ
count north = zero
count south = suc zero
count (merid x i) = elim x [ ]
abbrev probe : ℕ
probe = k zero south (h south (count south))
