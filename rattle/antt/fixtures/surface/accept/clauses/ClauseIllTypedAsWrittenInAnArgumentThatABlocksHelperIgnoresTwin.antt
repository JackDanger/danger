-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The twin of reject/clauses/ClauseIllTypedAsWrittenInAnArgumentThatABlocksHelperIgnores.antt: the same text but for `w2`, which makes the ill-typed argument well typed.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Two : Type 0 where
  a : Two
  b : Two

data Box : Type 0 where
  box : Two → Box

record ⊤ : Type 0 where

data Eq (A : Type 0) (x : A) : A → Type 0 where
  rfl : Eq A x x

abbrev R0 : Two → Type 0
R0 a = Two
R0 b = ⊤

abbrev R : Box → Type 0
R (box t) = R0 t

data Wrap (d : Box) : Type 0 where
  wrap : R d → R d → R d → R d → R d → R d → R d → R d → R d → R d → R d → R d → Wrap d

data Pack : Type 0 where
  pack : (d : Box) → Wrap d → Pack

abbrev k : (d : Box) → R d → Box
k (box a) t = box t
k (box b) t = box b

abbrev g : Pack → Box
g (pack d (wrap t _ _ _ _ _ _ _ _ _ _ _)) = k d t

abbrev at0 : (u : Pack) → ((j : 𝕀) → Pack [ j = 1 ↦ u ]) → Pack
at0 u l = l 0

abbrev w00 : Wrap (box a)
w00 = wrap a a a a a a a a a a a a

abbrev u00 : Pack
u00 = pack (box a) w00

abbrev d0 : Box
d0 = g (at0 u00 (λ j. u00))

abbrev w0 : Wrap d0
w0 = wrap a a a a a a a a a a a a

abbrev w2 : Wrap d0
w2 = wrap a a a a a a a a a a a a

abbrev u0 : Pack
u0 = pack d0 w0

abbrev v1 : Pack
v1 = pack d0 w2

abbrev PathFrom : Pack → Type 0
PathFrom v = (j : 𝕀) → Pack [ j = 0 ↦ v | j = 1 ↦ u0 ]

abbrev p0 : PathFrom u0
p0 = λ j. u0

abbrev eta : PathFrom v1 → (j : 𝕀) → Pack [ j = 1 ↦ u0 ]
eta p = λ j. p j

abbrev TT : ℕ → Type 0
TT zero = PathFrom u0
TT (suc n) = PathFrom v1

data BoxBox : Type 0 where
  bb : Box → BoxBox

abbrev un : BoxBox → Box
un (bb d) = d

data EqB (x : BoxBox) : BoxBox → Type 0 where
  rflB : EqB x x

data Wr (k : ℕ) (X : Type 0) : Type 0 where
  wr : X → Wr k X

abbrev castW : (k : ℕ) → TT k → Wr k (TT k)
castW k p = wr p

abbrev carryW : (k : ℕ) → Wr k (PathFrom v1) → Wr k Box
carryW k (wr p) = wr (g (at0 u0 (eta p)))

abbrev unwr : (k : ℕ) → Wr k Box → Box
unwr k (wr d) = d

abbrev Zq : (k : ℕ) → (M : BoxBox) → (x1 : Wrap (un M)) → (y1 : Wrap (un M)) → Eq (Wrap (un M)) x1 y1 → Eq (Wrap (un M)) y1 x1 → (L : Wr k Box) → EqB M (bb (unwr k L)) → (x2 : Wrap (unwr k L)) → (y2 : Wrap (unwr k L)) → Eq (Wrap (unwr k L)) x2 y2 → Eq (Wrap (unwr k L)) y2 x2 → Eq ℕ k zero → ℕ
Zq k M x1 y1 e1 e1' L m x2 y2 e2 e2' q = zero


abbrev KT : ℕ → Type 0 → Type 0
KT m X = X

abbrev app1 : (ℕ → ℕ) → ℕ → ℕ
app1 h x = h x

data Bx (A : Type 0) : Type 0 where
  mk : A → Bx A

mutual
  data Tr : Type 0 where
    lf : ℕ → Tr
    nd : Fo → Tr
  data Fo : Type 0 where
    fn : Fo
    fc : Tr → Fo → Fo

abbrev mutual
  fF : Fo → ℕ → ℕ
  fF fn zero = zero
  fF fn (suc m) = ign (Zq _ _ w0 w2 rfl rfl (carryW _ (castW _ p0)) rflB w0 w2 rfl rfl rfl) zero
    where
      ign : ℕ → ℕ → ℕ
      ign n w = w
  fF (fc tr g) y = zero
  fT : Tr → ℕ
  fT (lf k) = k
  fT (nd g) = zero
