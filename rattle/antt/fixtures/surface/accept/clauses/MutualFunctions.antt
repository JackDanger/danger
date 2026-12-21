-- expect: accept
-- nf: depths
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- docs/surface-syntax.md §1.1's second `mutual` block, verbatim: the functions of one `mutual`
-- block are the eliminators of ONE (mutual) data signature, one per sort (
-- matches §11.9) — each function's first match supplies the motive at its sort, their methods are shared,
-- and a call of a SIBLING on a recursive field of its sort (`depthO o` in depthE's clause) is
-- that field's induction hypothesis.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

mutual                             -- one block = one kernel signature with two sorts, one eliminator family
  data Even : ℕ → Type 0 where
    ezero : Even zero
    esuc  : {n : ℕ} → Odd n → Even (suc n)
  data Odd : ℕ → Type 0 where
    osuc  : {n : ℕ} → Even n → Odd (suc n)

abbrev mutual
  depthE : {n : ℕ} → Even n → ℕ
  depthE ezero    = zero
  depthE (esuc o) = suc (depthO o) -- a sibling call on a recursive field is that field's hypothesis
  depthO : {n : ℕ} → Odd n → ℕ
  depthO (osuc e) = suc (depthE e)

-- a parametrized pair with an extra (generalized) argument: the sibling call passes it along
mutual
  data Tree (A : Type 0) : Type 0 where
    node : A → Forest A → Tree A
  data Forest (A : Type 0) : Type 0 where
    fnil  : Forest A
    fcons : Tree A → Forest A → Forest A

abbrev mutual
  sizeT : {A : Type 0} → ℕ → Tree A → ℕ
  sizeT w (node a f) = suc (sizeF w f)
  sizeF : {A : Type 0} → ℕ → Forest A → ℕ
  sizeF w fnil        = w
  sizeF w (fcons t f) = sizeT zero t + sizeF w f

abbrev grove : Forest ℕ
grove = fcons (node zero fnil) (fcons (node (suc zero) (fcons (node zero fnil) fnil)) fnil)

-- motives that mention the type parameter (result types in A), and a member with more type
-- arguments than the signature has parameters (B is generalized): the shared motives and
-- methods abstract the signature's parameter and each member instantiates them at its own
abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev mutual
  mapT : {A B : Type 0} → (A → B) → Tree A → Tree B
  mapT f (node a fr) = node (f a) (mapF f fr)
  mapF : {B A : Type 0} → (A → B) → Forest A → Forest B
  mapF f fnil        = fnil
  mapF f (fcons t r) = fcons (mapT f t) (idf (mapF f r))   -- an implicit solved inside a case

-- the signature's parameters bound in a different correspondence by the two members, and a
-- where-helper in a member
mutual
  data P (n m : ℕ) : Type 0 where
    pleaf : P n m
    pnode : Q n m → P n m
  data Q (n m : ℕ) : Type 0 where
    qleaf : Q n m
    qnode : P n m → Q n m

abbrev mutual
  fp : (n m : ℕ) → P n m → ℕ
  fp n m pleaf     = n
  fp n m (pnode q) = gq m n q + k
    where
      k : ℕ
      k = suc zero
  gq : (m n : ℕ) → Q n m → ℕ
  gq m n qleaf     = m + m
  gq m n (qnode p) = fp n m p

-- explicit index columns, `_` at the sibling's (it is the field's own index); and a member
-- matching a SECOND argument of the sibling's sort below its first match, the root field handed
-- to the sibling as an ordinary argument
abbrev mutual
  dE : (n : ℕ) → Even n → ℕ
  dE _ ezero    = zero
  dE _ (esuc o) = suc (dO _ o)
  dO : (n : ℕ) → Odd n → ℕ
  dO _ (osuc e) = suc (dE _ e)

data Bool : Type 0 where
  true false : Bool

abbrev and : Bool → Bool → Bool
and true b = b
and false _ = false

abbrev mutual
  eqT : {A : Type 0} → Tree A → Tree A → Bool
  eqT (node a f) (node b g) = eqF f g
  eqF : {A : Type 0} → Forest A → Forest A → Bool
  eqF fnil        fnil         = true
  eqF fnil        (fcons _ _)  = false
  eqF (fcons t f) fnil         = false
  eqF (fcons t f) (fcons t2 f2) = and (eqT t t2) (eqF f f2)

abbrev toN : Bool → ℕ
toN true = suc zero
toN false = zero

abbrev four : Even (suc (suc (suc (suc zero))))
four = esuc (osuc (esuc (osuc ezero)))

-- depthE four = 4, depthO (osuc four) = 5; sizeF 0 grove = 3 nodes; the mapped grove has 3
-- nodes; fp 1 2 (pnode (qnode pleaf)) = fp 1 2 pleaf + 1 = 2; dE 4 four = 4; eqF grove grove = true (1),
-- eqF grove fnil = false (0)  →  22
abbrev depths : ℕ
depths = depthE four + depthO (osuc four) + sizeF zero grove + sizeF zero (mapF suc grove) + fp (suc zero) (suc (suc zero)) (pnode (qnode pleaf)) + dE _ four + toN (eqF grove grove) + toN (eqF grove fnil)
