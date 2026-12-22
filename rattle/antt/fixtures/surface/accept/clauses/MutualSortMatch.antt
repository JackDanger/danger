-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`byElim` has its motive written (matches §12.2) and `onlyE ezero x` its absurd
-- clause (§4.8). Where the words below tell how such a match is compiled, they tell of an earlier compiler.)
-- Matching on ONE sort of a mutual signature outside a `mutual` function block (
-- matches §11.7 as built): the kernel's eliminator takes a motive per sort and a method per
-- constructor of the whole signature; the split sort's motive is the goal's as always, every OTHER
-- sort gets the constant motive `λ ī x. Unit` and its constructors the trivial method — nothing is
-- computed at those sorts. So a lone function by clauses over `Even`, nested patterns reaching
-- into `Odd` (matching only; for a recursion there see
-- accept/clauses/MutualNestedRecursion), `elim e [ … ]` and `elim e as P [ … ]` with
-- the scrutinee sort's motive written all elaborate; coverage at the other sort goes through the
-- index equations as anywhere.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

mutual
  data Even : ℕ → Type 0 where
    ezero : Even zero
    esuc  : {n : ℕ} → Odd n → Even (suc n)
  data Odd : ℕ → Type 0 where
    osuc  : {n : ℕ} → Even n → Odd (suc n)

-- a lone function over one sort (the other sort's motive is the constant Unit)
abbrev isZeroE : {n : ℕ} → Even n → ℕ
isZeroE ezero = zero
isZeroE (esuc o) = suc zero

-- nested patterns across the sorts, two deep: matching is fine (each inner split pads the other
-- sort too); recursion through the inner field is not expressible without a sibling
abbrev predPredE : {n : ℕ} → Even n → ℕ
predPredE ezero = zero
predPredE (esuc (osuc e)) = suc zero

abbrev byElim : {n : ℕ} → Even n → ℕ
byElim e = elim e as (λ _ _. ℕ) [ ezero ↦ zero | esuc o ↦ suc zero ]

abbrev byElimAs : {n : ℕ} → Even n → ℕ
byElimAs e = elim e as (λ _ _. ℕ) [ ezero ↦ zero | esuc o ↦ suc zero ]

-- a body with an inserted implicit and a where-helper under a cross-sort pattern (the Unit
-- hypothesis of `o` is in their metavariables' spines, vacuously)
abbrev countO : {n : ℕ} → Odd n → ℕ
countO o = suc zero

abbrev depthE1 : {n : ℕ} → Even n → ℕ
depthE1 ezero = zero
depthE1 (esuc o) = suc (countO o) + k
  where
    k : ℕ
    k = suc zero

-- no constructor of Odd targets zero: the clause is missing by the index equations, and an
-- empty `elim` discharges such a scrutinee
abbrev onlyE : {n : ℕ} → Even n → Odd n → ℕ
onlyE ezero x = elim x [ ]
onlyE (esuc o) x = suc zero

abbrev noOddZero : Odd zero → ℕ
noOddZero x = elim x [ ]

abbrev four : Even (suc (suc (suc (suc zero))))
four = esuc (osuc (esuc (osuc ezero)))

abbrev t : ℕ
t = isZeroE four + predPredE four + byElim four + byElimAs four + depthE1 four
