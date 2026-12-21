-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Clauses whose bodies hold a solved implicit argument beside induction hypotheses that NO
-- clause could use, in context shapes where no reading of the hypothesis as the function at its
-- field exists or is needed (matches §13): the hypothesis of
-- an infinitary field (recursion through one is not in clause form yet — NotYetSupported, matches §11.2); one whose node
-- generalized a later field that the next pattern refined; a field of another sort of a mutual
-- signature matched OUTSIDE a `mutual` block (at the constant Unit motive, matches §11.9). The implicit's
-- spine lists them like every context entry, at a position its solution ignores; the confirmation
-- decides that on the term with solutions unfolded and leaves them alone. Guards against a refusal of the
-- first two with an internal error whenever the body holds any implicit. `results` pins the closed values.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List : Type 0 where
  nil : List
  cons : ℕ → List → List

abbrev id : {X : Type 0} → X → X
id x = x

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

-- an infinitary field: `sup g`'s hypothesis is a function of g's argument
data W : Type 0 where
  stop : W
  sup : (ℕ → W) → W

abbrev height : W → ℕ
height stop = zero
height (sup g) = id (suc zero)

-- the split on `c`'s first field generalizes its second (whose type mentions it); the next
-- pattern refines that field
data D : Type 0 where
  c : (n : ℕ) → Vec ℕ n → D

abbrev firstOr : D → ℕ
firstOr (c zero vnil) = id zero
firstOr (c (suc m) (vcons x xs)) = id x

-- a nested pattern over a sibling sort in a lone function: the inner field's hypothesis is at
-- the constant Unit motive
mutual
  data S0 : Type 0 where
    c00 : S0
    c01 : S1 → S0
  data S1 : Type 0 where
    c10 : S1
    c11 : S0 → S1

abbrev lone : S0 → ℕ
lone c00 = zero
lone (c01 c10) = id (suc zero)
lone (c01 (c11 u)) = id (suc (suc zero))

abbrev results : List
results =
  cons (height (sup (λ _. stop)))
  (cons (firstOr (c (suc (suc zero)) (vcons (suc (suc (suc zero))) (vcons zero vnil))))
  (cons (lone (c01 (c11 (c01 c10))))
  nil))
