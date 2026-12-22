-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A data type one of whose constructors ends at an index that is a definition applied, stuck on
-- the constructor's own field. antt makes every match on such a type by index equations, and
-- the induction hypothesis a clause names then takes the matched type's index, the field and
-- one equality for each: the converter writes that form of the call.
module Equations where

open import Base

double : ℕ → ℕ
double zero    = zero
double (suc n) = suc (suc (double n))

isZero : ℕ → Bool
isZero zero    = true
isZero (suc _) = false

data U : ℕ → Set where
  leaf : (m : ℕ) → U (double m)
  node : {n : ℕ} → U n → U n

-- the recursive call stands below a 'with', so it goes through the clause's named hypothesis
depth : (n : ℕ) → U n → ℕ
depth _ (leaf m) = m
depth n (node h) with isZero n
... | true  = depth n h
... | false = suc (depth n h)

depth-it : depth (suc (suc zero)) (node (node (leaf (suc zero)))) ≡ suc (suc (suc zero))
depth-it = refl

-- an argument that the clauses do not bind stays in the goal: in the call of the hypothesis it
-- comes after the equalities
late : (n : ℕ) → U n → ℕ → ℕ
late n (leaf m) = λ z → z
late n (node h) = go (isZero n)
  where
  go : Bool → ℕ → ℕ
  go true  z = late n h (suc z)
  go false z = suc (late n h z)

late-it : late (suc (suc zero)) (node (node (leaf (suc zero)))) zero ≡ suc (suc zero)
late-it = refl

-- an absurd clause with fewer patterns than the others: it is padded when printed, and the
-- third argument is one the clauses bind, so it comes before the equalities
data Empty : Set where

data V : ℕ → Set where
  leafV : (m : ℕ) → V (double m)
  nodeV : {n : ℕ} → V n → V n
  badV  : {n : ℕ} → Empty → V n

shortAbs : (n : ℕ) → V n → ℕ → ℕ
shortAbs n (leafV m) z = m
shortAbs n (nodeV h) z with isZero n
... | true  = shortAbs n h z
... | false = suc (shortAbs n h (suc z))
shortAbs n (badV ())

shortAbs-it : shortAbs (suc (suc zero)) (nodeV (nodeV (leafV (suc zero)))) zero ≡ suc (suc (suc zero))
shortAbs-it = refl

-- an argument that only the index variable's TYPE mentions is one the hypothesis takes, in the
-- plain form (g1) and in the equation form (g2); the recursive call varies it
K : ℕ → Set
K _ = Bool

data W : Bool → Set where
  wl : W true
  wn : {b : Bool} → W b → W b

g1 : (w : ℕ) (i : K w) → W i → ℕ
g1 w .true wl = w
g1 w i (wn h) = go (isZero w)
  where
  go : Bool → ℕ
  go true  = zero
  go false = g1 (suc (suc w)) i h

not : Bool → Bool
not true  = false
not false = true

data W2 : Bool → Set where
  wl2 : (b : Bool) → W2 (not b)
  wn2 : {b : Bool} → W2 b → W2 b

g2 : (w : ℕ) (i : K w) → W2 i → ℕ
g2 w .(not b) (wl2 b) = w
g2 w i (wn2 h) = go (isZero w)
  where
  go : Bool → ℕ
  go true  = zero
  go false = g2 (suc (suc w)) i h

g1-it : g1 (suc zero) true (wn (wn wl)) ≡ suc (suc (suc (suc (suc zero))))
g1-it = refl

g2-it : g2 (suc zero) false (wn2 (wn2 (wl2 true))) ≡ suc (suc (suc (suc (suc zero))))
g2-it = refl
