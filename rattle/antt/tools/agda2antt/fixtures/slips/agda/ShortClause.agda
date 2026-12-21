-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The clauses of one function bind different numbers of arguments (Agda allows it where the
-- type ends in a function type), and a constructor pattern stands last in the longer ones, so
-- their extra arguments cannot move to the right-hand side: the shorter clause gets fresh
-- variables for the arguments it does not bind and its right-hand side is applied to them
-- ('pick zero = λ a b → a' comes out as 'pick zero x x′ = x': the application is reduced). antt
-- wants every clause of a function to bind the same number and said NotExactSplit.
module ShortClause where

open import Base

pick : ℕ → ℕ → ℕ → ℕ
pick zero          = λ a b → a
pick (suc n) a zero    = n
pick (suc n) a (suc b) = b

pick-short : pick zero (suc zero) zero ≡ suc zero
pick-short = refl

pick-long : pick (suc (suc zero)) zero zero ≡ suc zero
pick-long = refl

-- the longer clause is an ABSURD one, whose absurd pattern stands last and cannot be cut
data Two : Set where
  a b : Two

data Only-a : Two → Set where
  only : Only-a a

choose : (t : Two) → ℕ → Only-a t → ℕ
choose a     = λ n _ → n
choose b n ()

choose-is : choose a (suc zero) only ≡ suc zero
choose-is = refl

-- the shape: the type ends in a DEFINED type that ends in a
-- function type, every clause binds the same number of arguments, the one with a body ends in
-- variables (which the converter moves to a λ on the right, past the declared type's own
-- arguments) and the absurd ones end in their absurd pattern (which cannot move): the clause
-- with a body keeps its patterns then
data E : Set where
  ev es : ℕ → E

data IsV : E → Set where
  isv : ∀ {j} → IsV (ev j)

Q : ℕ → Set
Q n = (e : E) → ℕ → IsV e → ℕ

sf : (n : ℕ) → Q n
sf n (ev j) s eq = j
sf n (es _) s ()

sf-is : sf zero (ev (suc zero)) zero isv ≡ suc zero
sf-is = refl
