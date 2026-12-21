-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Two shapes that Agda accepts only WITH K and that antt's clause compiler refuses (it never
-- deletes 'a = a'): the uncurrying pass must leave both with-functions as Agda has them.
-- (src/uncurry.rs's unit test reads WithK.dump; README.md says how the dump is made. fixtures/slips
-- is --without-K, where Agda itself refuses these clauses.)
module WithK where

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

infixr 4 _,_
record Σ′ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ′

-- a constructor's field at two indices
data Diag : ℕ → ℕ → Set where
  diag : (k : ℕ) → Diag k k

twice : {a : ℕ} → Σ′ ℕ (λ _ → Diag a a) → ℕ
twice w with w
... | u , diag k = k

-- a declared index that is a redex over a field that has taken its value
id : ℕ → ℕ
id x = x

data D7 : ℕ → ℕ → Set where
  d7 : (k : ℕ) → D7 k (id k)

redex : {a : ℕ} → Σ′ ℕ (λ _ → D7 a a) → ℕ
redex w with w
... | u , d7 k = k
