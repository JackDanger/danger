-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A function that is a chain of field projections short of the last field's hidden binder:
-- 'Str.pick r' is 'Ops.pick (Str.ops r)', short of n. antt's fields have no hidden binders, so
-- the converter writes n explicit in Ops and must pass it on in Str.pick's clause.
module ProjChain where

open import Base

data Vec (A : Set) : ℕ → Set where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

record Ops (A : Set) : Set where
  field
    pick : {n : ℕ} → Vec A (suc n) → A
    size : ℕ

-- the fields of a field, opened publicly inside the record
record Str (A : Set) : Set where
  field
    ops : Ops A
  open Ops ops public

head : {A : Set} {n : ℕ} → Vec A (suc n) → A
head (cons x _) = x

headOps : (A : Set) → Ops A
headOps A = record { pick = head ; size = zero }

str : Str ℕ
str = record { ops = headOps ℕ }

one : ℕ
one = Str.pick str (cons (suc zero) nil)

none : ℕ
none = Str.size str

one-is : one ≡ suc zero
one-is = refl

none-is : none ≡ zero
none-is = refl
