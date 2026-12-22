-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- As `WhatWasKeptIsRunBeforeAnAttemptIsGivenUp`, with a term in the blank's place. `t`'s type check waits, so `t` is stood for until the parked pair of
-- the two `T`s has held (docs/elaborator/s5 §5.3). The walk over `S`'s parameters solves `?a`'s fields and comes next to `C`, which hands `t` down
-- to each of its 2²⁰ leaves and never looks at it. What was kept is run before conversion's attempt at the two calls of `C` is given up: the pair
-- holds, `t` is let through, and the two calls are equal from their arguments.
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev five : ℕ → ℕ
five n = suc (suc (suc (suc (suc n))))

abbrev K : {X : Type 0} → X → Type 0 → Type 0
K x B = B

pub record A : Type 1 where
  pub p : ℕ → Type 0
  pub q : ℕ → Type 0

data E (n : ℕ) : Type 0 where
  mk : E n

abbrev T : (a : A) → Type 0
T a = (x : a.q zero) → K x (E zero)

abbrev C : ℕ → ℕ → (a : A) → T a → Type 0
C zero k a t = a.p k
C (suc n) k a t = C n (dbl k) a t × C n (suc (dbl k)) a t

record S (a : A) (X : Type 0) : Type 0 where
  s : ℕ

abbrev «use» : {a : A} → (t : T a) → S a (C (five (five (five (five zero)))) zero a t) → ℕ
«use» t s = zero

abbrev test : (a : A) (t : T a) → S a (C (five (five (five (five zero)))) zero a t) → ℕ
test a t s = «use» t s
