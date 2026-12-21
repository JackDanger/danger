-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

module CannotTell where

open import Base

plus : ℕ → ℕ → ℕ
plus zero    n = n
plus (suc m) n = suc (plus m n)

dbl : ℕ → ℕ
dbl n = plus n n

times : ℕ → ℕ → ℕ
times zero    k = zero
times (suc m) k = plus k (times m k)

record ⊤ : Set where
  constructor tt

u : ℕ → ⊤
u zero    = tt
u (suc _) = tt

data G : ⊤ → Set where
  g0 : (x : ⊤) → G x

data Q : ℕ → Set where
  q0 : (k : ℕ) → Q k

data P (A : Set) : ℕ → Set where
  pl : ℕ → P A zero
  pn : {m : ℕ} → (ℕ → P A m) → P A (suc m)

-- 'G (u n)' is stuck on n, and equal at every n all the same, because a record without fields
-- has one value (η): by antt's rule its hypothesis takes n, and Agda lets the body's call vary it
ee : (n : ℕ) → {m : ℕ} → P (G (u n)) m → ℕ → ℕ
ee n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
ee n (pn f) a = plus (ee (suc n) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = ee n (f i) (suc a)

-- 'C n' spells n, and the one-clause name C computes it away, so by antt's rule its hypothesis
-- takes n (and Agda lets the body's call vary it). But "computed away" is antt's to say: where
-- its copy of C is a hole it holds C opaque and fixes n
C : ℕ → Set
C _ = ℕ

pe : (n : ℕ) → {m : ℕ} → P (C n) m → ℕ → ℕ
pe n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
pe n (pn f) a = plus (pe (suc n) (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = pe n (f i) (suc a)

-- pe with both calls keeping n: the landed converter wrote this one with a hypothesis one
-- argument short, and antt refused it
ke : (n : ℕ) → {m : ℕ} → P (C n) m → ℕ → ℕ
ke n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
ke n (pn f) a = plus (ke n (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = ke n (f i) (suc a)

-- 'times k n' is stuck on k; whether what it is stuck in uses n the converter does not look into
te : (k n : ℕ) → {m : ℕ} → P (Q (times k n)) m → ℕ → ℕ
te k n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
te k n (pn f) a = plus (te k n (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = te k n (f i) (suc a)

-- the matched argument's type under a name: which of its arguments stand in a parameter of P
-- the signature does not show
PA : ℕ → ℕ → Set
PA n m = P (Q n) m

ae : (n : ℕ) → {m : ℕ} → PA n m → ℕ → ℕ
ae n (pl v) a = plus (dbl v) (plus (dbl (dbl n)) a)
ae n (pn f) a = plus (ae n (f (suc zero)) a) (go (suc (suc zero)))
  where
  go : ℕ → ℕ
  go i = ae n (f i) (suc a)
