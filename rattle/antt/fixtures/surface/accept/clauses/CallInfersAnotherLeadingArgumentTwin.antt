-- expect: accept
-- nf: r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- reject/clauses/CallInfersAnotherLeadingArgument by its remedy, in two steps: the blank is written, `z {B = A} wa wa xs`, and `A`, a parameter of
-- the type on which `z` recurs, is declared BEFORE `B`, so that the reach, which now starts at `B`, does not hold it (matches §11.5;
-- 21.2.8). len [0,0] = 2; z … [0,0] = 2.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data W (A : Type 0) : Type 0 where
  w : W A

data L (A : Type 0) : Type 0 where
  n : L A
  c : A → L A → L A

abbrev len : {A : Type 0} → L A → ℕ
len n = zero
len (c x xs) = suc (len xs)

abbrev z : {A : Type 0} → {B : Type 0} → W B → W A → L A → ℕ
z wb wa n = zero
z {A = A} wb wa (c x xs) = suc (z {B = A} wa wa xs)

abbrev wl : W (L ℕ)
wl = w

abbrev r : ℕ × ℕ
r = (len (c zero (c zero n)) , z wl w (c zero (c zero n)))
