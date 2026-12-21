-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A sibling field of ANOTHER argument re-bound beneath a higher inductive match and inside its
-- pending cube (matches §11.5, uniformity): here `s` is split BEFORE `d`,
-- so the split of `d`, whose hypothesis serves the calls on `n`, is made beneath `base` and beneath `loop`'s cube, and
-- `wr`'s field `m` — a field of another argument's constructor, re-bound alike in every case of
-- the S¹ split — is taken as a sibling there: that hypothesis is general over it, and the later split of `m`,
-- whose hypothesis serves the calls on `m`, re-binds only `e` — in BOTH cases of the S¹ split alike, which is
-- what the uniformity check requires (the `d` split beneath `loop` is made inside its cube and
-- meets `base`'s by congruence). Until this date nothing was a sibling beneath a higher inductive
-- match or a pending cube and this was refused as "two constructors deep". Values: 5, 9, 9, 2.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev E : S¹ → Type 0
E base = Bool
E (loop i) = Bool
data D (s : S¹) : Type 0 where
  d0 : D s
  d1 : D s → D s
data W : Type 0 where
  wr : ℕ → W
abbrev one : ℕ
one = suc zero
abbrev two : ℕ
two = suc (suc zero)
abbrev three : ℕ
three = suc two
abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)
abbrev ten : ℕ
ten = add two (add two (add three three))

abbrev f : (s : S¹) → W → D s → E s → ℕ
f base (wr m) d0 e = m
f (loop k) (wr m) d0 e = m
f base (wr zero) (d1 n) e = f base (wr zero) n e
f base (wr (suc m)) (d1 n) e = suc (add (f base (wr (suc m)) n e) (f base (wr m) (d1 n) e))
f (loop k) (wr zero) (d1 n) e = f (loop k) (wr zero) n e
f (loop k) (wr (suc m)) (d1 n) e = suc (add (f (loop k) (wr (suc m)) n e) (f (loop k) (wr m) (d1 n) e))
abbrev probe : (k : 𝕀) → ℕ × ℕ × ℕ × ℕ
probe k = (f base (wr two) (d1 d0) true , f (loop k) (wr two) (d1 (d1 d0)) false , f (loop k) (wr three) (d1 d0) false , f base (wr one) (d1 d0) true)
