-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `Y.Below`, `Y.below`, `Y.rec_below` for an INDEXED family (s6 §6.7): the motive
-- ranges over the index telescope — `Vec.Below {κ} A (P : (n : ℕ) → Vec A n → Type κ) n v` is the
-- record of `P` at every structural predecessor at ITS indices (`P n xs × Vec.Below A P n xs` at
-- `vcons {n} x xs`, `Unit` at `vnil`); `NoConfusion` and the congruences are still not derived
-- for indexed families (matches §7.3). Here the step `F n v H := n` read two layers down gives the length of
-- the tail's tail.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev v3 : Vec ℕ (suc (suc (suc zero)))
v3 = vcons zero (vcons zero (vcons zero vnil))

abbrev B : ((n : ℕ) → Vec ℕ n → Type 0) → (n : ℕ) → Vec ℕ n → Type 0
B = Vec.Below ℕ

abbrev len2 : (n : ℕ) → Vec ℕ n → ℕ
len2 = Vec.rec_below ℕ (λ n v. ℕ) (λ n v H. n)

abbrev t : ℕ
t = (Vec.below ℕ (λ n v. ℕ) (λ n v H. n) (suc (suc (suc zero))) v3).1.0
