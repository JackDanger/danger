-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two implicit arguments of one name, both left out of the recursive call. Each is what the clause as written decides for ITS place (matches §11.2, §11.8, "A blank of
-- a recursive call"): what reads a call's text knows an implicit argument whose name another shares by its place among the function's arguments. Kept by name alone, both
-- positions would get the second one's value, and `p` would be refused ("expected type `P n'`, but this has type `P n`"). A call that descends on the second of the
-- two: ARecursiveCallWritesTheSecondOfTwoImplicitsOfOneName.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

data P : ℕ → Type 0 where
  mk : (k : ℕ) → P k

abbrev f : {n : ℕ} → P n → ℕ → {n : ℕ} → P n → ℕ
f p zero q = zero
f p (suc m) q = suc (f p m q)

f-computes : Id ℕ (f (mk zero) (suc (suc zero)) (mk (suc zero))) (suc (suc zero))
f-computes = refl

abbrev zipl : {A : Type 0} → {n : ℕ} → Vec A n → {n : ℕ} → Vec A n → ℕ
zipl nil w = zero
zipl (cons x v) w = suc (zipl v w)
