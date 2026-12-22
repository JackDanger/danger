-- expect: accept
-- nf: third
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `vhead`/`vtail` by clauses at the index `suc n`, and `zipWith`'s second vector once its first (at
-- the variable index n, rule 2) has determined n (matches §7.4, rule 3): the match generates index
-- equations and the unifier discharges them — the `nil` cases meet `zero`
-- against `suc` and are refuted through the derived `ℕ.no_confusion` (no clause is written for
-- them), the `cons` cases are solved by injectivity at `suc` and J' — and the definitions
-- compute on closed vectors. `zipWith`'s structural call writes none of its implicits (matches §11.8):
-- {A} is pinned and {n} an index column (the call resolves at the first vector's split, at the
-- variable index n: rule 2), both the hypothesis's own; {B} and {C} are generalized
-- into the motive and inserted, solved by f's type.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev vhead : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
vhead (cons x xs) = x

abbrev vtail : {A : Type 0} {n : ℕ} → Vec A (suc n) → Vec A n
vtail (cons x xs) = xs

abbrev zipWith : {A B C : Type 0} {n : ℕ} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f nil nil = nil
zipWith f (cons x xs) (cons y ys) = cons (f x y) (zipWith f xs ys)

abbrev v : Vec ℕ (suc (suc (suc zero)))
v = cons {n = suc (suc zero)} zero (cons {n = suc zero} (suc zero) (cons {n = zero} (suc (suc zero)) nil))

-- (through zipWith, which keeps the second vector: the golden is v's last element)
abbrev third : ℕ
third = vhead {A = ℕ} {n = zero} (vtail {A = ℕ} {n = suc zero} (vtail {A = ℕ} {n = suc (suc zero)} (zipWith (λ a b. b) v v)))
