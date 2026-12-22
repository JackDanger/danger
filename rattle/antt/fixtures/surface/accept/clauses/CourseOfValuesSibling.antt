-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Course-of-values recursion together with matches §11.5's sibling fields (matches §11.7):
-- a call two or more constructors deep at one argument goes through that argument's memo, and
-- may at the same time VARY a field of a constructor matched at another argument — `f (pr m b)
-- (suc (suc n)) = f (pr m (not b)) n`. The match that binds the memo re-binds the sibling `b`
-- like any other match, and the call supplies it by what its argument at the pair computes to:
-- written as the constructor (`f`, `f2`), through a function that computes to it (`f3`), or at
-- an implicit argument written out (`f9`); a call that leaves that implicit argument unwritten
-- keeps the sibling (`f10`'s second call); and a one-deep call at a third argument may vary it
-- beside the deep one (`f12`).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data L : Type 0 where
  nil : L
  cons : ℕ → L → L
abbrev not : Bool → Bool
not true = false
not false = true
abbrev tag : Bool → ℕ
tag true = zero
tag false = suc zero
data P : Type 0 where
  pr : ℕ → Bool → P
abbrev swap : P → P
swap (pr m b) = pr m (not b)
data Q : P → Type 0 where
  mk : (p : P) → Q p

abbrev f : P → ℕ → ℕ
f (pr m b) zero = tag b
f (pr m b) (suc zero) = tag b
f (pr m b) (suc (suc n)) = f (pr m (not b)) n

-- both fields varied, and calls at two depths
abbrev f2 : P → ℕ → ℕ
f2 (pr m b) zero = m
f2 (pr m b) (suc zero) = f2 (pr (suc m) b) zero
f2 (pr m b) (suc (suc n)) = f2 (pr (suc m) (not b)) n

-- the pair reached through a function: read off what the argument computes to
abbrev f3 : P → ℕ → ℕ
f3 (pr m b) zero = tag b
f3 (pr m b) (suc zero) = tag b
f3 (pr m b) (suc (suc n)) = f3 (swap (pr m b)) n

-- the pair an implicit argument, written at the call
abbrev f9 : {p : P} → Q p → ℕ → ℕ
f9 {p = pr m b} x zero = tag b
f9 {p = pr m b} x (suc zero) = tag b
f9 {p = pr m b} x (suc (suc n)) = f9 {p = pr m (not b)} (mk (pr m (not b))) n

-- one call writes the implicit pair, the other leaves it to be inferred (the sibling kept)
abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)
abbrev f10 : {p : P} → Q p → ℕ → ℕ
f10 {p = pr m b} x zero = tag b
f10 {p = pr m b} x (suc zero) = tag b
f10 {p = pr m b} x (suc (suc n)) = add (f10 {p = pr m (not b)} (mk (pr m (not b))) n) (f10 x n)

-- the deep call keeps the sibling; a ONE-deep call at a third argument varies it
abbrev f12 : P → ℕ → ℕ → ℕ
f12 (pr m b) zero k = tag b
f12 (pr m b) (suc zero) k = tag b
f12 (pr m b) (suc (suc n)) zero = f12 (pr m b) n zero
f12 (pr m b) (suc (suc n)) (suc k) = f12 (pr m (not b)) (suc (suc n)) k

abbrev two : ℕ
two = suc (suc zero)
abbrev five : ℕ
five = suc (suc (suc (suc (suc zero))))

abbrev results : L
results = cons (f (pr zero true) two) (cons (f (pr zero true) (suc (suc two))) (cons (f2 (pr zero true) five) (cons (f3 (pr zero true) two) (cons (f9 (mk (pr zero true)) two) (cons (f10 (mk (pr zero true)) (suc (suc two))) (cons (f12 (pr zero true) two (suc zero)) nil))))))
