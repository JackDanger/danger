-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (There is no second attempt: where the recursion's node stands is read off the calls, here at
-- the SECOND argument, with the first in its reach (matches §11.3, §11.5). The case `proj tnil j`, which no clause reached, has its absurd clause:
-- §4.8. Where the words below tell how such a match is compiled, they tell of an earlier compiler.)
-- Any argument that every clause matches with a constructor gives an exact split. A hypothesis can vary only what its
-- own split has not yet taken apart. `proj` recurses on its SECOND argument
-- while the first varies by a function: split left to right it is not structural. A function refused so is tried once
-- more with the argument every recursive call decreases on split first (matches §4.10).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Fin : ℕ → Type 0 where
  fzero : {n : ℕ} → Fin (suc n)
  fsuc : {n : ℕ} → Fin n → Fin (suc n)

data Tl : ℕ → Type 0 where
  tnil : Tl zero
  tcons : {n : ℕ} → ℕ → Tl n → Tl (suc n)

abbrev bump : {n : ℕ} → Tl n → Tl n
bump tnil = tnil
bump (tcons t T) = tcons (suc t) (bump T)

abbrev proj : {n : ℕ} → Tl n → Fin n → ℕ
proj tnil j = elim j [ ]
proj (tcons t T) fzero = t
proj (tcons t T) (fsuc j) = proj (bump T) j

-- each clause holds by computation, whichever argument is split first
abbrev projZero : {n : ℕ} (t : ℕ) (T : Tl n) → Id ℕ (proj (tcons t T) fzero) t
projZero t T = refl

abbrev projSuc : {n : ℕ} (t : ℕ) (T : Tl n) (j : Fin n) → Id ℕ (proj (tcons t T) (fsuc j)) (proj (bump T) j)
projSuc t T j = refl

-- both arguments decrease: the leftmost stays first, as before
abbrev both : ℕ → ℕ → ℕ
both zero zero = zero
both zero (suc m) = m
both (suc n) zero = n
both (suc n) (suc m) = both n m

abbrev results : ℕ × ℕ
results = (proj (tcons zero (tcons zero (tcons zero tnil))) (fsuc (fsuc fzero)), both (suc (suc zero)) (suc (suc (suc (suc zero)))))
