-- expect: accept
-- nf: picked
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`lookup` is written by clauses, since a call of the function in a case of `lookup = elim [
-- … ]` is served by no node (matches §12.6); `toW` by clauses, since a local `elim` does not refine its goal (§12.3);
-- `count`'s local `elim` has its motive written (§12.2). Where the words below tell how such
-- a match is compiled, they tell of an earlier compiler.)
-- An `elim` EXPRESSION on a scrutinee whose indices are not distinct variables gets the index
-- equations of matches §12.2 like a clause split does (matches §10.1 ¶"A user-written elim", as built):
-- it re-binds its scrutinee alone, the constructor's fields are solved toward the context
-- (`vtail`: the tail's length to `n`), a case the equations refute is omitted (`nil` at
-- `suc n`), a goal that mentions the scrutinee is refined (`toW`), and `elim [ ]` is complete
-- where every constructor conflicts (`lookup`'s `nil` case, at `Fin zero`). A LOCAL `elim` on
-- a field whose index is a sibling field (`count`'s `xs : Vec A m`) is rule 2 — the motive
-- renames `m` in the goal and re-binds nothing — so its named hypothesis is a plain `ℕ`.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc k + m = suc (k + m)

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

abbrev vtail : {A : Type 0} {n : ℕ} → Vec A (suc n) → Vec A n
vtail v = elim v [ cons x xs ↦ xs ]

abbrev vhead : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
vhead = elim [ cons x xs ↦ x ]

abbrev lookup : {A : Type 0} {n : ℕ} → Vec A n → Fin n → A
lookup nil i = elim i [ ]
lookup (cons x xs) fz = x
lookup (cons x xs) (fs i) = lookup xs i

data W : (n : ℕ) → Vec ℕ n → Type 0 where
  w : {m : ℕ} → (x : ℕ) → (xs : Vec ℕ m) → W (suc m) (cons {n = m} x xs)

abbrev toW : {n : ℕ} → (v : Vec ℕ (suc n)) → W (suc n) v
toW (cons {n = m} x xs) = w {m = m} x xs

abbrev count : {A : Type 0} {n : ℕ} → Vec A n → ℕ
count nil = zero
count (cons x xs) = suc (elim xs as (λ _ _. ℕ) [ nil ↦ zero | cons y (ys → h) ↦ suc h ])

abbrev v : Vec ℕ (suc (suc (suc zero)))
v = cons {n = suc (suc zero)} zero (cons {n = suc zero} (suc zero) (cons {n = zero} (suc (suc zero)) nil))

-- v[2] + head (tail v) + count v = 2 + 1 + 3
abbrev picked : ℕ
picked = lookup {A = ℕ} {n = suc (suc (suc zero))} v (fs {n = suc (suc zero)} (fs {n = suc zero} (fz {n = zero}))) + vhead {A = ℕ} {n = suc zero} (vtail {A = ℕ} {n = suc (suc zero)} v) + count {A = ℕ} {n = suc (suc (suc zero))} v
