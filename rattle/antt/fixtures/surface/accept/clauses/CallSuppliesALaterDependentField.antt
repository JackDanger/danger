-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A recursive call at a split whose generalized telescope Ω holds a later FIELD — `c : (n : ℕ) → … n → D`:
-- the split on `n` re-binds the second field, whose type mentions it — that the clause's next pattern goes on to
-- refine. The hypothesis is the function with `m` at the split's place and that field as its own parameter,
-- whatever the later pattern made of it, and the call supplies the field where it stands: `total (c m xs)`,
-- `count (e m (pick m))`. `results` pins the closed values, computed by hand.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

data Bool : Type 0 where
  true false : Bool

data List : Type 0 where
  nil : List
  cons : ℕ → List → List

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

-- the later field at an indexed type: refined through index equations (it stays a live
-- definition); the hypothesis is a function of `v : Vec ℕ m`
data D : Type 0 where
  c : (n : ℕ) → Vec ℕ n → D

abbrev total : D → ℕ
total (c zero vnil) = zero
total (c (suc m) (vcons x xs)) = x + total (c m xs)

-- the later field at a large elimination: `G (suc m)` is ℕ, matched by a plain split, so the
-- field is no longer a variable below it; the hypothesis is a function of `g : G m`
abbrev G : ℕ → Type 0
G zero = Bool
G (suc _) = ℕ

abbrev pick : (n : ℕ) → G n
pick zero = true
pick (suc _) = zero

data E : Type 0 where
  e : (n : ℕ) → G n → E

abbrev count : E → ℕ
count (e zero true) = suc zero
count (e zero false) = zero
count (e (suc m) zero) = suc (count (e m (pick m)))
count (e (suc m) (suc j)) = j + count (e m (pick m))

-- total (c 3 [4,0,2]) = 6;  count (e 2 (suc 5)) = 5 + count (e 1 (pick 1)) = 5 + count (e 1 zero)
--   = 5 + suc (count (e 0 true)) = 5 + 2 = 7;  count (e 1 zero) = 2
abbrev results : List
results =
  cons (total (c (suc (suc (suc zero))) (vcons (suc (suc (suc (suc zero)))) (vcons zero (vcons (suc (suc zero)) vnil)))))
  (cons (count (e (suc (suc zero)) (suc (suc (suc (suc (suc (suc zero))))))))
  (cons (count (e (suc zero) zero))
  nil))
