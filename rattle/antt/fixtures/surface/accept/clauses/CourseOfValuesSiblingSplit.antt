-- expect: accept
-- nf: results
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Course-of-values recursion where the match that binds the memo also re-binds matches §11.5 sibling
-- fields (matches §11.5, §11.7; see CourseOfValuesSibling), in the shapes where the
-- sibling is matched FURTHER: between the memo's match and the descendant's (`gD`, `hB`: the call
-- keeps it, written as the clause's own constructor; `hA`: the call varies it), with the siblings
-- left variables (`nq`, `nr`: the call keeps them as they stand; `nm`: beside a call that varies them), and where a sibling's
-- closure would bring ANOTHER argument's memo along and is therefore not taken (`gQ3`). A kept argument is read at the
-- memo's match (lower.rs `structural_call`).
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
abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)
data P : Type 0 where
  pr : ℕ → Bool → P
abbrev one : ℕ
one = suc zero
abbrev two : ℕ
two = suc (suc zero)
abbrev three : ℕ
three = suc two
abbrev four : ℕ
four = suc three
abbrev five : ℕ
five = suc four

abbrev gD : P → ℕ → ℕ
gD (pr m b) zero = zero
gD (pr m true) (suc zero) = zero
gD (pr m true) (suc (suc n)) = gD (pr m true) n
gD (pr m false) (suc zero) = suc zero
gD (pr m false) (suc (suc n)) = gD (pr m false) n

abbrev hB : P → ℕ → ℕ
hB (pr m b) zero = add m (tag b)
hB (pr zero b) (suc zero) = tag b
hB (pr (suc m) b) (suc zero) = suc (suc (tag b))
hB (pr zero b) (suc (suc n)) = hB (pr zero b) n
hB (pr (suc m) b) (suc (suc n)) = suc (hB (pr (suc m) b) n)

abbrev hA : P → ℕ → ℕ
hA (pr m b) zero = tag b
hA (pr m true) (suc zero) = zero
hA (pr m true) (suc (suc n)) = hA (pr m false) n
hA (pr m false) (suc zero) = suc zero
hA (pr m false) (suc (suc n)) = hA (pr m true) n

abbrev nq : P → ℕ → ℕ
nq (pr m b) zero = zero
nq (pr m true) (suc zero) = zero
nq (pr m false) (suc zero) = one
nq (pr m b) (suc (suc n)) = suc (nq (pr m b) n)

abbrev nr : P → ℕ → ℕ
nr (pr m b) zero = zero
nr (pr m true) (suc k) = nr (pr m true) k
nr (pr m false) (suc zero) = one
nr (pr m false) (suc (suc n)) = suc (nr (pr m false) n)

abbrev nm : P → ℕ → ℕ
nm (pr m b) zero = add m (tag b)
nm (pr m b) (suc zero) = add m (tag b)
nm (pr m b) (suc (suc n)) = add (nm (pr (suc m) (not b)) n) (nm (pr m b) n)

abbrev gQ3 : L → ℕ → ℕ
gQ3 nil k = k
gQ3 (cons a nil) k = add a k
gQ3 (cons zero (cons c xs)) zero = zero
gQ3 (cons (suc a) (cons c xs)) zero = a
gQ3 (cons a (cons c xs)) (suc zero) = c
gQ3 (cons a (cons c xs)) (suc (suc n)) = add (gQ3 xs (suc (suc n))) (gQ3 (cons a (cons c xs)) n)

abbrev results : L
results = cons (gD (pr zero true) five) (cons (gD (pr zero false) five) (cons (gD (pr zero false) four) (cons (hB (pr three true) four) (cons (hB (pr three false) five) (cons (hA (pr zero true) two) (cons (hA (pr zero true) four) (cons (hA (pr zero true) three) (cons (hA (pr zero false) five) (cons (nq (pr zero true) five) (cons (nq (pr zero false) five) (cons (nq (pr zero false) four) (cons (nr (pr zero true) five) (cons (nr (pr zero false) five) (cons (nr (pr zero false) four) (cons (nm (pr zero true) four) (cons (nm (pr one false) five) (cons (gQ3 (cons three (cons two (cons one nil))) four) nil)))))))))))))))))
