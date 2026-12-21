-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two proofs of a double negation are equal (docs/kernel/theory-data.md, E5).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Pf (P : Type 0) : Type 0 where
  holds : ¬ ¬ P

by_refl : (P : Type 0) (h k : Pf P) → Path (Pf P) h k
by_refl P h k = λ i. h

by_a_term : (P : Type 0) (f : Pf P → ℕ) (h k : Pf P) (n : ℕ) → Path ℕ (f h) n → Path ℕ (f k) n
by_a_term P f h k n e = e

found : (P : Type 0) (F : ¬ P → Type 0) (q : ¬ P) → F q → F q
found P F q x = let p : ¬ P = _ in let y : F p = x in y

-- `g y` has no spelling without `y`, so the other side is solved
on_refl : (P : Type 0) (g : ¬ P → ℕ) (n : ℕ) (y : ¬ P) → Id ℕ (g y) n → ℕ
on_refl P g n y refl = zero

turn : {A : Type 0} → ¬ A → ¬ A
turn n a = n a

takes : (F : ¬ ℕ → Type 0) {x : ¬ ℕ} → F (turn x) → ℕ
takes F y = zero

through_a_shut_name : (F : ¬ ℕ → Type 0) (a : ¬ ℕ) → F (turn a) → ℕ
through_a_shut_name F a y = takes F y

under_absurd : (P : ℕ → Type 0) (n : ¬ ¬ ℕ) (h : ¬ ℕ) → P (absurd (n h)) → ℕ
under_absurd P n h p = let k : ¬ ℕ = _ in let q : P (absurd (n k)) = p in zero

-- An argument at a negation that the rest of a lemma names is read off, and is no premise to be proved.
mod _ (P : Type 0) (f : ¬ P → ℕ) (Q R : ℕ → Type 0) (K : (ℕ → ℕ) → Type 0) (w : ℕ → ¬ P) where
  shown_by_a_premise : (n : ℕ) (lemma : (h : ¬ P) → Q (f h) → R zero) → Q (f (w n)) → R zero
  shown_by_a_premise n lemma q = search only (lemma, q)

  shown_under_a_binder : (lemma : (h : ℕ → ¬ P) → K λ n. f (h n)) → K λ n. f (w n)
  shown_under_a_binder lemma = search only lemma

  shown_by_a_hypothesis : (n : ℕ) (lemma : (h : ¬ P) → Q (f h) → R zero) → Q (f (w n)) → R zero
  shown_by_a_hypothesis n lemma q = search

  a_witness : (F : ¬ P → Type 0) → F (w zero) → (d : ℕ) → (n : ℕ) × F (w n)
  a_witness F t d = search

-- Each call of a row has the rule, once it has found nothing by spelling.
mod _ (P : Type 0) (G : ¬ P → Type 0) (p q : ¬ P) (x : G p) (y : G q) (R : G p → Type 0) where
  the_first_call : R y → R (first_of (assumption only y, search only x))
  the_first_call r = r

  by_hlevel : R y → R (first_of (hlevel only y, search only x))
  by_hlevel r = r

  the_last_call : G p
  the_last_call = first_of (search only y, assumption only y)
