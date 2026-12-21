-- expect: accept
-- nf: tower4
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- One total-space coercion walk through every rule of CH Fig. 8 in turn: an fcoe (rule 2) over
-- an fhcom (rule 1, whose cap continues the walk and whose tube starts its own) over an fcoe
-- (rule 2) over a path constructor away from its faces (rule 4).

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data E (A : Type 0) : ℕ → Type 0 where
  pt : (n : ℕ) → A → E A n
  lp : (n : ℕ) (a : A) (i : 𝕀) → E A n [i = 0 ↦ pt n a | i = 1 ↦ pt n a]

tower4 : (A : 𝕀 → Type 0) (a : A 0) (n m : ℕ) (q : Path ℕ n m) (r : Path ℕ n n) (j k : 𝕀) → E (A 1) m
tower4 = λ A a n m q r (j : 𝕀) (k : 𝕀).
  coe 0 1 (z. E (A z) m)
    (fcoe 0 1 (y. E (A 0) (q @ y))
      (hcom 0 1 (E (A 0) n)
         [j = 0 ↦ w. fcoe 0 1 (y. E (A 0) (r @ y)) (lp (A 0) n a k)]
         (fcoe 0 1 (y. E (A 0) (r @ y)) (lp (A 0) n a k))))
