-- expect: accept
-- nf: out4
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The every-rule tower (TowerEveryRule) eliminated to a value of the parameter type, which
-- forces every coercion the walk left lazy.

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

out : (A : Type 0) (n : ℕ) → E A n → A
out = λ A n e. elim E {0} A (λ _ _. A) (λ n a. a) (λ n a. ⟨_⟩ a) n e

out4 : (A : 𝕀 → Type 0) (a : A 0) (n m : ℕ) (q : Path ℕ n m) (r : Path ℕ n n) (j k : 𝕀) → A 1
out4 = λ A a n m q r (j : 𝕀) (k : 𝕀). out (A 1) m (tower4 A a n m q r j k)
