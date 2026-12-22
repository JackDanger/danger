-- expect: accept
-- nf: method
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The parametrized twin of FcoeInBoundary.core.antt: with a parameter A, the fcoe face's line must
-- write the sort at EXACTLY the declaration's own parameter (docs/kernel/signatures.md R3,
-- checked through the line's extra binder), and the dependent reading instantiates the motive
-- past the parameter. `method` is the glue method's type as the eliminator derives it,
-- written by hand and checked against the derived one by `ind`.

data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data E (A : Type 0) : ℕ → Type 0 where
  pt   : (n : ℕ) → A → E A n
  glue : (n : ℕ) (q : Path ℕ n n) (a : A) (x : E A n) (i : 𝕀) → E A n
           [i = 0 ↦ x | i = 1 ↦ fcoe 0 1 (z. E A (q @ z)) x]

method : (A : Type 0) (P : (n : ℕ) → E A n → Type 0) → Type 0
method = λ A P. (n : ℕ) (q : Path ℕ n n) (a : A) (x : E A n) (hx : P n x)
  → PathP (i. P n (glue A n q a x i)) hx (coe 0 1 (w. P (q @ w) (fcoe 0 w (z. E A (q @ z)) x)) hx)

ind : (A : Type 0) (P : (n : ℕ) → E A n → Type 0)
    → ((n : ℕ) (a : A) → P n (pt n a)) → method A P → (n : ℕ) (e : E A n) → P n e
ind = λ A P mpt mglue n e. elim E {0} A P mpt mglue n e
