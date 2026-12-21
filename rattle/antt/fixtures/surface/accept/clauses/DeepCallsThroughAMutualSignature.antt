-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A call may descend more than one constructor deep through the sorts of a `mutual` signature (matches 11.4, 11.9.6).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Opt : Type 0 where
  none : Opt
  some : ℕ → Opt

abbrev has : Opt → ℕ
has none = zero
has (some p) = suc zero

mutual
  data Chain : Type 0 where
    link : ℕ → Next → Chain

  data Next : Type 0 where
    last : Next
    next : Chain → Next

abbrev len : Chain → ℕ
len (link x last) = zero
len (link x (next c)) = suc (len c)

len-step : (x : ℕ) (c : Chain) → Id ℕ (len (link x (next c))) (suc (len c))
len-step x c = refl

mod _ {ℓ} (A : Type ℓ) where
  mutual
    data Expr : Type ℓ where
      num : A → Expr
      block : (n : ℕ) → Stmts n → Expr

    data Stmt : Type ℓ where
      ret : (o : Opt) → Exprs (has o) → Stmt
      each : (ℕ → Expr) → Stmt

    data Stmts : ℕ → Type ℓ where
      end : Stmts zero
      more : {n : ℕ} → Stmt → Stmts n → Stmts (suc n)

    data Exprs : ℕ → Type ℓ where
      nil : Exprs zero
      cons : {n : ℕ} → Expr → Exprs n → Exprs (suc n)

abbrev mutual
  value : Expr ℕ → ℕ
  value (num x) = x
  value (block n k) = run n k

  run : (n : ℕ) → Stmts ℕ n → ℕ
  run _ end = zero
  run _ (more (ret none nil) k) = run _ k
  run _ (more (ret (some p) (cons u nil)) k) = value u
  run _ (more (each g) k) = suc (other (g zero))

  other : Expr ℕ → ℕ
  other (num x) = zero
  other (block n k) = run n k

runs : (x : ℕ) → Id ℕ (value (block (suc (suc zero)) (more (ret none nil) (more (ret (some x) (cons (num x) nil)) end)))) x
runs x = refl

through-a-function : (g : ℕ → Expr ℕ) → Id ℕ (run (suc zero) (more (each g) end)) (suc (other (g zero)))
through-a-function g = refl

-- on an argument that is not matched first
abbrev later : ℕ → Chain → ℕ
later zero (link x last) = zero
later zero (link x (next c)) = later (suc zero) c
later (suc n) (link x last) = x
later (suc n) (link x (next c)) = later (suc (suc n)) c

named : Chain → Type 0
named = Chain.Below (λ _. ℕ) (λ _. ℕ)
