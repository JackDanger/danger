-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A polymorphic function by clauses whose recursive calls leave both type arguments to inference, the usual way to write a fold.
-- Only `A`, the matched type's parameter, comes before the function's eliminator; `B` is bound by its motive. The check that every
-- clause holds (matches §13) lets the left-hand side and the calls at the clause's own leading arguments share one
-- evaluation of that eliminator. An inferred argument stands as a solved metavariable applied to the whole context, the function's
-- own entry included: that entry is no call, and must not keep the calls beside it from being shared.
-- crates/antt/tests/parametrized_clause_check_cost.rs bounds the steps.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tm (A : Type 0) : Type 0 where
  leaf : A → Tm A
  op0 : Tm A → Tm A → Tm A
  op1 : Tm A → Tm A → Tm A
  op2 : Tm A → Tm A → Tm A
  op3 : Tm A → Tm A → Tm A
  op4 : Tm A → Tm A → Tm A
  op5 : Tm A → Tm A → Tm A
  op6 : Tm A → Tm A → Tm A
  op7 : Tm A → Tm A → Tm A
  op8 : Tm A → Tm A → Tm A
  op9 : Tm A → Tm A → Tm A
  op10 : Tm A → Tm A → Tm A
  op11 : Tm A → Tm A → Tm A
  op12 : Tm A → Tm A → Tm A
  op13 : Tm A → Tm A → Tm A
  op14 : Tm A → Tm A → Tm A
  op15 : Tm A → Tm A → Tm A
  op16 : Tm A → Tm A → Tm A
  op17 : Tm A → Tm A → Tm A
  op18 : Tm A → Tm A → Tm A
  op19 : Tm A → Tm A → Tm A
  op20 : Tm A → Tm A → Tm A
  op21 : Tm A → Tm A → Tm A
  op22 : Tm A → Tm A → Tm A
  op23 : Tm A → Tm A → Tm A

abbrev size : {A B : Type 0} → (A → B) → (ℕ → B → B → B) → ℕ → Tm A → B
size f g d (leaf a) = f a
size f g d (op0 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op1 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op2 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op3 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op4 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op5 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op6 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op7 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op8 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op9 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op10 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op11 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op12 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op13 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op14 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op15 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op16 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op17 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op18 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op19 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op20 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op21 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op22 s t) = g (suc d) (size f g d s) (size f g d t)
size f g d (op23 s t) = g (suc d) (size f g d s) (size f g d t)
