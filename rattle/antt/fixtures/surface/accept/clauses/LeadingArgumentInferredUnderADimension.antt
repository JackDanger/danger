-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The recursive calls leave `{A}` to inference with a dimension in the context, so the solved metavariable that stands for it is
-- abstracted over that dimension too. The check that every clause holds (matches §13) must still read it as the clause's
-- own `A`, or each call evaluates the function's eliminator afresh; the evaluator's memory of calls does not work under a dimension.
-- crates/antt/tests/parametrized_clause_check_cost.rs bounds the steps.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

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

abbrev size : {A : Type 0} → Tm A → 𝕀 → ℕ
size (leaf a) i = zero
size (op0 s t) i = plus (size s i) (size t i)
size (op1 s t) i = plus (size s i) (size t i)
size (op2 s t) i = plus (size s i) (size t i)
size (op3 s t) i = plus (size s i) (size t i)
size (op4 s t) i = plus (size s i) (size t i)
size (op5 s t) i = plus (size s i) (size t i)
size (op6 s t) i = plus (size s i) (size t i)
size (op7 s t) i = plus (size s i) (size t i)
size (op8 s t) i = plus (size s i) (size t i)
size (op9 s t) i = plus (size s i) (size t i)
size (op10 s t) i = plus (size s i) (size t i)
size (op11 s t) i = plus (size s i) (size t i)
size (op12 s t) i = plus (size s i) (size t i)
size (op13 s t) i = plus (size s i) (size t i)
size (op14 s t) i = plus (size s i) (size t i)
size (op15 s t) i = plus (size s i) (size t i)
size (op16 s t) i = plus (size s i) (size t i)
size (op17 s t) i = plus (size s i) (size t i)
size (op18 s t) i = plus (size s i) (size t i)
size (op19 s t) i = plus (size s i) (size t i)
size (op20 s t) i = plus (size s i) (size t i)
size (op21 s t) i = plus (size s i) (size t i)
size (op22 s t) i = plus (size s i) (size t i)
size (op23 s t) i = plus (size s i) (size t i)
