-- expect: accept
-- nf: probe
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A function whose matched type has a parameter takes that parameter before it binds its root
-- eliminator (docs/elaborator/s6 "the root eliminator is bound once"), so each application of it
-- evaluates the eliminator anew. The check that every clause holds (matches §13) therefore binds the function
-- at the clause's own leading arguments once, for the left-hand side and for the recursive calls at
-- those arguments: conversion then meets the eliminator's motive and cases by identity. Without
-- that, each recursive call compared all 24 cases, and the check cost the square of the number of clauses
-- (crates/antt/tests/parametrized_clause_check_cost.rs bounds it).
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data T (A : Type 0) : Type 0 where
  c0 : T A
  c1 : A → T A → T A → T A
  c2 : A → T A → T A → T A
  c3 : A → T A → T A → T A
  c4 : A → T A → T A → T A
  c5 : A → T A → T A → T A
  c6 : A → T A → T A → T A
  c7 : A → T A → T A → T A
  c8 : A → T A → T A → T A
  c9 : A → T A → T A → T A
  c10 : A → T A → T A → T A
  c11 : A → T A → T A → T A
  c12 : A → T A → T A → T A
  c13 : A → T A → T A → T A
  c14 : A → T A → T A → T A
  c15 : A → T A → T A → T A
  c16 : A → T A → T A → T A
  c17 : A → T A → T A → T A
  c18 : A → T A → T A → T A
  c19 : A → T A → T A → T A
  c20 : A → T A → T A → T A
  c21 : A → T A → T A → T A
  c22 : A → T A → T A → T A
  c23 : A → T A → T A → T A
  c24 : A → T A → T A → T A

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev size : (A : Type 0) → T A → ℕ
size A c0 = zero
size A (c1 x l r) = suc (plus (size A l) (size A r))
size A (c2 x l r) = suc (plus (size A l) (size A r))
size A (c3 x l r) = suc (plus (size A l) (size A r))
size A (c4 x l r) = suc (plus (size A l) (size A r))
size A (c5 x l r) = suc (plus (size A l) (size A r))
size A (c6 x l r) = suc (plus (size A l) (size A r))
size A (c7 x l r) = suc (plus (size A l) (size A r))
size A (c8 x l r) = suc (plus (size A l) (size A r))
size A (c9 x l r) = suc (plus (size A l) (size A r))
size A (c10 x l r) = suc (plus (size A l) (size A r))
size A (c11 x l r) = suc (plus (size A l) (size A r))
size A (c12 x l r) = suc (plus (size A l) (size A r))
size A (c13 x l r) = suc (plus (size A l) (size A r))
size A (c14 x l r) = suc (plus (size A l) (size A r))
size A (c15 x l r) = suc (plus (size A l) (size A r))
size A (c16 x l r) = suc (plus (size A l) (size A r))
size A (c17 x l r) = suc (plus (size A l) (size A r))
size A (c18 x l r) = suc (plus (size A l) (size A r))
size A (c19 x l r) = suc (plus (size A l) (size A r))
size A (c20 x l r) = suc (plus (size A l) (size A r))
size A (c21 x l r) = suc (plus (size A l) (size A r))
size A (c22 x l r) = suc (plus (size A l) (size A r))
size A (c23 x l r) = suc (plus (size A l) (size A r))
size A (c24 x l r) = suc (plus (size A l) (size A r))

abbrev probe : ℕ
probe = size ℕ (c3 zero (c1 zero c0 c0) (c24 zero c0 c0))
