-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A body that shares through `let`, beneath a path constructor's case: the compiler of matches carries the cube's faces through each step's substitution, and
-- a value that is read back as a tree for that doubles with each level. Thirteen levels: deep enough that the value is read back as a graph, and small enough
-- for a program that reads this text as a tree. The cost is held at twenty-four levels by crates/antt/tests/shared_lets_beneath_a_path_case_cost.rs, in a text of its own.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

data T : Type 0 where
  l : ℕ → T
  n2 : T → T → T

f : S¹ → ℕ → T
f base zero = l zero
f base (suc k) =
  let a0 : T = l k in
  let a1 : T = n2 a0 a0 in
  let a2 : T = n2 a1 a1 in
  let a3 : T = n2 a2 a2 in
  let a4 : T = n2 a3 a3 in
  let a5 : T = n2 a4 a4 in
  let a6 : T = n2 a5 a5 in
  let a7 : T = n2 a6 a6 in
  let a8 : T = n2 a7 a7 in
  let a9 : T = n2 a8 a8 in
  let a10 : T = n2 a9 a9 in
  let a11 : T = n2 a10 a10 in
  let a12 : T = n2 a11 a11 in
  let a13 : T = n2 a12 a12 in
  a13
f (loop i) zero = l zero
f (loop i) (suc k) =
  let a0 : T = l k in
  let a1 : T = n2 a0 a0 in
  let a2 : T = n2 a1 a1 in
  let a3 : T = n2 a2 a2 in
  let a4 : T = n2 a3 a3 in
  let a5 : T = n2 a4 a4 in
  let a6 : T = n2 a5 a5 in
  let a7 : T = n2 a6 a6 in
  let a8 : T = n2 a7 a7 in
  let a9 : T = n2 a8 a8 in
  let a10 : T = n2 a9 a9 in
  let a11 : T = n2 a10 a10 in
  let a12 : T = n2 a11 a11 in
  let a13 : T = n2 a12 a12 in
  a13
