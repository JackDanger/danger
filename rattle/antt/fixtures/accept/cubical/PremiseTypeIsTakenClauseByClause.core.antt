-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The type at which an agreement premise checks or compares is the type as it is ON THAT CLAUSE (docs/kernel/cubical.md
-- "Agreement premises"). `P @ i` is `One` where i = 0 and `Bool` where i = 1. `One` has one element
-- (η at a record with no fields, docs/kernel/core.md "records"), so where i = 0 the variables x and y agree, and where
-- i = 1 the component b is a Bool. A face of two clauses, `i = 0 ∨ i = 1`, must therefore take the type clause by clause:
-- with the first clause's type for both, b would be checked at One.

data Bool : Type 0 where
  true : Bool
  false : Bool

record One : Type 0 where

-- an hcom's tubes are checked at its type, held to the cap and to each other, clause by clause
tubesAtTheTypeOnEachClause : (P : Path (Type 0) One Bool) (x y : One) (b : Bool) (i : 𝕀) (q : Ext (i. P @ i) [ i = 0 ↦ x | i = 1 ↦ b ]) → P @ i
tubesAtTheTypeOnEachClause = λ P x y b (i : 𝕀) q. hcom 0 1 (P @ i) [ i = 0 ∨ i = 1 ↦ z. [ i = 0 ↦ y | i = 1 ↦ b ] | i = 0 ↦ z. x ] (q @ i)

-- an extension type's face is checked at the family, clause by clause
faceAtTheFamilyOnEachClause : (P : Path (Type 0) One Bool) (x : One) (b : Bool) → Ext (i. P @ i) [ i = 0 ∨ i = 1 ↦ [ i = 0 ↦ x | i = 1 ↦ b ] ] → Bool
faceAtTheFamilyOnEachClause = λ P x b s. true

-- two faces are held to each other at the family where both hold
facesAgreeAtTheFamilyWhereBothHold : (P : Path (Type 0) One Bool) (x y : One) (b : Bool) → Ext (i. P @ i) [ i = 0 ∨ i = 1 ↦ [ i = 0 ↦ x | i = 1 ↦ b ] | i = 0 ↦ y ] → Bool
facesAgreeAtTheFamilyWhereBothHold = λ P x y b s. true
