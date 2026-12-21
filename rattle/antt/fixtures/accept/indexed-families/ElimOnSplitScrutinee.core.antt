-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The eliminator of an indexed family applied to a term-level SPLIT scrutinee, under the
-- disjunction that makes the split total. Both the index matching of each branch's constructor
-- — at a different-looking but branch-convertible index, p @ i under i = 0 resp. i = 1 — and ι go
-- branch by branch (docs/kernel/cubical.md: a premise under a disjunctive hypothesis is checked
-- once per clause, and "within a branch every well-typed term-level split reduces";
-- docs/soundness-ledger.md I9: "conversion under a disjunctive theory is conversion in every
-- branch"). `agrees` pins that the eliminator's value is the branchwise answer.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)
data Unit : Type 0 where
  tt : Unit

len : (n : ℕ) → Vec Unit n → ℕ
len = λ n v. elim Vec {0} Unit (λ _ _. ℕ) zero (λ m x xs ih. suc ih) n v

-- p : a path in ℕ from zero to suc zero cannot exist closed, but as a hypothesis it types
onEnds : (p : Path ℕ zero (suc zero)) (i : 𝕀) → [(i = 0) ∨ (i = 1)] → Vec Unit (p @ i)
onEnds = λ p (i : 𝕀). λ [(i = 0) ∨ (i = 1)]. [ i = 0 ↦ vnil | i = 1 ↦ vcons zero tt vnil ]

measure : (p : Path ℕ zero (suc zero)) (i : 𝕀) → [(i = 0) ∨ (i = 1)] → ℕ
measure = λ p (i : 𝕀). λ [(i = 0) ∨ (i = 1)]. len (p @ i) (onEnds p i *)

-- and its value agrees with the branchwise answer
agrees : (p : Path ℕ zero (suc zero)) (i : 𝕀) → [(i = 0) ∨ (i = 1)]
       → Path ℕ (measure p i *) ([ i = 0 ↦ zero | i = 1 ↦ suc zero ])
agrees = λ p (i : 𝕀). λ [(i = 0) ∨ (i = 1)]. ⟨_⟩ measure p i *
