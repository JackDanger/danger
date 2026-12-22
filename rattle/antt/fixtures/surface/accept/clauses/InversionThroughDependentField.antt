-- expect: accept
-- nf: inv-test
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Inversion through a constructor with a DEPENDENT field, by matching two derivations at once
-- (to show that a run has one result): the second match's index
-- is the first's `ask s k`, so each case is a rule-3 node whose equations go through `ask`'s
-- injectivity with `k`'s type depending on `s` — matches §7.7 solves them through `Prim.tr`, and the
-- re-bound hypotheses and the goal would carry the transports at `refl` unless simplified
-- (matches §7.7, clauses/lower/simp.rs). The body's implicits close over those types;
-- crates/antt/tests/inversion_dependent_field_cost.rs bounds what that costs.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data G (S : Type 0) (T : S → Type 0) : Type 0 where
  ret : ℕ → G S T
  ask : (s : S) → (T s → G S T) → G S T

-- "g yields n": ret n yields n; ask s k yields what k t yields, for the one t the oracle f gives
data R (S : Type 0) (T : S → Type 0) (f : (s : S) → T s) : G S T → ℕ → Type 0 where
  rRet : (n : ℕ) → R S T f (ret n) n
  rAsk : (s : S) (k : T s → G S T) {n : ℕ} → R S T f (k (f s)) n → R S T f (ask s k) n

-- a lemma with implicits for the body to apply (each implicit closes over the case's context)
abbrev cong-id : {n m : ℕ} → Path ℕ n m → Path ℕ n m
cong-id p = p

mod _ {S : Type 0} {T : S → Type 0} {f : (s : S) → T s} where
  abbrev inv : {g : G S T} {n m : ℕ} → R S T f g n → R S T f g m → Path ℕ n m
  inv (rRet n) (rRet _) = λ _. n
  inv (rAsk s k r) (rAsk _ _ r') = cong-id (inv r r')

data Unit' : Type 0 where
  u : Unit'

abbrev r0 : R Unit' (λ _. ℕ) (λ _. zero) (ret zero) zero
r0 = rRet zero

abbrev inv-test : Path ℕ zero zero
inv-test = inv r0 r0
