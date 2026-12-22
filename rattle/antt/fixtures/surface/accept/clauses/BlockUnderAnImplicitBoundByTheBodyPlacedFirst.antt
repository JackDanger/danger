-- expect: accept
-- nf: use
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (`b` is declared before `a`, since `a ≗ suc b` would else solve `a` by a term over a later
-- argument (matches §7.6, premise 4), and `g`'s `elim` has its motive written (§12.2). So the order of which the words below
-- tell no longer arises; the `where` block under a body that binds an implicit is what is left to hold.)
-- The clause's `where` block is elaborated over the variables of its own left-hand side, (v, b). The statement of the clause has
-- one more, the `{k}` that the body binds, and lays its variables out in dependency order: `a` is solved by `suc b`, so the type of
-- `v` spells `b` and the type of `b` spells `v` (neither depends on the other: `K` ignores its argument), both wait until the
-- types are read in full, and `k`, which waits for nothing, is placed FIRST. So the block's context is no prefix of the statement's,
-- and a helper's name there means the lifted function at the instance of the clause's variables, never "by level"
-- (matches §9.7). Read by level, `go true` was `k`. `f`: `λ {k}.` alone. `g`: with a bare `elim` after it.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

data EqN : ℕ → ℕ → Type 0 where
  rfn : {b : ℕ} → EqN b b

abbrev K : (A : Type 0) → ℕ → Type 0
K A n = A

abbrev f : (b : ℕ) → (a : ℕ) → (v : K ℕ a) → EqN a (suc b) → {k : ℕ} → Vec ℕ k → ℕ
f b a v rfn = λ {k}. λ w. go true
  where
    go : Bool → ℕ
    go true = v
    go false = b

abbrev g : (b : ℕ) → (a : ℕ) → (v : K ℕ a) → EqN a (suc b) → {k : ℕ} → Vec ℕ k → ℕ
g b a v rfn = λ {k} w. elim w as (λ _ _. ℕ) [ vnil ↦ go true | vcons y ys ↦ go false ]
  where
    go : Bool → ℕ
    go true = v
    go false = b

abbrev «use» : ℕ × ℕ × ℕ
«use» =
  ( f zero (suc zero) (suc (suc zero)) rfn vnil
  , g zero (suc zero) (suc (suc zero)) rfn vnil
  , g zero (suc zero) (suc (suc zero)) rfn (vcons zero vnil)
  )
