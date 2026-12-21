-- expect: accept
-- nf: fibSeven
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (The inner `elim k` writes its motive: an `elim` on a variable in scope does not refine its
-- goal: matches §12.3.)
-- The course-of-values equipment the elaborator derives for every unindexed, path-constructor-free
-- data type (docs/elaborator/s6 §6.7; GMM, "Eliminating dependent pattern matching", §4.2) is
-- referable as `ℕ.Below`, `ℕ.below`, `ℕ.rec_below` like `ℕ.no_confusion`: `ℕ.Below {κ} P n` is the
-- record of `P` at every number below `n` (`P k × ℕ.Below P k` at `suc k`, `Unit {κ}` at
-- `zero`), `ℕ.below` builds it from a step function and `ℕ.rec_below` is recursion through it. So
-- bench/surface/nat-rec.antt's `fib` and `double`, written there over a hand-made `Below`, check here over
-- the derived one with the same projections `.0` (the nearest smaller value) and `.1.0` (the one
-- below that), and `fibSeven` computes to 13.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero    n = n
add (suc m) n = suc (add m n)

abbrev double : ℕ → ℕ
double = ℕ.rec_below {0} (λ _. ℕ) (elim [ zero ↦ λ _. zero | suc k ↦ λ b. suc (suc b.0) ])

abbrev fib : ℕ → ℕ
fib = ℕ.rec_below {0} (λ _. ℕ) (elim
  [ zero  ↦ λ _. zero
  | suc k ↦ elim k as (λ k'. ℕ.Below {0} (λ _. ℕ) (suc k') → ℕ)
      [ zero  ↦ λ _. suc zero
      | suc j ↦ λ b. add b.1.0 b.0 ] ])

-- the memo type unfolds by computation: at `suc (suc zero)` it is `P one` beside the memo at `one`
abbrev memoAtTwo : (P : ℕ → Type 0) → P (suc zero) → P zero → ℕ.Below {0} P (suc (suc zero))
memoAtTwo P p1 p0 = (p1 , (p0 , tt))

-- `ℕ.below` is what `ℕ.rec_below` consults: its head component at `suc n` IS the recursion at `n`
abbrev belowHead : (n : ℕ) → Id {0} ℕ (ℕ.below {0} (λ _. ℕ) (λ m _. m) (suc n)).0 n
belowHead n = refl

abbrev seven : ℕ
seven = suc (suc (suc (suc (suc (suc (suc zero))))))

abbrev fibSeven : ℕ
fibSeven = fib seven

abbrev doubledTwo : Id {0} ℕ (double (suc (suc zero))) (suc (suc (suc (suc zero))))
doubledTwo = refl
