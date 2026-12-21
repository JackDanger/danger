-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- bench/workload: a 3,000-deep tower of STUCK compositions at a plain data sort,
-- `hcom 0 1 ℕ [] (hcom 0 1 ℕ [] (… y))` with y a variable, built by a let-bound Church numeral and
-- re-traversed when the body is checked. Before birth stamps (one of the evaluator's "Rust
-- specifics") each force of a stuck hcom re-ran the composition, whose data rule forced the cap
-- — the stuck hcom below — to the bottom: Θ(n²), 0.5 s at 3k and 6 s at 10k (release); with
-- them about 1 ms. Not a fixture.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Unit : Type 0 where
  tt : Unit

before : Unit
before = tt

deep : (y : ℕ) → let cN : Type 1 = (N : Type 0) → (N → N) → N → N in
 let cmul : cN → cN → cN = λ a b N s z. a N (b N s) z in
 let c2 : cN = λ N s z. s (s z) in
 let c3 : cN = λ N s z. s (s (s z)) in
 let c5 : cN = λ N s z. s (s (s (s (s z)))) in
 let c10 : cN = cmul c2 c5 in
 let c100 : cN = cmul c10 c10 in
 let c1k : cN = cmul c10 c100 in
 let c3k : cN = cmul c3 c1k in
 let s : ℕ → ℕ = λ x. hcom 0 1 ℕ [] x in
 let v : ℕ = c3k ℕ s y in
 ((px : elim ℕ {1} (λ _. Type 0) Unit (λ _ _. Unit) v) → elim ℕ {1} (λ _. Type 0) Unit (λ _ _. Unit) v)
deep = λ y px. px

after : Unit
after = tt
