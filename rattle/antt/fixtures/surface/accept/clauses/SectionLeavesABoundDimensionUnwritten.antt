-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- `fchain c` leaves the dimension unwritten. A call is a function of all the arguments that the clauses leave to the right-hand side: it is served as
-- `λ i. …`, at the declared type `(i : 𝕀) → ℕ` (matches §11.8, step 4). Nothing is converted between a line and a function
-- here. Guards against a refusal as `NotStructural`. η-expanded:
-- SectionLeavesABoundDimensionUnwrittenTwin.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

mutual
  data Node : Type 0 where
    leaf : ℕ → Node
    wrap : Chain → Node
  data Chain : Type 0 where
    nil : Chain
    cons : Node → Chain → Chain

abbrev mutual
  fnode : Node → (i : 𝕀) → ℕ
  fnode (leaf n) = λ i. n
  fnode (wrap c) = λ i. fchain c i
  fchain : Chain → (i : 𝕀) → ℕ
  fchain nil = λ i. zero
  fchain (cons n c) = fchain c
