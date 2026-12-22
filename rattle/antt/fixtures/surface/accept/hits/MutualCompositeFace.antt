-- expect: accept
-- nf: far
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A composite face in the SECOND declaration of a `mutual` block: the block is one kernel
-- signature with two sorts, and the face's type is the sort of the position it stands at — here
-- sort 1, `Chain A` — not the block's first (docs/kernel/hits.md "Faces"; docs/elaborator/s4
-- §4.12). The far end of `link` is the written composite at `Chain A`, by computation.
mutual
  data Node (A : Type 0) : Type 0 where
    leaf : A → Node A
    wrap : Chain A → Node A
  data Chain (A : Type 0) : Type 0 where
    nil  : Chain A
    link : (n : Node A) (i : 𝕀) → Chain A [ i = 0 ↦ nil | i = 1 ↦ hcom 0 1 nil [ ] ]

abbrev far : (A : Type 0) → Node A → Chain A
far A n = link n 1
