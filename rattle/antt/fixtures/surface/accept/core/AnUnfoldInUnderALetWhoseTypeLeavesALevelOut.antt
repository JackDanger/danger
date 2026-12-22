-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- What `unfold … in` is lifted to is closed over the `let`s that it names, with the levels that were found in their types and values (docs/elaborator/s4-bidirectional-rules.md §4.15).
data N : Type 0 where
  z : N

d : N
d = z

t : Id N d z
t = let g : Id N d z → Id N d z = λ p. p in unfold d in g refl
