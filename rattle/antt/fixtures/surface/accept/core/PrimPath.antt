-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- When the kernel holds a path type unfolded, antt prints it as `Path A a b`. This file brings in
-- no library and still reads that word. It converts with the extension type both ways, `Prim.Path` names it too, and
-- a proof of `IsProp A` gives a `Path A x y`.
data N : Type 0 where
  z : N
  s : N → N

abbrev stays : (a : N) → Path N a a
stays a = λ _. a

abbrev to-extension : (a b : N) → Path N a b → (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]
to-extension a b p = p

abbrev from-extension : (a b : N) → ((i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]) → Prim.Path N a b
from-extension a b p = p

abbrev a-proposition's-paths : (A : Type 0) → IsProp A → (x y : A) → Path A x y
a-proposition's-paths A h x y = h x y
