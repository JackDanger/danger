-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The nearby text that is well typed.

data B : Type 0 where
  tt : B
  ff : B

data T : B → Type 0 where
  sq : (x : T tt) → (y : T tt) → (i : 𝕀) → T tt [i = 0 ↦ x | i = 1 ↦ y]
