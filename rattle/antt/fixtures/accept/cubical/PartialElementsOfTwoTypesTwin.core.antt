-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Under i = 0 the system of types is A (docs/kernel/cubical.md "The judgmental layer", "a system of types").

ok : (A B : Type 0) (i : 𝕀) → ([i = 0] → A) → ([i = 0] → [i = 0 ↦ A])
ok = λ A B (i : 𝕀) u. u
