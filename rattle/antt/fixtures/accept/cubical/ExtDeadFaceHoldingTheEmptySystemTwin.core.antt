-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A clause that can never hold changes nothing in a live face (docs/kernel/extension-types.md §1, §3).

ok : (A : Type 0) (a : A) → Ext (i. A) [i = 0 ∨ (i = 0 ∧ i = 1) ↦ a] → Ext (i. A) [i = 0 ↦ a]
ok = λ A a e. e
