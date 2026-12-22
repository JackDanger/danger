-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- One extension type of two dimensions has their diagonal for a face (docs/kernel/theory.md, row P4), and an
-- extension type inside another has faces over its own dimension.

good : (A : Type 0) (u : A) → Type 0
good = λ A u. Ext (i j. A) [j = i ↦ u]

nested : (A : Type 0) (u : A) → Type 0
nested = λ A u. Ext (i. Ext (j. A) [j = 0 ↦ u]) []
