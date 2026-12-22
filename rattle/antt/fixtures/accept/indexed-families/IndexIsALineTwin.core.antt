-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/indexed-families/IndexIs{ALine, AFunctionFromALine, AFunctionIntoALine}.core.antt:
-- the same three declarations with the type of lines, the extension type with no faces `Ext (i. A) []`
-- (docs/kernel/extension-types.md §6), where those have a function from 𝕀.
data X1 (A : Type 0) : (Ext (i. A) []) → Type 0 where

data X2 (A : Type 0) : (Ext (i. A) [] → A) → Type 0 where

data X3 (A : Type 0) : (A → Ext (i. A) []) → Type 0 where
