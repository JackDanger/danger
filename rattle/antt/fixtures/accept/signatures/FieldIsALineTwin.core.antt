-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/signatures/FieldIs{ALine, AFunctionFromALine, AFunctionIntoALine}.core.antt:
-- the same three programs with the type of lines, the extension type with no faces `Ext (i. A) []`
-- (docs/kernel/extension-types.md §6), where those have a function from 𝕀.
data D1 (A : Type 0) : Type 0 where
  mk1 : (Ext (i. A) []) → D1 A

data D2 (A : Type 0) : Type 0 where
  mk2 : (Ext (i. A) [] → A) → D2 A

data D3 (A : Type 0) : Type 0 where
  mk3 : (A → Ext (i. A) []) → D3 A
