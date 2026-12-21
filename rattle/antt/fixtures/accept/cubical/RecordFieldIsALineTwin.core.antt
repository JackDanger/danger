-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/cubical/RecordFieldIs{ALine, AFunctionFromALine, AFunctionIntoALine}.core.antt:
-- the same three programs with the type of lines, the extension type with no faces `Ext (i. A) []`
-- (docs/kernel/extension-types.md §6), where those have a function from 𝕀.
ok1 : (A : Type 0) → Type 0
ok1 = λ A. {f : Ext (i. A) []; a : A}

ok2 : (A : Type 0) → Type 0
ok2 = λ A. {f : Ext (i. A) [] → A; a : A}

ok3 : (A : Type 0) → Type 0
ok3 = λ A. {f : A → Ext (i. A) []; a : A}
