-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/signatures/DataParamLevel.core.antt (docs/kernel/signatures.md R6: only field types,
-- infinitary domains and index types must fit the sort's universe): a large parameter that no field
-- uses is fine, and so is one used by a field when the sort's universe is large enough for it.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Phantom (X : Type 1) : Type 0 where
  ph : Phantom X

data Box (X : Type 1) : Type 1 where
  mk : X → Box X

b : Box (Type 0)
b = mk ℕ
