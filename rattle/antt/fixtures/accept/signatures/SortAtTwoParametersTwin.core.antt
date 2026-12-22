-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The two parameters are equal once the identity function is applied.

data List (A : Type 0) : Type 0 where
  nil  : List A
  cons : A → List A → List A

ok : (A : Type 0) → List A → List ((the (Type 0 → Type 0) (λ X. X)) A)
ok = λ A l. l
