-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Two faces of a system in a closed declaration: they are compared where both hold, in a context that binds nothing. The code that compares them also words a tube's
-- refusal, for which it looks at the tube's binder: it must not look for one here.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

T : Type 0
T = [ 0 = 0 ↦ ℕ | 1 = 1 ↦ ℕ ]
