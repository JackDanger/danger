-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- (see Dir.User: a record named like its directory, and NO variable of that name anywhere)
module Own.Decl where

open import Base

record Own : Set where
  constructor mkOwn
  field
    amount : ℕ

get : Own → ℕ
get o = Own.amount o
