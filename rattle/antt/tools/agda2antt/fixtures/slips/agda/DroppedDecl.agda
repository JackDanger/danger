-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A record of a module with ONE parameter; DroppedBlock opens it inside a module with two.
module DroppedDecl (Name : Set) where

open import Base

record NameOps : Set where
  field
    pick : Name → Name
