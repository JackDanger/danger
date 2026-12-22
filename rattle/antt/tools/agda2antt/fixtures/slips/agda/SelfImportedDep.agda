-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- a module with a submodule called 'self' for SelfImported to import: its 'a' is spelled 'self-a'
module SelfImportedDep where

open import Base

module self where
  a : ℕ
  a = suc (suc zero)
