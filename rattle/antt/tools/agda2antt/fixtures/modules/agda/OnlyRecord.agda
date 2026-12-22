-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A file that declares a record with definitions, and nothing else.
module OnlyRecord where

open import Base

record Box : Set where
  constructor box
  field
    inside : ℕ

  once twice thrice : ℕ
  once = inside
  twice = plus inside once
  thrice = plus inside twice
