-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A copied type used short of its parameters: passed as a function.
module Short where

open import Base
import Through

ListOf : Set → Set
ListOf = Through.List

n1 : ListOf ℕ
n1 = Through._∷_ zero Through.[]
