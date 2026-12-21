-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Applied with the parameters swapped, inside a module with parameters of its own.
module Perm (X Y : Set) where

open import Param2 Y X public

inlFn : Y → Either
inlFn = inl

pair : Y → X → Both
pair y = both y
