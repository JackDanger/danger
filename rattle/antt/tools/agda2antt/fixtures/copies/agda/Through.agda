-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- Re-exports Param's contents from a module with a parameter of its own: applying Through
-- copies the copies.
module Through (A : Set) where

open import Param A public
