-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A copy of a data type with no constructors: nothing in Agda's reflected syntax says what it
-- copies, so the copy and the original are emitted as two types (the converter's report names
-- the pair). To Agda they are one type; nothing here relies on that.
module EmptyCopy where

open import Base
import Param
open Param ℕ

pick : Param.Empty ℕ → Empty → Empty
pick a b = b
