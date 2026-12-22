-- expect: accept
-- nf: t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Module App.NegFixity: `¬◌` is Data.Neg's (the explicit import shadows the prelude's `¬◌`)
-- and takes Data.Neg's fixity `infix 8` with it, so in `two + ¬ two` the prefix `¬` is
-- tighter than Data.Nat's `◌+◌` (`infixl 6`) and may begin its right operand: five. Under the
-- prelude's `infix 3` a prefix `¬` cannot begin an operand of the tighter `◌+◌` and the file is
-- refused — which is what a checker does that keeps the prelude's fixity for a name the prelude
-- no longer denotes, against docs/elaborator/s3-scope-and-resolution.md (9): "an imported
-- operator's fixity is the import's".
from basic.Data.Nat use ℕ, ◌+◌, two
from basic.Data.Neg use ¬◌

abbrev t : ℕ
t = two + ¬ two
