-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Module Data.Neg of the library fixture `basic`: an operator the prelude also exports (`¬◌`,
-- which Prim declares `infix 3`), declared here on ℕ with a different fixity, tighter than
-- Data.Nat's `infixl 6 ◌+◌`. App.NegFixity imports it explicitly and must parse by THIS fixity
-- (docs/elaborator/s3-scope-and-resolution.md (9): an explicit import of a spelling the prelude
-- exports shadows the prelude's, and an imported operator's fixity is the import's).
from basic.Data.Nat use ℕ, suc

infix 8 ¬◌
abbrev pub ¬◌ : ℕ → ℕ
¬ n = suc n
