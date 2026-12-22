-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The assembler's fragments as data. `generate.sh` copies the runtime's specs over these names, so
-- that what describes a routine's code also lists it.

from Prim.Native.Nat use ℕ
from Rattle.assembler.specs.Instructions use Instruction, RelativeOp
from Rattle.object.types use symbol-Symbol as Symbol
from std.Bool use Bool

abbrev pub Label : Type 0
Label = ℕ

pub data Fragment : Type 0 where
  Nothing : Fragment
  Then : Fragment → Fragment → Fragment
  When : Bool → Fragment → Fragment
  Is : Instruction → Fragment
  WithLabel : (Label → Fragment) → Fragment
  Binds : Label → Fragment
  RefersToLabel : RelativeOp → Label → Fragment
  RefersToSymbol : RelativeOp → Symbol → Fragment

infixr 20 ◌▹◌
pattern abbrev pub ◌▹◌ : Fragment → Fragment → Fragment
first ▹ rest = Then first rest
