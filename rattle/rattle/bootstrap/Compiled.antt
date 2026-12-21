-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- The backend's theorem, for the program and the hints of one run of `assemble.sh`.

from Build.Layout use value as hints
from Build.Statics use value as statics
from Build.Whole use value as source
from Prim.Native.Nat use ℕ
from Rattle.link.specs.Loading use file_of
from Rattle.linux.specs.Executable use IsCompiledFrom
from RattleMini.Program use program_of, usual_config
from RattleMiniProof.Link.Claim use file_from
from RattleMiniProof.Theorem use AreComputed, pieces_are_compiled
from std.List use List
from std.Path use refl

pub compiled : (pieces : List (List ℕ))
    → AreComputed source statics hints pieces
    → IsCompiledFrom usual_config (program_of source statics) source.main (file_of (file_from pieces))
compiled pieces = pieces_are_compiled source statics hints pieces refl
