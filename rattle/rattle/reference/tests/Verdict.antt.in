-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- run.sh adds a case's source to this, and evaluates it beside stage 0's own modules.

from Build.Crate_declared use value as last_library
from Build.Every use value as every
from Prim.Native.String use ◌++◌
from RattleReference.Names.Crates use Crate, add_crate
from RattleReference.Names.Items use since
from RattleReference.Prelude use String, Text, [], accepted, refused, text, try_flat_map, ◌>>=◌, ◌∷◌
from RattleReference.Prelude.Failures use Failure
from RattleReference.Program.Definitions use define
from RattleStage0 use items_of

abbrev verdict : (source : Text) → String
verdict source =
    let library = items_of every.earlier last_library in
    let crate : Crate = record {
      name = text "app";
      dependencies = [ text "std", text "declared" ];
      files = [ ([], source) ];
    } in
    elim ((add_crate library crate >>= λ items. try_flat_map (since library.count items) (define items)) tt) [
      | accepted _ ↦ "valid"
      | refused (Failure.invalid reason) ↦ "invalid: " ++ reason
      | refused (Failure.undecided reason) ↦ "undecided: " ++ reason
      | refused Failure.no_fuel ↦ "no_fuel"
      | refused _ ↦ "internal_error"
    ]

abbrev pub value : String
