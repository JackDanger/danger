// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks `main`'s signature.

ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.backend.specs.Internal use SuitsMain };
ghost { from RattleLemmas.Tests use IsTrue };

use base::ItemId;
use codegen::{Named, Unit, returns_status};
use mir::PackedFunction;

/// The link checks only the signature of the last `main`.
pub(crate) fn crates_suit(crates: &[Unit], main: ItemId) -> bool
    ensures { IsTrue result → Every (λ it. Every (SuitsMain main) it.functions) crates.now }
{
    for unit in crates {
        if !functions_suit(unit.functions(), main) {
            return false;
        }
    }
    true
}

fn functions_suit(functions: &[Named<PackedFunction>], main: ItemId) -> bool
    ensures { IsTrue result → Every (SuitsMain main) functions.now }
{
    for named in functions {
        if !suits(named, main) {
            return false;
        }
    }
    true
}

fn suits(named: &Named<PackedFunction>, main: ItemId) -> bool
    ensures { IsTrue result → SuitsMain main named.now }
{
    named.id().to_bits() != main.to_bits() || returns_status(&named.item().get())
}
