// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names the passes that can refuse a function.

ghost { from Rattle.refusal.types use Outcome };
ghost { from RattleLemmas.Results use IsOk };
ghost { from RattleLemmas.Tests use IsTrue };

use refusal::Outcome;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    Lower,
    Simplify,
    Expand,
    Select,
    Allocate,
    CheckAllocation,
}

pub fn check(pass: Pass, outcome: Outcome) -> Result<(), Pass>
    ensures { IsOk result → outcome ≡ Outcome.Ok }
{
    if is_ok(outcome) { Ok(()) } else { Err(pass) }
}

pub fn is_ok(outcome: Outcome) -> bool
    ensures { IsTrue result → outcome ≡ Outcome.Ok }
{
    matches!(outcome, Outcome::Ok)
}
