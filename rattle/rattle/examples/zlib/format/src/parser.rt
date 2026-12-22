// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A parser takes from the front of its input, and gives `None` if that is wrong or ends early.

ghost { use Rattle.format.specs.Parser as twin };
ghost { from Rattle.format.specs.Parser use ◌leaving◌ };

pub fn require(holds: bool) -> Option<()>
    ensures { (input : List ℕ) → result leaving input ≡ twin.require holds input }
{
    if holds { Some(()) } else { None }
}
