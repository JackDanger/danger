// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program's MIR between two stages.

ghost { from Rattle.codegen.specs.Crate use Crate };
ghost { from std.List use List };

use codegen::Unit;
use std::marker::Model;

/// A stage that changes nothing copies nothing.
#[derive(Drop)]
pub(crate) enum Units<'a> {
    Given(&'a [Unit]),
    Changed(Vec<Unit>),
}

impl<'a> Model for Units<'a> {
    ghost Value = { List Crate };
    ghost Given = { λ units. units.now };
    ghost Changed = { λ units. units };
}

impl Units<'_> {
    pub(crate) fn as_slice(&self) -> &[Unit]
        ensures { result.now ≡ self.now }
    {
        match self {
            Units::Given(units) => units,
            Units::Changed(units) => units.as_slice(),
        }
    }
}
