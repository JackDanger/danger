// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the contracts that a step is given reach the steps after it.

use crate::Prover;
use antt::Later;
use base::Name;

#[derive(Clone, Copy)]
pub(crate) enum Step<'a> {
    Contracts,
    /// Of this crate.
    Theorem(&'a str),
    Trial,
    Typing,
}

impl Prover {
    /// Each step has the standard library's contracts, and a verdict has each crate's from its theorem.
    #[never_panics]
    pub(super) fn reaches_later(&self, krate: &Name, step: Step<'_>) -> Later {
        match step {
            Step::Theorem(own) if own == krate.as_str() => Later::PassedOn,
            Step::Contracts if !self.library.contains(krate) => Later::Carried,
            _ => Later::Shared,
        }
    }
}
