// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How an implicit place of a declared telescope is determined (spec §4.11), as a row keeps it. `antt_refiner` finds it out.

pub use antt_text::copy::Told;

/// How an implicit position of a declared telescope is determined (spec §4.11, §5.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// by a later explicit argument's type: inferred wherever the name is applied to it
    ByArguments(Told),
    /// only by the result type: inferred where the application is checked against a type,
    /// reported where it is synthesized
    ByResult,
}

impl How {
    /// for a position that was not examined
    pub const UNKNOWN: Option<How> = Some(How::ByArguments(Told::BY_NONE));
}

/// The later positions that tell an implicit with this verdict; none unless it is by arguments.
pub(crate) fn told_by(how: Option<How>) -> Told {
    match how {
        Some(How::ByArguments(told)) => told,
        _ => Told::BY_NONE,
    }
}

/// [`told_by`] of the last `own` positions of a telescope. (A declaration in a `module _` block is examined with the blocks' parameters in front, and inside the block its name takes its own positions alone.)
pub(crate) fn told_among_the_last(how: &[Option<How>], own: usize) -> Vec<Told> {
    let before = how.len().saturating_sub(own);
    how[before..].iter().copied().map(told_by).collect()
}
