// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where conversion answered "different", as a refusal shows it.

use crate::message::Part;

/// What the second telling leaves of a mismatch: the judgment at which conversion answered "different".
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Pointed {
    /// the two sides, expected and found, if both can be read: neither is too long, or holds what no author writes
    /// ([`super::shows::Elab::could_be_written`])
    pub pair: Option<(Part, Part)>,
    /// The binders that conversion went under on its way to the pair, as one writes them after a `λ`: `(n : ℕ) (b : Box n)`. The pair is printed
    /// beneath them, and the place that the refusal points to does not bind them. Their names alone, `n b`, where a type among them
    /// cannot be written whole, or shows a variable that the text does not name at that place. Empty: neither half shows one of them, or there is no pair.
    pub beneath: String,
    /// the same for the sentence: the names alone where the types take too many bytes; a type that shows such a variable stays
    pub beneath_said: String,
    /// the variables of the refusal's own context that the pair shows and the text does not name there, by the names that they are shown by
    pub unnamed: Vec<String>,
    /// the abstract definitions that the two are stuck on, if they are: they do not unfold there
    pub stuck_on: Vec<String>,
    /// No `unfolding` line can help: neither half is stuck, conversion met nothing stuck on a definition on its way, and the run asked for no body that a line could open.
    pub for_good: bool,
}
