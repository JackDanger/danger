// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from RattleLemmas.Tests use IsTrue };

use base::Id;
use std::hash::Hash;

/// The name of an input or a query, such as "the MIR of this function".
pub trait QueryKey: Copy + Eq + Hash {
    /// Keys that compare equal are the same key.
    ghost eq_is_exact: { (a b : Self) → IsTrue (Self-PartialEq.eq a b) → a ≡ b };
}

/// Each key that an engine has seen has a slot, which holds its result.
pub(crate) enum Slot {}

pub(crate) type SlotId = Id<Slot>;
