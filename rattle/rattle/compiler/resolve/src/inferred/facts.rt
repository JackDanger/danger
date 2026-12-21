// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.resolve.specs.Arities use AreWithin };
ghost { from RattleLemmas.Quantifiers use All };

use super::variance::Variances;
use base::ItemId;
use types::{Contents, DropUse, GhostParameter, Outlives, Ty};

/// A type of its item's table, mostly a parameter or an associated type, and what is needed of it.
pub(crate) type Condition = (Ty, Need);

#[derive(Clone, Copy, PartialEq)]
pub(crate) struct Need {
    pub(crate) trait_id: ItemId,
    /// If it is needed of a witness, the associated type that has to implement the trait. The table may
    /// lack that type.
    pub(crate) part: Option<u32>,
}

impl Need {
    pub(super) fn to_implement(trait_id: ItemId) -> Self {
        Need {
            trait_id,
            part: None,
        }
    }
}

/// Whether a type has a marker trait, and on what conditions.
#[derive(Drop, PartialEq)]
pub(crate) struct Rule {
    pub(crate) marker: ItemId,
    pub(crate) holds: bool,
    pub(crate) conditions: Vec<Condition>,
}

#[derive(Drop, PartialEq)]
pub(crate) struct Facts {
    pub(crate) id: ItemId,
    /// Its place among the crate's types.
    pub(crate) index: usize,
    /// How many of each its item has.
    pub(super) lifetimes: usize,
    pub(super) parameters: usize,
    pub(super) types: u32,

    pub(crate) variances: Variances,
    pub(super) outlives: Vec<Outlives>,
    pub(super) drop_uses: Vec<DropUse>,
    pub(crate) markers: Vec<Rule>,
    pub(super) contents: Contents,
    pub(super) ghost_parameters: Vec<GhostParameter>,

    ghost has_variances: { length variances ≡ lifetimes + parameters },
    ghost has_uses: { length drop_uses ≡ lifetimes + parameters },
    ghost has_outlives: { AreWithin lifetimes types outlives },
    ghost has_markers: {
        All (λ rule. All (λ it. it.0.index < types) rule.conditions) markers
    },
}
