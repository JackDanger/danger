// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a crate tells those above it about its types and traits, where private fields or clauses decide that.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.prover.specs.Formats.ContractsKindsOwnKinds use format as format_of_OwnKinds };

use base::{IdVec, ItemId};
use descriptions::Choices;
use encoding::{DecodeError, Decoder, Encode, Encoder};
use statements::Summaries;
use std::collections::BTreeSet;

#[derive(Clone, Drop)]
pub struct OwnKinds {
    unseen: IdVec<(), ItemId>,
    plain_traits: IdVec<(), ItemId>,
    in_rings: IdVec<(), ItemId>,
}

impl OwnKinds {
    #[never_panics]
    pub fn new(own: &BTreeSet<ItemId>, choices: &Choices, plain_traits: &BTreeSet<ItemId>) -> Self {
        OwnKinds {
            unseen: among(&choices.unseen, own),
            plain_traits: among(plain_traits, own),
            in_rings: among(&choices.in_rings, own),
        }
    }

    #[never_panics]
    pub fn is_same(&self, other: &OwnKinds) -> bool {
        self.unseen.as_slice() == other.unseen.as_slice()
            && self.plain_traits.as_slice() == other.plain_traits.as_slice()
            && self.in_rings.as_slice() == other.in_rings.as_slice()
    }

    #[never_panics]
    pub fn ids(&self) -> Vec<ItemId> {
        let mut ids = self.unseen.as_slice().to_vec();
        ids.extend_from_slice(self.plain_traits.as_slice());
        ids.extend_from_slice(self.in_rings.as_slice());
        ids
    }

    #[never_panics]
    pub fn add_plain_traits(&self, all: &mut BTreeSet<ItemId>) {
        all.extend(self.plain_traits.as_slice().iter().copied());
    }

    #[never_panics]
    pub fn load(&self, summaries: &mut Summaries) {
        summaries.insert_unseen(self.unseen.as_slice());
        summaries.insert_in_rings(self.in_rings.as_slice());
    }
}

#[never_panics]
fn among(all: &BTreeSet<ItemId>, own: &BTreeSet<ItemId>) -> IdVec<(), ItemId> {
    IdVec::from_vec(all.iter().copied().filter(|id| own.contains(id)).collect())
}

impl Encode for OwnKinds {
    ghost format = { format_of_OwnKinds };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.unseen.encode(out);
        self.plain_traits.encode(out);
        self.in_rings.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        let unseen = IdVec::decode(input)?;
        let plain_traits = IdVec::decode(input)?;
        let in_rings = IdVec::decode(input)?;
        Ok(OwnKinds {
            unseen,
            plain_traits,
            in_rings,
        })
    }
}
