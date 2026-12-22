// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The origins that the caller chooses, and the promises about them that have yet to be read.

ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasEvidence, HasOrigin, IsGiven, IsUnread, evidence_of_parts
};
ghost { from RattleLemmas.Options use IfSome, OnSome };

use crate::ids::{EvidenceId, OriginId, key};
use crate::signature::given::{Given, Parts};
use crate::tables::Tables;
use crate::tables::table::Table;
use crate::witnesses::promises::{Promises, Unread};
use base::Id;

impl Tables {
    #[inline]
    pub fn given(&self, index: u32) -> Option<Given>
        ensures valid { IfSome result (IsGiven self.now) }
        ensures within { OnSome result (index < 4294967295) }
    {
        self.given.find(Id::new(index))
    }

    /// Its origin has to be the newest, so that the rows stay in order.
    #[inline]
    pub fn push_given(&mut self, row: Given)
        requires { IsGiven self.old row }
        ensures grows { Grows self.old self.new }
        ensures arguments { self.new.arguments ≡ self.old.arguments }
    {
        self.given.push(row);
    }

    pub fn find_given(&self, origin: OriginId) -> Option<Given>
        ensures { IfSome result (IsGiven self.now) }
    {
        Some(self.given.get(row_of(&self.given, origin)?))
    }

    #[inline]
    pub fn find_part(&self, witness: OriginId, index: u32) -> Option<OriginId>
        ensures { IfSome result (HasOrigin self.now) }
    {
        Some(*self.parts.get(&part_key(witness, index))?)
    }

    pub fn note_part(&mut self, witness: OriginId, index: u32, part: OriginId)
        requires { HasOrigin self.old part }
        ensures { Grows self.old self.new }
    {
        self.parts.insert(part_key(witness, index), part);
    }

    /// The body has named a part of this witness.
    pub fn name_part_of(&mut self, witness: OriginId)
        ensures { Grows self.old self.new }
    {
        self.advance_parts(witness, Parts::Named);
    }

    /// The promises of this witness are being read from the evidence.
    pub fn keep_evidence(&mut self, witness: OriginId, evidence: EvidenceId)
        requires { HasEvidence self.old evidence }
        ensures { Grows self.old self.new }
    {
        self.advance_parts(witness, Parts::Waiting(evidence));
    }

    /// Queues the witness's parts once both have happened.
    fn advance_parts(&mut self, witness: OriginId, news: Parts)
        requires { evidence_of_parts news ≤ self.old.evidence }
        ensures { Grows self.old self.new }
    {
        let Some(row) = row_of(&self.given, witness) else {
            return;
        };
        let given = self.given.get(row);
        let parts = match (given.parts, news) {
            (Parts::Unnamed, _) => news,
            (Parts::Named, Parts::Waiting(evidence)) | (Parts::Waiting(evidence), Parts::Named) => {
                self.unread.push(Unread {
                    evidence,
                    owner: witness,
                    which: Promises::OfParts,
                });
                Parts::Queued
            }
            _ => return,
        };
        self.given.set(row, Given { parts, ..given });
    }

    #[inline]
    pub fn has_unread(&self) -> bool {
        self.unread.len() > 0
    }

    pub fn push_unread(&mut self, row: Unread)
        requires { IsUnread self.old row }
        ensures { Grows self.old self.new }
    {
        self.unread.push(row);
    }

    pub fn pop_unread(&mut self) -> Option<Unread>
        ensures grows { Grows self.old self.new }
        ensures valid { IfSome result (IsUnread self.new) }
    {
        self.unread.pop()
    }
}

fn part_key(witness: OriginId, index: u32) -> u64 {
    witness.index() as u64 * 0x1_0000_0000 + index as u64
}

/// By binary search.
fn row_of(rows: &Table<key::Row, Given>, origin: OriginId) -> Option<Id<key::Row>>
    ensures { IfSome result (λ row. row < length rows.now) }
{
    let (mut low, mut high) = (0, rows.len());
    while low < high {
        let middle = low + (high - low) / 2;
        let found = rows.get(Id::new(middle)).origin;
        if found == origin {
            return Some(Id::new(middle));
        } else if found.index() < origin.index() {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    None
}
