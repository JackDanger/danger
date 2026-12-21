// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A witness that an item stores may repeat its parts very often, as one of the body's own may. While it is
//! read, a part that is asked of the same origins again is not read again.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasEvidence };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Shows };
ghost { from RattleLemmas.Options use IfSome };

use crate::ids::{EvidenceId, OriginId, key};
use crate::regions::terms::Term;
use crate::regions::{Instance, Regions, Relations};
use base::{Id, ItemId};
use limits::MAX_UNSHARED_ORIGINS;
use std::collections::HashMap;

/// When a witness began to be read.
#[derive(Clone, Copy)]
pub struct Start {
    pub origin: OriginId,
    skipped: u32,
}

impl Start {
    #[inline]
    pub fn now(relations: &Relations) -> Self {
        Start {
            origin: relations.tables.next_origin(),
            skipped: relations.stored.skipped,
        }
    }

    /// How many origins it would have added since, had each part been read again.
    #[inline]
    pub fn origins_since(self, relations: &Relations) -> u32 {
        let next = relations.tables.next_origin().index();
        let skipped = relations.stored.skipped.wrapping_sub(self.skipped);
        next.saturating_sub(self.origin.index())
            .saturating_add(skipped)
    }
}

/// Evidence for a part, and the regions of the `Self` that it was read for.
#[derive(Clone, Copy)]
pub struct Found {
    pub evidence: EvidenceId,
    pub subject: Regions,
}

/// A part of a witness, in one reading of it.
#[derive(Clone, Copy)]
pub struct Part {
    key: u64,
    start: Start,
}

#[derive(Drop)]
pub struct Stored {
    readings: u32,
    /// The row that each part has among the tables, and at least as many origins as reading it took.
    found: HashMap<u64, (Id<key::Row>, u32)>,
    in_order: Vec<Part>,
    /// The origins that weren't added. Only differences count, and only up to the limit for sharing.
    skipped: u32,
}

impl Stored {
    pub fn new() -> Self {
        Stored {
            readings: 0,
            found: HashMap::new(),
            in_order: Vec::new(),
            skipped: 0,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.readings = 0;
        self.forget(0);
    }

    /// After the last number, nothing more is shared.
    #[inline]
    pub fn new_reading(&mut self) -> u32 {
        let Some(next) = self.readings.checked_add(1) else {
            return 0;
        };
        self.readings = next;
        next
    }

    pub fn skip(&mut self, origins: u32) {
        self.skipped = self
            .skipped
            .wrapping_add(origins.min(MAX_UNSHARED_ORIGINS + 1));
    }

    /// Those that were read since this origin was added.
    #[inline]
    pub fn forget(&mut self, since: u32) {
        while let Some(&part) = self.in_order.last()
            && part.start.origin.index() >= since
        {
            self.in_order.pop();
            self.found.remove(&part.key);
        }
    }
}

/// Under an open `for<..>`, a witness shows something else at each use.
#[inline]
pub fn is_stored(instance: &Instance) -> bool {
    instance.reading > 0 && instance.binder.is_empty()
}

#[inline]
pub fn part_at(relations: &Relations, term: &Term<'_>) -> Option<Part> {
    if !is_stored(&term.instance) {
        return None;
    }
    Some(Part {
        key: term.instance.reading as u64 * 0x1_0000_0000 + term.ty.index() as u64,
        start: Start::now(relations),
    })
}

/// What was last read for the part, if that was for the same `Self`, and how many origins it took.
pub fn last_read(
    relations: &Relations,
    part: Part,
    trait_id: ItemId,
    subject: Regions,
) -> Option<(EvidenceId, u32)>
    requires { subject.end ≤ relations.now.tables.regions }
    ensures {
        IfSome result λ it.
          HasEvidence relations.now.tables it.0 × Shows relations.now.tables it.0 (Some trait_id)
    }
{
    let &(row, origins) = relations.stored.found.get(&part.key)?;
    let found = relations.tables.stored(row)?;
    if relations.tables.evidence(found.evidence).trait_id == trait_id
        && relations.are_same(found.subject, subject)
    {
        return Some((found.evidence, origins));
    }
    None
}

pub fn note_read(relations: &mut Relations, part: Part, evidence: EvidenceId, subject: Regions)
    requires {
        HasEvidence relations.old.tables evidence × (subject.end ≤ relations.old.tables.regions)
    }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let added = part.start.origins_since(relations);
    let origins = relations.kept.with_saved(added);
    let row = relations.tables.push_stored(Found { evidence, subject });
    relations.stored.found.insert(part.key, (row, origins));
    relations.stored.in_order.push(part);
}
