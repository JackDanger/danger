// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How each origin stands to those that the caller chooses.

ghost { from Rattle.borrowck.specs.Ids.Tables use HasOrigin, KeepsOrigins };

use crate::ids::{OriginId, key};
use crate::origins::Holder;
use crate::tables::Tables;
use crate::tables::table::Table;
use base::Id;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Escape {
    Stays,
    /// It flows into this one of the caller's, and perhaps into earlier ones.
    Outlives(OriginId),
    /// This is the first of the caller's that it flows both into and out of.
    Equals(OriginId),
}

#[derive(Drop)]
pub struct Escapes {
    by_origin: Table<key::Origin, Escape>,
}

impl Escapes {
    pub fn new(tables: &mut Tables) -> Self
        ensures keeps { KeepsOrigins tables.old tables.new }
        ensures sized { length result.by_origin ≡ tables.new.origins }
    {
        let count = tables.next_origin().index();
        let mut escapes = Escapes {
            by_origin: Table::new(),
        };
        escapes.by_origin.refill(count, Escape::Stays);
        for index in 0..count {
            if matches!(tables.holder(Id::new(index)), Holder::Caller) {
                escapes.add(tables, Id::new(index));
            }
        }
        escapes
    }

    pub fn of(&self, origin: OriginId) -> Escape
        requires { origin < length self.now.by_origin }
    {
        self.by_origin.get(origin)
    }

    fn add(&mut self, tables: &mut Tables, chosen: OriginId)
        requires chosen { HasOrigin tables.old chosen }
        requires sized { length self.old.by_origin ≡ tables.old.origins }
        ensures keeps { KeepsOrigins tables.old tables.new }
        ensures sized { length self.new.by_origin ≡ tables.new.origins }
    {
        tables.start_search(chosen);
        while let Some(origin) = tables.next_found() {
            if !matches!(self.of(origin), Escape::Equals(_)) {
                self.by_origin.set(origin, Escape::Outlives(chosen));
            }
            tables.search_backward();
        }

        tables.start_search(chosen);
        while let Some(origin) = tables.next_found() {
            if self.of(origin) == Escape::Outlives(chosen) {
                self.by_origin.set(origin, Escape::Equals(chosen));
                tables.search_forward();
            }
        }
    }
}
