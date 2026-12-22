// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves regions from the lifetimes at which a `for<..>` was opened to those of another use.

ghost { from Rattle.borrowck.specs.Ids.Rows use len };
ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin, IsRegion, IsRenaming };
ghost { from RattleLemmas.Options use IfSome };

use crate::ids::OriginId;
use crate::origins::Holder;
use crate::regions::{Region, Regions, Relations};

/// Puts each of `new` in place of the one that `old` has at its position.
#[derive(Clone, Copy)]
pub struct Renaming {
    pub old: Regions,
    pub new: Regions,
    /// The origins from this one on were made under the `for<..>`.
    pub first: OriginId,
}

impl Renaming {
    pub fn regions(self, relations: &mut Relations, regions: Regions) -> Regions
        requires ids { IsRenaming relations.old.tables self }
        requires regions { regions.end ≤ relations.old.tables.regions }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures valid { result.end ≤ relations.new.tables.regions }
        ensures len { len regions ≤ len result }
    {
        let (start, mut rest) = (relations.tables.next_region(), regions);
        relations.unheld.note_copy(regions, start);
        while let Some(id) = rest.pop_front() {
            let old = relations.tables.region(id);
            let new = self.region(relations, old);
            relations.tables.push_region(new);
        }
        relations.tables.regions_since(start)
    }

    fn region(self, relations: &mut Relations, region: Region) -> Region
        requires ids { IsRenaming relations.old.tables self }
        requires region { IsRegion relations.old.tables region }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures valid { IsRegion relations.new.tables result }
    {
        let Region::Origin(origin) = region else {
            return region;
        };
        Region::Origin(self.origin(relations, origin))
    }

    /// An origin that was inferred under the `for<..>` gets a copy with the same flows.
    pub fn origin(self, relations: &mut Relations, origin: OriginId) -> OriginId
        requires ids { IsRenaming relations.old.tables self }
        requires origin { HasOrigin relations.old.tables origin }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures valid { HasOrigin relations.new.tables result }
    {
        if let Some(known) = self.known(relations, origin) {
            return known;
        }
        relations.kept.is_in_doubt = true;
        let copy = relations.tables.add_origin(Holder::Statement);
        self.copy_flows_from(relations, origin, copy);
        self.copy_flows_into(relations, origin, copy);
        copy
    }

    /// What stands for an origin that needs no copy.
    fn known(self, relations: &Relations, origin: OriginId) -> Option<OriginId>
        requires ids { IsRenaming relations.now.tables self }
        requires origin { HasOrigin relations.now.tables origin }
        ensures { IfSome result (HasOrigin relations.now.tables) }
    {
        let (mut old, mut new) = (self.old, self.new);
        while let (Some(from), Some(to)) = (old.pop_front(), new.pop_front()) {
            if relations.tables.region(from) == Region::Origin(origin)
                && let Region::Origin(renamed) = relations.tables.region(to)
            {
                return Some(renamed);
            }
        }
        if origin.index() < self.first.index()
            || matches!(relations.tables.holder(origin), Holder::Caller)
        {
            return Some(origin);
        }
        None
    }

    fn copy_flows_from(self, relations: &mut Relations, origin: OriginId, copy: OriginId)
        requires ids { IsRenaming relations.old.tables self }
        requires origin { HasOrigin relations.old.tables origin }
        requires copy { HasOrigin relations.old.tables copy }
        ensures { Grows relations.old.tables relations.new.tables }
    {
        relations.tables.start_search(origin);
        while let Some(found) = relations.tables.next_found() {
            match self.known(relations, found) {
                Some(shorter) => relations.flow(copy, shorter),
                None => relations.tables.search_forward(),
            }
        }
    }

    fn copy_flows_into(self, relations: &mut Relations, origin: OriginId, copy: OriginId)
        requires ids { IsRenaming relations.old.tables self }
        requires origin { HasOrigin relations.old.tables origin }
        requires copy { HasOrigin relations.old.tables copy }
        ensures { Grows relations.old.tables relations.new.tables }
    {
        relations.tables.start_search(origin);
        while let Some(found) = relations.tables.next_found() {
            match self.known(relations, found) {
                Some(longer) => relations.flow(longer, copy),
                None => relations.tables.search_backward(),
            }
        }
    }
}
