// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In the logic, an impl's methods work only while its lifetimes last. So a solution ends a new `dyn` with
//! each lifetime in its bounds, unless the caller needs it for longer. What is accepted doesn't depend on this.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin };

use crate::families::projections::flows_to;
use crate::ids::OriginId;
use crate::regions::{Region, Regions, Relations};

/// `own` is the first of the `dyn`'s regions.
pub(crate) fn note_object(relations: &mut Relations, mut regions: Regions, own: OriginId)
    requires regions { regions.end ≤ relations.old.tables.regions }
    requires own { HasOrigin relations.old.tables own }
    ensures { Grows relations.old.tables relations.new.tables }
{
    regions.pop_front();
    while let Some(region) = regions.pop_front() {
        relations.tables.push_in_object(region, own);
    }
}

pub(super) fn shorten_objects(relations: &mut Relations)
    ensures { Grows relations.old.tables relations.new.tables }
{
    while let Some((region, own, step)) = relations.tables.pop_in_object() {
        if let Region::Origin(inner) = relations.tables.region(region)
            && may_end_with(relations, own, inner)
        {
            relations.tables.add_flow(inner, own, step);
        }
    }
}

/// Whether `other` already outlives each of the caller's lifetimes that `origin` has to.
fn may_end_with(relations: &mut Relations, origin: OriginId, other: OriginId) -> bool
    requires origin { HasOrigin relations.old.tables origin }
    requires other { HasOrigin relations.old.tables other }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut named = relations.tables.named_origins();
    while let Some(wanted) = named.pop_front() {
        if flows_to(relations, origin, wanted) && !outlives_named(relations, other, wanted) {
            return false;
        }
    }
    true
}

fn outlives_named(relations: &mut Relations, origin: OriginId, wanted: OriginId) -> bool
    requires { HasOrigin relations.old.tables origin }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut named = relations.tables.named_origins();
    while let Some(between) = named.pop_front() {
        if relations.is_known(between, wanted) && flows_to(relations, origin, between) {
            return true;
        }
    }
    false
}
