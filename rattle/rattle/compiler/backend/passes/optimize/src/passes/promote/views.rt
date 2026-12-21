// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses the parts that stay in one local, since the body only reads inside them.

ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir_optimizer.specs.Promote.Growing use Chooses, Narrows };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Plans use
    ArePartsIn, AreSolid, Has, HasVariant, IsPlanned, IsSplit, part_in
};
ghost { from Rattle.mir_optimizer.specs.Promote.Proposing use StartsBelow };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Learns, count_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattlePlans.Plan use NeedsBytes };

use super::moves::refuse_moved;
use super::plan::{PartId, Plan, View};
use super::propose::{Step, follow, refuse};
use super::types::needs_bytes;
use crate::table::Table;
use crate::terms::Terms;
use limits::{MAX_SEARCHED_FIELDS, MAX_SPLIT_FIELDS, MAX_SPLIT_VARIANTS};
use mir::{Body, Projection};

/// A part that stays in one local may have this many variants, and fields in all.
pub const MOST_VARIANTS: u32 = 256;

pub const MOST_FIELDS: u32 = 512;

/// An array that is split may hold a number for each lane of a vector.
const MOST_ELEMENTS: u32 = 64;

/// An array of no more elements is always split.
const SHORT: u32 = 8;

#[derive(Clone, Copy)]
struct Usage {
    is_loaded: bool,
    /// Something inside it has to have a local of its own.
    is_opened: bool,
}

pub fn view(plan: &mut Plan, steps: &Table<Step>, body: &Body<'_>, terms: &mut Terms<'_>)
    requires steps { All (StartsBelow (length plan.old.roots)) steps.now }
    requires typed { ArePartsIn (count_of terms.old) plan.old }
    ensures planned { Learns terms.old terms.new λ c. IsSplit plan.old c → IsPlanned plan.new c }
    ensures roots { length plan.new.roots ≡ length plan.old.roots }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed { ArePartsIn (count_of terms.new) plan.new }
{
    let mut usages = usages(plan, steps);
    open_holders(plan, &mut usages);
    let solid = find_solid(plan, &mut usages, terms);
    choose(plan, &usages, &solid);
    refuse_large(plan);
    refuse_moved(plan, steps, body);
}

fn open_holders(plan: &Plan, usages: &mut Table<Usage>)
    requires { length usages.old ≡ length plan.now.parts }
    ensures { length usages.new ≡ length usages.old }
{
    for id in 0..plan.parts.len() {
        let old = usages.item(id);
        let is_opened = old.is_opened | plan.part(id).holds;
        usages.put(id, Usage { is_opened, ..old });
    }
}

fn usages(plan: &Plan, steps: &Table<Step>) -> Table<Usage>
    requires { All (StartsBelow (length plan.now.roots)) steps.now }
    ensures { length result ≡ length plan.now.parts }
{
    let unused = Usage {
        is_loaded: false,
        is_opened: false,
    };
    let mut usages = Table::filled(plan.parts.len(), unused);
    let mut reached = None;
    for index in 0..steps.len() {
        let step = steps.item(index);
        reached = follow(plan, reached, step);
        note(plan, &mut usages, reached, step);
    }
    usages
}

fn note(plan: &Plan, usages: &mut Table<Usage>, reached: Option<PartId>, step: Step)
    requires part { IfSome reached (Has plan.now) }
    requires count { length usages.old ≡ length plan.now.parts }
    ensures { length usages.new ≡ length usages.old }
{
    let Some(id) = reached else {
        return;
    };
    match step {
        Step::Stored | Step::Into(Projection::Further(_)) => open_above(plan, usages, id),
        // The arm goes once a local holds the variant that rules it out.
        Step::Lent => {
            let (old, is_opened) = (usages.item(id), true);
            usages.put(id, Usage { is_opened, ..old });
            open_above(plan, usages, id);
        }
        Step::Loaded => {
            let (old, is_loaded) = (usages.item(id), true);
            usages.put(id, Usage { is_loaded, ..old });
        }
        _ => {}
    }
}

/// Opens each part that holds this one.
fn open_above(plan: &Plan, usages: &mut Table<Usage>, mut id: PartId)
    requires part { Has plan.now id }
    requires count { length usages.old ≡ length plan.now.parts }
    ensures { length usages.new ≡ length usages.old }
{
    'parents: loop {
        let parent = plan.part(id).parent;
        if parent >= id {
            return;
        }
        let (old, is_opened) = (usages.item(parent), true);
        usages.put(parent, Usage { is_opened, ..old });
        id = parent;
    }
}

/// Marks parts that fresh storage has no value of. A load of another doesn't show that what holds it
/// has been stored.
fn find_solid(plan: &Plan, usages: &mut Table<Usage>, terms: &mut Terms<'_>) -> Table<bool>
    requires count { length usages.old ≡ length plan.now.parts }
    requires typed { ArePartsIn (count_of terms.old) plan.now }
    ensures solid { Learns terms.old terms.new λ c. AreSolid plan.now c result }
    ensures items { KeepsItems terms.old terms.new }
    ensures count {
        (length usages.new ≡ length usages.old) × (length result ≡ length plan.now.parts)
    }
{
    let mut solid = Table::new();
    for id in 0..plan.parts.len() {
        let is_loaded = usages.item(id).is_loaded;
        let is_asked = is_loaded | (plan.variant_count(id) > 0);
        let mark = is_solid(plan, id, is_asked, terms);
        if is_loaded & !mark {
            open_above(plan, usages, id);
        }
        solid.push(mark);
    }
    solid
}

fn is_solid(plan: &Plan, id: PartId, is_asked: bool, terms: &mut Terms<'_>) -> bool
    requires part { Has plan.now id }
    requires typed { ArePartsIn (count_of terms.old) plan.now }
    ensures solid {
        Learns terms.old terms.new
          λ c. IsTrue result → NeedsBytes c (ty_of (part_in plan.now id).ty)
    }
    ensures items { KeepsItems terms.old terms.new }
{
    if !is_asked {
        return false;
    }
    needs_bytes(plan.part(id).ty, MAX_SEARCHED_FIELDS, terms)
}

fn choose(plan: &mut Plan, usages: &Table<Usage>, solid: &Table<bool>)
    requires {
        (length usages.now ≡ length plan.old.parts) × (length solid.now ≡ length plan.old.parts)
    }
    ensures { Chooses plan.old plan.new solid.now (length plan.old.parts) }
{
    for id in 0..plan.parts.len() {
        let (is_seen, needs_bytes) = (is_inside(plan, id), solid.item(id));
        let is_wanted = !is_seen & !usages.item(id).is_opened & can_view(plan, usages, id);
        let view = View {
            is_viewed: is_wanted & needs_bytes,
            is_seen,
            needs_bytes,
        };
        plan.set_view(id, view);
    }
}

fn is_inside(plan: &Plan, id: PartId) -> bool
    requires { Has plan.now id }
{
    let parent = plan.part(id).parent;
    if parent >= id {
        return false;
    }
    let outer = plan.part(parent).view;
    outer.is_viewed | outer.is_seen
}

/// An array does better with a local for each element, unless it is long and few are read.
fn can_view(plan: &Plan, usages: &Table<Usage>, id: PartId) -> bool
    requires part { Has plan.now id }
    requires count { length usages.now ≡ length plan.now.parts }
{
    if plan.variant_count(id) == 0 {
        return false;
    }
    !plan.part(id).is_array || is_seldom_read(plan, usages, id)
}

fn is_seldom_read(plan: &Plan, usages: &Table<Usage>, id: PartId) -> bool
    requires variant { HasVariant plan.now id 0 }
    requires count { length usages.now ≡ length plan.now.parts }
{
    let (count, mut read) = (plan.field_count(id, 0), 0u32);
    for index in 0..count {
        read = read.saturating_add(usages.item(plan.field(id, 0, index)).is_loaded as u32);
    }
    count > SHORT && read.saturating_mul(4) <= count
}

/// Parts with many fields are split only to be read out of one local.
fn refuse_large(plan: &mut Plan)
    ensures { Narrows plan.old plan.new }
{
    for id in 0..plan.parts.len() {
        let view = plan.part(id).view;
        if !view.is_viewed & !view.is_seen & is_large(plan, id) {
            refuse(plan, id);
        }
    }
}

fn is_large(plan: &Plan, id: PartId) -> bool
    requires { Has plan.now id }
{
    let (count, mut fields) = (plan.variant_count(id), 0u32);
    for variant in 0..count {
        fields = fields.saturating_add(plan.field_count(id, variant));
    }
    let most = if plan.part(id).is_array {
        MOST_ELEMENTS
    } else {
        MAX_SPLIT_FIELDS
    };
    (count > MAX_SPLIT_VARIANTS) | (fields > most)
}
