// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The range of a `for<..>`, which is the lifetimes at which its types are well formed.
//!
//! Otherwise `fn(&u8) -> &T` would give a `&'static T` for every `T`. Each use of such a bound has to
//! be in the range, and its witness has to hold only there.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasOrigin };
ghost { from RattleLemmas.Options use IfSome };

use crate::families::projections::{assume_of_same, required_projection};
use crate::ids::{OriginId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::Relations;
use crate::signature::assume_origin;
use base::SmallVec;

#[inline]
pub fn require_opened_well_formed(relations: &mut Relations, opened: IdRange<key::Opened>)
    requires { opened.end ≤ relations.old.tables.opened }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for offset in 0..opened.len() {
        let (longer, shorter) = relations.tables.opened(opened.at(offset));
        relations.flow(longer, shorter);
    }
}

/// Ends the `for<..>` of a wanted bound, whose types imply `opened`.
pub fn close_within(
    relations: &mut Relations,
    opened: IdRange<key::Opened>,
    placeholders: IdRange<key::Origin>,
)
    requires opened { opened.end ≤ relations.old.tables.opened }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let kept = relations.assumptions.len();
    for offset in 0..opened.len() {
        let (longer, shorter) = relations.tables.opened(opened.at(offset));
        assume_pair(relations, longer, shorter, placeholders);
    }
    relations.close(placeholders);
    relations.assumptions.truncate(kept);
}

fn assume_pair(
    relations: &mut Relations,
    longer: OriginId,
    shorter: OriginId,
    placeholders: IdRange<key::Origin>,
)
    requires longer { HasOrigin relations.old.tables longer }
    requires shorter { HasOrigin relations.old.tables shorter }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if placeholders.offset_of(shorter).is_some() {
        return assume_longer(relations, longer, shorter, placeholders);
    }
    if placeholders.offset_of(longer).is_none() || !is_outside(relations, shorter, placeholders) {
        return;
    }
    assume_after(relations, longer, shorter, placeholders);
}

fn assume_longer(
    relations: &mut Relations,
    longer: OriginId,
    placeholder: OriginId,
    placeholders: IdRange<key::Origin>,
)
    requires longer { HasOrigin relations.old.tables longer }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if let Some(projection) = required_projection(relations, longer) {
        return assume_of_same(relations, projection, placeholder);
    }
    let Some(origin) = value_of(relations, longer, placeholders) else {
        return;
    };
    if placeholders.offset_of(origin).is_some() {
        return assume_origin(relations, origin, placeholder);
    }
    assume_before(relations, origin, placeholder, placeholders);
}

/// Whatever this step has made to outlive `longer` outlives the placeholder too.
fn assume_before(
    relations: &mut Relations,
    longer: OriginId,
    placeholder: OriginId,
    placeholders: IdRange<key::Origin>,
)
    requires longer { HasOrigin relations.old.tables longer }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    relations.tables.start_search(longer);
    while let Some(origin) = relations.tables.next_found() {
        if origin == longer || relations.tables.step_into_found() == relations.tables.step() {
            let is_type = is_projection(relations, origin);
            if !is_type {
                relations.tables.search_backward();
            }
            note_inferred(relations, origin);
            if is_type || is_outside(relations, origin, placeholders) {
                assume_origin(relations, origin, placeholder);
            }
        }
    }
}

/// The same in the other direction.
fn assume_after(
    relations: &mut Relations,
    placeholder: OriginId,
    shorter: OriginId,
    placeholders: IdRange<key::Origin>,
)
    requires shorter { HasOrigin relations.old.tables shorter }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    relations.tables.start_search(shorter);
    while let Some(origin) = relations.tables.next_found() {
        let is_of_step = relations.tables.step_into_found() == relations.tables.step();
        if origin == shorter || is_of_step && !is_projection(relations, origin) {
            relations.tables.search_forward();
            note_inferred(relations, origin);
            if is_outside(relations, origin, placeholders) {
                assume_origin(relations, placeholder, origin);
            }
        }
    }
}

/// No search here goes through an associated type. Its arguments flow into it, but needn't outlive what
/// an outer `for<..>` assumes that it does.
fn is_projection(relations: &Relations, origin: OriginId) -> bool {
    required_projection(relations, origin).is_some()
}

fn note_inferred(relations: &mut Relations, origin: OriginId)
    requires { HasOrigin relations.old.tables origin }
    ensures { relations.new.tables ≡ relations.old.tables }
{
    if !matches!(relations.tables.holder(origin), Holder::Caller) {
        relations.kept.note_assumed(origin);
    }
}

/// Flows between these stay required, so an assumption that rests on one can't prove itself.
fn is_outside(relations: &Relations, origin: OriginId, placeholders: IdRange<key::Origin>) -> bool
    requires origin { HasOrigin relations.now.tables origin }
    requires placeholders { placeholders.end ≤ relations.now.tables.origins }
{
    placeholders.offset_of(origin).is_none() && !relations.is_inside(origin, placeholders)
}

/// A placeholder or an origin from outside that is equal to this one. If it is tied to a placeholder and
/// to another, it has none, since one tie may be just what has yet to be shown.
fn value_of(
    relations: &mut Relations,
    origin: OriginId,
    placeholders: IdRange<key::Origin>,
) -> Option<OriginId>
    requires origin { HasOrigin relations.old.tables origin }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IfSome result (HasOrigin relations.new.tables) }
{
    let (longer, mut value) = (longer_than(relations, origin, placeholders), None);
    relations.tables.start_search(origin);
    while let Some(found) = relations.tables.next_found() {
        if relations.is_inside(found, placeholders) {
            if !is_projection(relations, found) {
                relations.tables.search_forward();
            }
        } else if longer.as_slice().contains(&found) {
            let Some(first) = value else {
                value = Some(found);
                continue;
            };
            if placeholders.offset_of(first).is_some() || placeholders.offset_of(found).is_some() {
                return None;
            }
        }
    }
    value
}

/// Whether it flows into one of the placeholders.
pub fn is_above_placeholder(
    relations: &mut Relations,
    origin: OriginId,
    placeholders: IdRange<key::Origin>,
) -> bool
    requires origin { HasOrigin relations.old.tables origin }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    relations.tables.start_search(origin);
    while let Some(found) = relations.tables.next_found() {
        if relations.is_inside(found, placeholders) {
            relations.tables.search_forward();
        } else if placeholders.offset_of(found).is_some() {
            return true;
        }
    }
    false
}

/// Whether one of them flows into it.
pub fn is_below_placeholder(
    relations: &mut Relations,
    origin: OriginId,
    placeholders: IdRange<key::Origin>,
) -> bool
    requires origin { HasOrigin relations.old.tables origin }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let longer = longer_than(relations, origin, placeholders);
    longer
        .as_slice()
        .iter()
        .any(|it| placeholders.offset_of(*it).is_some())
}

/// The nearest origins that flow into this one and aren't inside the `for<..>`.
fn longer_than(
    relations: &mut Relations,
    origin: OriginId,
    placeholders: IdRange<key::Origin>,
) -> SmallVec<OriginId>
    requires origin { HasOrigin relations.old.tables origin }
    requires placeholders { placeholders.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut longer = SmallVec::new();
    relations.tables.start_search(origin);
    while let Some(found) = relations.tables.next_found() {
        if !relations.is_inside(found, placeholders) {
            longer.push(found);
        } else if !is_projection(relations, found) {
            relations.tables.search_backward();
        }
    }
    longer
}
