// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a generic associated type outlives, when its value isn't known.
//!
//! `T::Item<'a>` outlives whatever `T` and `'a` both do. The reverse is false, since an impl may ignore
//! `'a`. So an assumption about the type says nothing of its arguments, and serves only at the same ones.

ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasArgument, HasEvidence, HasOrigin, IsInstance, IsProjection, IsPromise, IsSource,
    arguments_of_source, world
};
ghost { from Rattle.borrowck.specs.Internal.Known.Families use EndsWith, IsApplied };
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use Implements };
ghost { from Rattle.known.specs.Families use IsFamilyOf };
ghost { from Rattle.known.specs.Scopes use reach };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::Scope;
use crate::families::openings::general_promise;
use crate::families::type_regions;
use crate::ids::{ArgumentId, EvidenceId, OriginId};
use crate::origins::{Holder, static_origin};
use crate::range::{IdRange, successor};
use crate::regions::{Argument, Instance, Region, Regions, Relations};
use crate::signature::assume_origin;
use crate::signature::given::{add_given_like, opaque_part};
use crate::witnesses::Source;
use base::ItemId;
use stack::Stack;
use types::{FAMILY_TYPE, Family, ItemKind, Items, Lifetime, Outlives};

/// One such type, with an origin that stands for all the lifetimes in it.
#[derive(Clone, Copy)]
pub struct Projection {
    origin: OriginId,
    /// For the lifetimes that it has at any arguments.
    pub family: OriginId,
    pub arguments: Regions,
}

/// What its trait says that it outlives.
#[derive(Clone, Copy)]
pub enum Promise {
    Argument(u32),
    Origin(OriginId),
}

impl Relations {
    fn promise(&self, family: OriginId) -> Option<Promise>
        ensures { IfSome result (IsPromise self.now.tables) }
    {
        let mut index: u32 = 0;
        while let Some((known, promise)) = self.tables.promise(index) {
            if known == family {
                return Some(promise);
            }
            index += 1;
        }
        None
    }

    pub fn projection(&mut self, family: OriginId, arguments: Regions) -> Regions
        requires family { HasOrigin self.old.tables family }
        requires arguments { arguments.end ≤ self.old.tables.regions }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { result.end ≤ self.new.tables.regions }
    {
        self.kept.is_in_doubt = true;
        let count = arguments.len();
        let start = if count > 0 {
            arguments.start().index()
        } else {
            0
        };
        // The map is cleared with the tables, so the second test always passes. The proof needs it.
        if let Some(&known) = self.projections.get(&(family, start, count))
            && known.end().index() <= self.tables.next_region().index()
        {
            return known;
        }

        let first = self.tables.push_region(Region::Applied { family, count });
        let regions = self.concat(self.tables.regions_since(first), arguments);
        self.projections.insert((family, start, count), regions);
        regions
    }

    /// Takes the first origin off a list that has to outlive something.
    #[inline]
    pub fn pop_longer(&mut self, rest: &mut Regions) -> Option<OriginId>
        requires { rest.old.end ≤ self.old.tables.regions }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures rest { rest.new.end ≤ self.new.tables.regions }
        ensures valid { IfSome result (HasOrigin self.new.tables) }
    {
        match self.tables.region(rest.pop_front()?) {
            Region::Origin(origin) => Some(origin),
            Region::Bound { .. } => None,
            Region::Applied { family, count } => {
                let arguments = self.cut(rest, count);
                Some(self.required_origin(family, arguments))
            }
        }
    }

    #[cold]
    fn required_origin(&mut self, family: OriginId, arguments: Regions) -> OriginId
        requires family { HasOrigin self.old.tables family }
        requires arguments { arguments.end ≤ self.old.tables.regions }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { HasOrigin self.new.tables result }
    {
        let (origin, left) = self.add_projection(family, arguments);
        self.flow_from_nested(left, origin);
        self.tables.push_required(Projection {
            origin,
            family,
            arguments,
        });
        origin
    }

    /// Its origin, and the regions that have yet to flow into that.
    fn add_projection(&mut self, family: OriginId, arguments: Regions) -> (OriginId, Regions)
        requires family { HasOrigin self.old.tables family }
        requires arguments { arguments.end ≤ self.old.tables.regions }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { HasOrigin self.new.tables result.0 }
        ensures left { result.1.end ≤ self.new.tables.regions }
    {
        let projection = Projection {
            origin: self.tables.add_origin(Holder::Statement),
            family,
            arguments,
        };
        // An unread promise may be about the family.
        if !assumes_of(self, family) && !self.tables.has_unread() {
            return (projection.origin, self.flow_from_family(projection));
        }
        self.is_step_in_use = true;
        let step = self.tables.step();
        self.tables.push_undecided((projection, step));
        (projection.origin, IdRange::empty())
    }

    fn flow_from_arguments(&mut self, it: Projection)
        requires { IsProjection self.old.tables it }
        ensures { Grows self.old.tables self.new.tables }
    {
        let left = self.flow_from_family(it);
        self.flow_from_nested(left, it.origin);
    }

    /// Gives the arguments, unless a promise stands in for them.
    fn flow_from_family(&mut self, it: Projection) -> Regions
        requires { IsProjection self.old.tables it }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { result.end ≤ self.new.tables.regions }
    {
        if let Some(promised) = self.promised(it) {
            self.flow(promised, it.origin);
            return IdRange::empty();
        }
        self.flow(it.family, it.origin);
        it.arguments
    }

    /// Like `outlive`, for arguments, which may have such types in turn.
    fn flow_from_nested(&mut self, mut longer: Regions, mut shorter: OriginId)
        requires longer { longer.end ≤ self.old.tables.regions }
        requires shorter { HasOrigin self.old.tables shorter }
        ensures { Grows self.old.tables self.new.tables }
    {
        let mut outer = Stack::new();
        'regions: loop {
            let Some(first) = longer.pop_front() else {
                let Some((rest, target)) = outer.pop() else {
                    return;
                };
                self.flow(shorter, target);
                (longer, shorter) = (rest, target);
                continue;
            };
            match self.tables.region(first) {
                Region::Origin(origin) => self.flow(origin, shorter),
                Region::Bound { .. } => {}
                Region::Applied { family, count } => {
                    let arguments = self.cut(&mut longer, count);
                    outer.push((longer, shorter));
                    (shorter, longer) = self.add_projection(family, arguments);
                }
            }
        }
    }

    fn promised(&mut self, it: Projection) -> Option<OriginId>
        requires { IsProjection self.old.tables it }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { IfSome result (HasOrigin self.new.tables) }
    {
        let position = match self.promise(it.family)? {
            Promise::Origin(origin) => return Some(origin),
            Promise::Argument(position) => position,
        };
        if position >= it.arguments.len() {
            self.tables.refuse();
            return None;
        }
        match self.tables.region(it.arguments.at(position)) {
            Region::Origin(origin) => Some(origin),
            _ => None,
        }
    }
}

pub fn assumed_projection(relations: &Relations, origin: OriginId) -> Option<Projection>
    ensures { IfSome result (IsProjection relations.now.tables) }
{
    let mut index: u32 = 0;
    while let Some(it) = relations.tables.assumed(index) {
        if it.origin == origin {
            return Some(it);
        }
        index += 1;
    }
    None
}

pub fn required_projection(relations: &Relations, origin: OriginId) -> Option<Projection>
    ensures { IfSome result (IsProjection relations.now.tables) }
{
    let mut index: u32 = 0;
    while let Some(it) = relations.tables.required(index) {
        if it.origin == origin {
            return Some(it);
        }
        index += 1;
    }
    None
}

/// Assumes that the type outlives a placeholder, wherever it has been required to since.
pub fn assume_of_same(relations: &mut Relations, known: Projection, placeholder: OriginId)
    requires { IsProjection relations.old.tables known }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut index: u32 = 0;
    while let Some(other) = relations.tables.required(index) {
        index += 1;
        assume_if_same(relations, known, other, placeholder);
    }
}

fn assume_if_same(
    relations: &mut Relations,
    known: Projection,
    other: Projection,
    placeholder: OriginId,
)
    requires known { IsProjection relations.old.tables known }
    requires other { IsProjection relations.old.tables other }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if other.origin.index() < placeholder.index() || other.family != known.family {
        return;
    }
    if !are_tied(relations, known.arguments, other.arguments) {
        return;
    }
    relations.equate(known.arguments, other.arguments);
    assume_origin(relations, other.origin, placeholder);
}

fn assumes_of(relations: &Relations, family: OriginId) -> bool {
    let mut index: u32 = 0;
    while let Some(it) = relations.tables.assumed(index) {
        if it.family == family {
            return true;
        }
        index += 1;
    }
    false
}

/// A family of one of the function's own witnesses, which has had the `earlier` arguments.
pub fn opaque_family(
    relations: &mut Relations,
    scope: &Scope<'_>,
    family: Family<'_>,
    instance: Instance,
    own: Instance,
    outer: OriginId,
    root: EvidenceId,
    earlier: Regions,
) -> Source
    requires instance { IsInstance relations.old.tables instance }
    requires own { IsInstance relations.old.tables own × EndsWith instance own family }
    requires family {
        IsFamilyOf (reach scope.now) family × IsApplied relations.old.tables instance family
    }
    requires outer { HasOrigin relations.old.tables outer }
    requires root { HasEvidence relations.old.tables root }
    requires earlier { earlier.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsSource relations.new.tables result }
    ensures complete {
        (trait : ℕ) → Implements (world relations.new.tables) relations.new.tables.rows trait result
    }
{
    let at_any = opaque_part(relations, outer, family.index(), root);
    let origin = at_choices(relations, scope.items.items(), at_any, own, root);
    if let Some(promise) = promise_of(relations, scope, family, instance, own, earlier) {
        let of_type = opaque_part(relations, origin, FAMILY_TYPE, root);
        if relations.promise(of_type).is_none() {
            relations.tables.push_promise((of_type, promise));
        }
    }

    let (front, types) = (
        relations.concat(own.lifetimes, earlier),
        type_regions(relations, own),
    );
    Source::Applied {
        origin,
        root,
        arguments: relations.concat(front, types),
    }
}

/// An impl may choose its value by the witnesses that it gets, so other witnesses give another origin.
/// It may also keep only some of the types, so it matters how many regions each argument has.
fn at_choices(
    relations: &mut Relations,
    items: &Items,
    mut origin: OriginId,
    own: Instance,
    root: EvidenceId,
) -> OriginId
    requires origin { HasOrigin relations.old.tables origin }
    requires own { IsInstance relations.old.tables own }
    requires root { HasEvidence relations.old.tables root }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasOrigin relations.new.tables result }
{
    for &step in &choices(relations, items, own) {
        origin = opaque_part(relations, origin, step, root);
    }
    origin
}

const AT_IMPL: u32 = u32::MAX;

const AT_OWN: u32 = u32::MAX - 1;

const AT_POINTER: u32 = u32::MAX - 2;

const AT_REGIONS: u32 = u32::MAX - 3;

/// Numbers for all that an impl can tell of the arguments, which leaves out types that have no witness
/// or region. Each group starts with a number that no part has, and the argument's place in the walk.
fn choices(relations: &Relations, items: &Items, own: Instance) -> Vec<u32>
    requires { IsInstance relations.now.tables own }
{
    let (mut path, mut pending, mut place) = (Vec::new(), Stack::new(), 0);
    pending.push(own.arguments);
    while let Some(mut rest) = pending.pop() {
        let Some(argument) = rest.pop_front() else {
            continue;
        };
        pending.push(rest);
        place = successor(place);
        add_regions(relations.argument_regions(argument), place, &mut path);
        match choice_in(relations, items, argument) {
            Some(Source::Impl(id, instance)) => {
                let bits = id.to_bits();
                let (high, low) = (bits / 0x1_0000_0000, bits % 0x1_0000_0000);
                path.extend_from_slice(&[AT_IMPL, place, high as u32, low as u32]);
                pending.push(instance.arguments);
            }
            Some(Source::Opaque(origin) | Source::Applied { origin, .. }) => {
                path.extend_from_slice(&[AT_OWN, place, origin.index()]);
            }
            Some(Source::Pointer { output }) => {
                path.extend_from_slice(&[AT_POINTER, place, output.len()]);
            }
            _ => {}
        }
    }
    path
}

fn add_regions(regions: Regions, place: u32, path: &mut Vec<u32>) {
    if !regions.is_empty() {
        path.extend_from_slice(&[AT_REGIONS, place, regions.len()]);
    }
}

/// Where an argument comes from, if it is a witness of a trait with parts.
fn choice_in(relations: &Relations, items: &Items, argument: ArgumentId) -> Option<Source>
    requires { HasArgument relations.now.tables argument }
    ensures { IfSome result λ it. arguments_of_source it ≤ relations.now.tables.arguments }
{
    let mut id = match relations.tables.argument(argument) {
        Argument::Witness(known) => known,
        Argument::Assumed(_, origin) => return Some(Source::Opaque(origin)),
        _ => return None,
    };
    while let Source::General { shown, .. } = relations.tables.evidence(id).source {
        id = shown;
    }
    let evidence = relations.tables.evidence(id);
    match evidence.source {
        Source::Impl(..) if !has_parts(items, evidence.trait_id) => None,
        source => Some(source),
    }
}

/// Any but `Self`.
fn has_parts(items: &Items, trait_id: ItemId) -> bool {
    match items.find(trait_id) {
        Some(item) => matches!(item.kind(), ItemKind::Trait(it) if it.parts().len() > 1),
        None => true,
    }
}

fn promise_of(
    relations: &mut Relations,
    scope: &Scope<'_>,
    family: Family<'_>,
    instance: Instance,
    own: Instance,
    earlier: Regions,
) -> Option<Promise>
    requires instance { IsInstance relations.old.tables instance }
    requires own { IsInstance relations.old.tables own × EndsWith instance own family }
    requires family {
        IsFamilyOf (reach scope.now) family × IsApplied relations.old.tables instance family
    }
    requires earlier { earlier.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IfSome result (IsPromise relations.new.tables) }
{
    let inherited = instance.lifetimes.len() - own.lifetimes.len();
    for &bound in scope.clauses(family) {
        match bound {
            _ if !family.promises(bound) => {}
            Outlives::Type(_, Lifetime::Declared(index)) if index >= inherited => {
                return Some(Promise::Argument(index - inherited));
            }
            Outlives::Type(_, lifetime) => {
                // The trait's lifetime has to be the same at every use.
                if let Region::Origin(origin) = relations.region_of(lifetime, &instance)
                    && (lifetime == Lifetime::Static || earlier.is_empty())
                    && matches!(relations.tables.holder(origin), Holder::Caller)
                {
                    return Some(Promise::Origin(origin));
                }
            }
            _ => {}
        }
    }
    None
}

/// `longer` may start with a part of `owner` under a `for<..>`, which was opened only to read a bound.
pub fn promise_at_any_lifetimes(
    relations: &mut Relations,
    owner: OriginId,
    longer: Regions,
    shorter: OriginId,
)
    requires longer { longer.end ≤ relations.old.tables.regions }
    requires shorter { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if let Some((family, promise)) = general_promise(relations, longer, shorter)
        && relations.is_part_of(family, owner)
    {
        relations.tables.push_promise((family, promise));
        assume_promised_of(relations, family);
    }
}

/// For the types that were assumed before the family's promise was read.
fn assume_promised_of(relations: &mut Relations, family: OriginId)
    ensures { Grows relations.old.tables relations.new.tables }
{
    let mut index: u32 = 0;
    while let Some(it) = relations.tables.assumed(index) {
        index += 1;
        if it.family == family
            && let Some(promised) = relations.promised(it)
        {
            assume_origin(relations, it.origin, promised);
        }
    }
}

/// Like `pop_held`, for a list that is assumed to outlive something.
#[inline]
pub fn pop_assumed(relations: &mut Relations, rest: &mut Regions) -> Option<OriginId>
    requires { rest.old.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures rest { rest.new.end ≤ relations.new.tables.regions }
    ensures valid { IfSome result (HasOrigin relations.new.tables) }
{
    let first = rest.pop_front()?;
    let origin = match relations.tables.region(first) {
        Region::Origin(origin) => origin,
        Region::Bound { .. } => return None,
        Region::Applied { family, count } => {
            let arguments = relations.cut(rest, count);
            assumed_origin(relations, family, arguments)
        }
    };
    if relations.unheld.contains(first) {
        None
    } else {
        Some(origin)
    }
}

#[cold]
fn assumed_origin(relations: &mut Relations, family: OriginId, arguments: Regions) -> OriginId
    requires family { HasOrigin relations.old.tables family }
    requires arguments { arguments.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { HasOrigin relations.new.tables result }
{
    if let Some(known) = find_assumed(relations, family, arguments) {
        return known.origin;
    }

    let projection = Projection {
        origin: add_given_like(relations, family),
        family,
        arguments,
    };
    relations.tables.push_assumed(projection);
    if let Some(promised) = relations.promised(projection) {
        assume_origin(relations, projection.origin, promised);
    }
    projection.origin
}

/// Whether an origin is that of an assumed type, which a list has at this position.
pub fn is_projection_at(
    relations: &Relations,
    mut regions: Regions,
    position: u32,
    origin: OriginId,
) -> bool
    requires ids { regions.end ≤ relations.now.tables.regions }
    requires position { position < regions.end - regions.start }
{
    let Some(
        Projection {
            family,
            mut arguments,
            ..
        },
    ) = assumed_projection(relations, origin)
    else {
        return false;
    };

    let first = regions.at(position);
    regions.split_front(position + 1);
    let mut is_same = relations.tables.region(first)
        == (Region::Applied {
            family,
            count: arguments.len(),
        });
    while let (Some(own), Some(other)) = (arguments.pop_front(), regions.pop_front()) {
        is_same &= relations.tables.region(own) == relations.tables.region(other);
    }
    is_same
}

/// Adds the flows that had to wait for all the others, into each origin from `first` on.
pub fn decide_projections(relations: &mut Relations, first: OriginId)
    ensures { Grows relations.old.tables relations.new.tables }
{
    let last = relations.tables.step();
    while let Some((projection, step)) = relations.tables.pop_undecided() {
        if projection.origin.index() < first.index() {
            relations.tables.push_undecided((projection, step));
            break;
        }

        relations.tables.set_step(step);
        match find_assumed(relations, projection.family, projection.arguments) {
            // The flows that tie them may be on another path, so they are tied here too.
            Some(assumed) => {
                relations.equate(assumed.arguments, projection.arguments);
                relations.flow(assumed.origin, projection.origin);
            }
            None => relations.flow_from_arguments(projection),
        }
    }
    relations.tables.set_step(last);
}

fn find_assumed(
    relations: &mut Relations,
    family: OriginId,
    arguments: Regions,
) -> Option<Projection>
    requires family { HasOrigin relations.old.tables family }
    requires arguments { arguments.end ≤ relations.old.tables.regions }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IfSome result (IsProjection relations.new.tables) }
{
    let mut position: u32 = 0;
    loop {
        let assumed = relations.tables.assumed(position)?;
        if assumed.family == family && are_tied(relations, assumed.arguments, arguments) {
            return Some(assumed);
        }
        position += 1;
    }
}

/// Whether each origin of two lists flows into the other's at some step.
fn are_tied(relations: &mut Relations, mut left: Regions, mut right: Regions) -> bool
    requires left { left.end ≤ relations.old.tables.regions }
    requires right { right.end ≤ relations.old.tables.regions }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if left.len() != right.len() {
        return false;
    }
    while let (Some(first), Some(second)) = (left.pop_front(), right.pop_front()) {
        let is_equal = match (
            relations.tables.region(first),
            relations.tables.region(second),
        ) {
            (Region::Origin(a), Region::Origin(b)) => {
                flows_to(relations, a, b) && flows_to(relations, b, a)
            }
            (a, b) => a == b,
        };
        if !is_equal {
            return false;
        }
    }
    true
}

pub fn flows_to(relations: &mut Relations, from: OriginId, to: OriginId) -> bool
    requires from { HasOrigin relations.old.tables from }
    requires to { HasOrigin relations.old.tables to }
    ensures { Grows relations.old.tables relations.new.tables }
{
    relations.tables.start_search(from);
    while let Some(origin) = relations.tables.next_found() {
        if origin == to || origin == static_origin() {
            return true;
        }
        relations.tables.search_forward();
    }
    false
}
