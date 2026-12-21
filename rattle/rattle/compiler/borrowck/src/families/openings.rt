// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a trait's bounds on an unknown associated type hold at any lifetimes.
//!
//! A bound under a `for<..>` is read once, at new origins, and holds only in that binder's range. What it
//! promises of a type serves other lifetimes only if the type can't be named outside that range:
//!
//! - In `for<'a> Trait<'a>`, that is so of the associated types of `Trait<'a>`.
//! - In `for<'a> Self::Item<'a>: Trait`, it is so of `Item`, unless another type narrows `'a`.

ghost { from Rattle.borrowck.specs.Ids.Tables use HasEvidence, HasOrigin, IsPromise, IsSource };
ghost { from Rattle.known.specs.Families use IsFamilyOf };
ghost { from Rattle.known.specs.Scopes use reach };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::Scope;
use crate::families::projections::Promise;
use crate::ids::{EvidenceId, OriginId};
use crate::origins::{Holder, static_origin};
use crate::regions::{Region, Regions, Relations};
use crate::tables::Tables;
use crate::witnesses::lasting::are_callers;
use crate::witnesses::promises::origin_of;
use crate::witnesses::{Evidence, Source};
use types::Family;

/// A witness or one of its parts, at distinct origins that the caller doesn't choose.
#[derive(Drop)]
struct Opening {
    of: OriginId,
    origins: Vec<OriginId>,
}

#[derive(Drop)]
pub struct Openings {
    /// The witnesses whose promises are read under a `for<..>`.
    witnesses: Vec<EvidenceId>,
    /// What is promised of these holds at any lifetimes.
    general: Vec<Opening>,
    /// Each family with lifetime clauses that the bound being read has named, or `None` for one that
    /// isn't an `Opening`.
    conditional: Vec<Option<Opening>>,
}

impl Openings {
    pub fn new() -> Self {
        Openings {
            witnesses: Vec::new(),
            general: Vec::new(),
            conditional: Vec::new(),
        }
    }

    pub fn clear(&mut self) {
        self.witnesses.clear();
        self.general.clear();
        self.conditional.clear();
    }

    /// Its promises are about to be read.
    pub fn note_witness(&mut self, tables: &Tables, witness: EvidenceId)
        requires { HasEvidence tables.now witness }
    {
        let source = tables.evidence(witness).source;
        if matches!(source, Source::Applied { .. } | Source::General { .. }) {
            self.witnesses.push(witness);
        }
        if let Some(opening) = opened_witness(tables, source) {
            self.general.push(opening);
        }
    }

    /// The bound that is being read names this family.
    pub fn note_family(
        &mut self,
        tables: &Tables,
        scope: &Scope<'_>,
        family: Family<'_>,
        source: Source,
    )
        requires family { IsFamilyOf (reach scope.now) family }
        requires source { IsSource tables.now source }
    {
        if has_clause(scope, family) {
            self.conditional.push(opened_witness(tables, source));
        }
    }

    pub fn end_bound(&mut self) {
        self.conditional.clear();
    }
}

/// Ends the bound of a part of `whole`, and makes its subject general if it ranges over all of that.
pub fn note_subject(relations: &mut Relations, whole: EvidenceId, index: u32, part: EvidenceId)
    requires whole { HasEvidence relations.old.tables whole }
    requires part { HasEvidence relations.old.tables part }
    ensures { relations.new.tables ≡ relations.old.tables }
{
    if let Some(subject) = opened_subject(relations, whole, index, part)
        && has_only_own_clauses(relations, &subject)
    {
        relations.openings.general.push(subject);
    }
    relations.openings.end_bound();
}

/// If `longer` starts with an unknown associated type, what its family is promised at any lifetimes.
pub fn general_promise(
    relations: &Relations,
    longer: Regions,
    shorter: OriginId,
) -> Option<(OriginId, Promise)>
    requires longer { longer.end ≤ relations.now.tables.regions }
    requires shorter { HasOrigin relations.now.tables shorter }
    ensures {
        IfSome result
          λ it. HasOrigin relations.now.tables it.0 × IsPromise relations.now.tables it.1
    }
{
    let ty = opened_type(relations, longer)?;
    if !is_general(relations, &ty) {
        return None;
    }
    if matches!(relations.tables.holder(shorter), Holder::Caller) {
        return Some((ty.of, Promise::Origin(shorter)));
    }
    let position = ty.origins.iter().position(|&it| it == shorter)?;
    Some((ty.of, Promise::Argument(u32::try_from(position).ok()?)))
}

/// Whether `longer` starts with an unknown associated type at the origins of the witness's `for<..>`.
/// Nothing is assumed of just that type, since a binding can tie them to lifetimes outside the range.
pub fn starts_opened(relations: &Relations, witness: EvidenceId, longer: Regions) -> bool
    requires { longer.end ≤ relations.now.tables.regions }
{
    let Some((_, arguments)) = first_type(relations, longer) else {
        return false;
    };
    relations.openings.witnesses.contains(&witness) && !are_callers(&relations.tables, arguments)
}

fn has_clause(scope: &Scope<'_>, family: Family<'_>) -> bool
    requires { IsFamilyOf (reach scope.now) family }
{
    for &bound in scope.clauses(family) {
        if !family.promises(bound) {
            return true;
        }
    }
    false
}

fn is_general(relations: &Relations, ty: &Opening) -> bool {
    ty.origins.is_empty()
        || relations
            .openings
            .general
            .iter()
            .any(|it| is_within(relations, ty, it))
}

fn has_only_own_clauses(relations: &Relations, ty: &Opening) -> bool {
    let named = &relations.openings.conditional;
    named.iter().all(|it| matches!(it, Some(family) if is_within(relations, ty, family)))
}

/// Whether it is the other or a part of it, at the same origins.
fn is_within(relations: &Relations, ty: &Opening, other: &Opening) -> bool {
    ty.origins == other.origins && (ty.of == other.of || relations.is_part_of(ty.of, other.of))
}

/// The subject of a part's bound, if it is at lifetimes that this bound binds and its types don't narrow.
fn opened_subject(
    relations: &Relations,
    whole: EvidenceId,
    index: u32,
    part: EvidenceId,
) -> Option<Opening>
    requires whole { HasEvidence relations.now.tables whole }
    requires part { HasEvidence relations.now.tables part }
{
    let tables = &relations.tables;
    let mut bound = tables.evidence(part);

    // A binding may give a witness that was opened elsewhere.
    if origin_of(relations, part)? != tables.find_part(origin_of(relations, whole)?, index)? {
        return None;
    }
    let regions = relations.argument_regions(bound.of.arguments.pop_front()?);
    let subject = opened_type(relations, regions)?;
    (binds_all(&bound, &subject) && !narrows(tables, &bound, &subject)).then_some(subject)
}

fn binds(bound: &Evidence, origin: OriginId) -> bool {
    bound.of.binder.offset_of(origin).is_some()
}

fn binds_all(bound: &Evidence, ty: &Opening) -> bool {
    ty.origins.iter().all(|&origin| binds(bound, origin))
}

/// Whether the bound's types imply something that may fail at some of the type's lifetimes. Any other
/// lifetime that it binds may be as short as they need.
fn narrows(tables: &Tables, bound: &Evidence, ty: &Opening) -> bool
    requires { bound.now.opened.end ≤ tables.now.opened }
{
    let mut implied = bound.opened;
    while let Some(pair) = implied.pop_front() {
        let (longer, shorter) = tables.opened(pair);
        let is_free = binds(bound, shorter) && !ty.origins.contains(&shorter);
        if longer != shorter && longer != static_origin() && !is_free {
            return true;
        }
    }
    false
}

fn opened_witness(tables: &Tables, source: Source) -> Option<Opening>
    requires { IsSource tables.now source }
{
    match source {
        Source::Applied {
            origin,
            arguments,
            ..
        } => opening(tables, origin, arguments),
        _ => None,
    }
}

fn opened_type(relations: &Relations, regions: Regions) -> Option<Opening>
    requires { regions.end ≤ relations.now.tables.regions }
    ensures { IfSome result λ it. HasOrigin relations.now.tables it.of }
{
    let (family, arguments) = first_type(relations, regions)?;
    opening(&relations.tables, family, arguments)
}

/// The family and arguments of the unknown associated type that a list starts with.
fn first_type(relations: &Relations, mut regions: Regions) -> Option<(OriginId, Regions)>
    requires { regions.end ≤ relations.now.tables.regions }
    ensures {
        IfSome result
          λ it. HasOrigin relations.now.tables it.0 × (it.1.end ≤ relations.now.tables.regions)
    }
{
    let first = regions.pop_front()?;
    let Region::Applied { family, count } = relations.tables.region(first) else {
        return None;
    };
    if count > regions.len() || relations.unheld.contains(first) {
        return None;
    }
    Some((family, regions.split_front(count)))
}

fn opening(tables: &Tables, of: OriginId, mut arguments: Regions) -> Option<Opening>
    requires { arguments.end ≤ tables.now.regions }
    ensures { IfSome result λ it. it.of ≡ of }
{
    let mut origins = Vec::new();
    while let Some(argument) = arguments.pop_front() {
        let Region::Origin(origin) = tables.region(argument) else {
            return None;
        };
        if matches!(tables.holder(origin), Holder::Caller) || origins.contains(&origin) {
            return None;
        }
        origins.push(origin);
    }
    Some(Opening { of, origins })
}
