// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's lifetime bounds, such as `trait Any: 'static`, hold wherever a witness of it is given.
//!
//! A witness's part may be the very impl that is being checked, which must not prove itself. So each impl
//! shows again the bounds of its parts and their supertraits. A body assumes only those, and the bounds
//! of a part that isn't a supertrait count only for the witness's own unknown associated types.
//!
//! Parts may have parts forever, so those of a witness are read once the body names one of them.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasEvidence, HasOrigin, IsUnread };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use HasPart, Serves };
ghost { from Rattle.borrowck.specs.Internal.Terms.Instances use IsRequiring };
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use only_growth };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::context::Scope;
use crate::families::Clauses;
use crate::families::openings::{note_subject, starts_opened};
use crate::families::projections::{assumed_projection, pop_assumed, promise_at_any_lifetimes};
use crate::ids::{EvidenceId, OriginId};
use crate::regions::terms::{Frame, Next, OnDone, OnEvidence, Task, Value};
use crate::regions::{Regions, Relations};
use crate::signature::{Requiring, assume_origin};
use crate::witnesses::Source;
use crate::witnesses::bounds::own_uncached;
use crate::witnesses::instances::trait_instance;
use base::{ItemId, SmallVec};
use stack::{Stack, Step};
use types::{Head, Item, ItemKind, Items, Part, Ty};

/// Promises that have yet to be assumed.
#[derive(Clone, Copy)]
pub struct Unread {
    pub evidence: EvidenceId,
    /// The witness whose impl shows them.
    pub owner: OriginId,
    pub which: Promises,
}

impl Unread {
    fn of_part(self, part: EvidenceId) -> Self
        ensures { result.evidence ≡ part }
    {
        let which = match self.which {
            Promises::All => Promises::All,
            Promises::OnParts | Promises::OfParts => Promises::OnParts,
        };
        Unread {
            evidence: part,
            owner: self.owner,
            which,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Promises {
    /// Those of the trait and its supertraits.
    All,
    /// The same, but only about parts of the owner.
    OnParts,
    /// Those of each part that isn't a supertrait, about parts of the owner.
    OfParts,
}

// Requiring

/// Those of the trait that the witness shows, and of its supertraits.
pub fn require_promises(relations: &mut Relations, scope: &Scope<'_>, id: EvidenceId)
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables id }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let shown = relations.tables.evidence(id).trait_id;
    if !recalls_promise(relations, scope, shown) {
        return;
    }
    require_of_trait(relations, scope, id);

    // Each witness on the way down, with the next of its parts to try.
    let mut path = Stack::new();
    path.push((id, 0));
    while let Some((whole, index)) = path.pop() {
        let trait_id = relations.tables.evidence(whole).trait_id;
        if index >= scope.items.part_count(trait_id) {
            continue;
        }
        path.push((whole, index + 1));
        if is_promising(relations, scope, whole, index, true) {
            let part = relations.part_evidence(scope, whole, index);
            require_of_trait(relations, scope, part);
            path.push((part, 0));
        }
    }
}

fn require_of_trait(relations: &mut Relations, scope: &Scope<'_>, id: EvidenceId)
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables id }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let bounds = bounds_of(relations, scope, id);
    relations.run(scope, Task::RequireOutlives(bounds));
}

fn bounds_of<'a>(relations: &mut Relations, scope: &Scope<'a>, id: EvidenceId) -> Requiring<'a>
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables id }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsRequiring scope.now relations.new.tables result }
{
    let evidence = relations.tables.evidence(id);
    let (item, _) = scope.items.trait_item(evidence.trait_id);
    let instance = trait_instance(relations, scope, id);
    Requiring::new(relations, scope, item, instance)
}

/// Whether the part is a witness that may promise something, and a supertrait's if that is wanted.
fn is_promising(
    relations: &mut Relations,
    scope: &Scope<'_>,
    whole: EvidenceId,
    index: u32,
    is_supertrait: bool,
) -> bool
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasEvidence relations.old.tables whole }
    ensures value {
        IsTrue result → (trait : ℕ) × HasPart relations.old.tables whole index (Some trait)
    }
    ensures same { relations.new.tables ≡ relations.old.tables }
{
    let trait_id = relations.tables.evidence(whole).trait_id;
    if index < scope.items.part_count(trait_id)
        && let Some((home, bound)) = scope.part_bound(trait_id, index)
        && let Some(shown) = types::trait_in(home.table, bound)
        && scope.items.is_supertrait(trait_id, index) == is_supertrait
    {
        return recalls_promise(relations, scope, shown);
    }
    false
}

// Assuming

/// A caller gives the first `chosen` parameters. A later witness comes from a `dyn` that may never be opened, so
/// it says nothing of the caller's types.
pub fn assume_promises(relations: &mut Relations, scope: &Scope<'_>, chosen: usize)
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let clauses = relations.families.enter(Clauses::Ignored);
    for offset in 0..relations.tables.own().arguments.len() {
        queue_parameter(
            relations,
            scope,
            Ty::from_index(offset),
            (offset as usize) < chosen,
        );
    }
    relations.families.clauses = clauses;
    read_promises(relations, scope);
}

fn queue_parameter(relations: &mut Relations, scope: &Scope<'_>, parameter: Ty, is_given: bool)
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if scope.table.has(parameter)
        && let Some(trait_id) = scope.shows(parameter)
        && recalls_promise(relations, scope, trait_id)
    {
        let within = own_uncached(relations);
        let evidence = relations.evidence_of(scope, scope.home(), parameter, within);
        if let Some(owner) = origin_of(relations, evidence) {
            relations.tables.push_unread(Unread {
                evidence,
                owner,
                which: if is_given {
                    Promises::All
                } else {
                    Promises::OnParts
                },
            });
        }
    }
}

/// If it is one of the function's own witnesses, or a part of one.
pub fn origin_of(relations: &Relations, id: EvidenceId) -> Option<OriginId>
    requires { HasEvidence relations.now.tables id }
{
    match relations.tables.evidence(id).source {
        Source::Opaque(origin) | Source::Applied { origin, .. } => Some(origin),
        _ => None,
    }
}

/// Assumes those that are queued. This has to come before asking what is assumed.
#[inline]
pub fn read_promises(relations: &mut Relations, scope: &Scope<'_>)
    requires { Serves scope.now relations.old.tables }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if let Some(outer) = start_reading(relations) {
        relations.run(scope, Task::Promises(outer));
    }
}

/// What `Task::Promises` takes, unless no promise is queued or that task is running.
#[inline]
pub fn start_reading(relations: &mut Relations) -> Option<Clauses>
    ensures { relations.new.tables ≡ relations.old.tables }
{
    if relations.is_reading_promises || !relations.tables.has_unread() {
        return None;
    }
    relations.is_reading_promises = true;
    Some(relations.families.enter(Clauses::Ignored))
}

pub fn read_next<'a>(relations: &mut Relations, scope: &Scope<'a>, outer: Clauses) -> Next<'a>
    requires { Serves scope.now relations.old.tables }
    ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
{
    let Some(unread) = relations.tables.pop_unread() else {
        relations.is_reading_promises = false;
        relations.families.clauses = outer;
        return Step::Done(Value::Nothing);
    };
    let reading = Reading {
        unread,
        next: 0,
        outer,
    };
    if let Promises::OfParts = unread.which {
        return reading.read_rest(relations, scope);
    }
    reading.assume_own(relations, scope)
}

/// Promises whose parts before the next have been queued.
#[derive(Clone, Copy)]
pub struct Reading {
    unread: Unread,
    next: u32,
    outer: Clauses,
}

impl Reading {
    fn assume_own<'a>(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires serves { Serves scope.now relations.old.tables }
        requires unread { IsUnread relations.old.tables self.unread }
        ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
    {
        let unread = self.unread;
        relations
            .openings
            .note_witness(&relations.tables, unread.evidence);
        if let Some(origin) = origin_of(relations, unread.evidence) {
            relations.tables.keep_evidence(origin, unread.evidence);
        }
        let bounds = bounds_of(relations, scope, unread.evidence).promised_by(self.unread);
        Step::Call(
            Task::RequireOutlives(bounds),
            Frame::Done(OnDone::Promised(self)),
        )
    }

    pub fn read_rest<'a>(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { Serves scope.now relations.old.tables × IsUnread relations.old.tables self.unread }
        ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
    {
        let (unread, outer) = (self.unread, self.outer);
        let whole = unread.evidence;
        let trait_id = relations.tables.evidence(whole).trait_id;
        let of_supertraits = !matches!(unread.which, Promises::OfParts);
        for index in self.next..scope.items.part_count(trait_id) {
            if is_promising(relations, scope, whole, index, of_supertraits) {
                let frame = OnEvidence::Promising(Reading {
                    unread,
                    next: index + 1,
                    outer,
                });
                return Step::Call(Task::PartEvidence(whole, index), Frame::Evidence(frame));
            }
        }
        Step::Tail(Task::Promises(outer))
    }

    pub fn after_part<'a>(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        part: EvidenceId,
    ) -> Next<'a>
        requires state {
            Serves scope.now relations.old.tables × IsUnread relations.old.tables self.unread
        }
        requires part { HasEvidence relations.old.tables part }
        ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
    {
        self.queue_part(relations, part);
        self.read_rest(relations, scope)
    }

    fn queue_part(self, relations: &mut Relations, part: EvidenceId)
        requires unread { IsUnread relations.old.tables self.unread }
        requires part { HasEvidence relations.old.tables part }
        ensures { Grows relations.old.tables relations.new.tables }
    {
        // `next` has passed the part already.
        let index = self.next.saturating_sub(1);
        note_subject(relations, self.unread.evidence, index, part);
        relations.tables.push_unread(self.unread.of_part(part));
    }
}

/// For one bound of a trait.
pub fn assume_promised(
    relations: &mut Relations,
    promises: Unread,
    mut longer: Regions,
    shorter: OriginId,
)
    requires longer { longer.end ≤ relations.old.tables.regions }
    requires shorter { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    relations.openings.end_bound();
    while !longer.is_empty() {
        promise_at_any_lifetimes(relations, promises.owner, longer, shorter);
        let is_opened = starts_opened(relations, promises.evidence, longer);
        if let Some(origin) = pop_assumed(relations, &mut longer)
            && !is_opened
        {
            assume_of_origin(relations, promises, origin, shorter);
        }
    }
}

fn assume_of_origin(
    relations: &mut Relations,
    promises: Unread,
    longer: OriginId,
    shorter: OriginId,
)
    ensures { Grows relations.old.tables relations.new.tables }
{
    let part = match assumed_projection(relations, longer) {
        Some(it) => it.family,
        None => longer,
    };
    if relations.is_part_of(part, promises.owner) || matches!(promises.which, Promises::All) {
        assume_origin(relations, longer, shorter);
    }
}

fn recalls_promise(relations: &mut Relations, scope: &Scope<'_>, trait_id: ItemId) -> bool
    ensures { relations.new.tables ≡ relations.old.tables }
{
    if let Some(found) = relations.promising.get(trait_id) {
        return found != 0;
    }
    let found = may_promise(scope.items.items(), trait_id);
    relations.promising.insert(trait_id, found as usize);
    found
}

/// Whether the trait, or one that its parts name, has a lifetime bound.
fn may_promise(items: &Items, trait_id: ItemId) -> bool {
    let (mut traits, mut next) = (SmallVec::from_slice(&[trait_id]), 0);
    while let Some(&id) = traits.as_slice().get(next) {
        next += 1;
        if let Some(item) = items.find(id) {
            if !item.generics().outlives().is_empty() {
                return true;
            }
            add_parts(item, &mut traits);
        }
    }
    false
}

fn add_parts(item: &Item, traits: &mut SmallVec<ItemId>) {
    let ItemKind::Trait(it) = item.kind() else {
        return;
    };
    for part in it.parts() {
        if let &Part::Witness(bound) = part
            && item.table().has(bound)
            && let Head::Bound { trait_id, .. } = item.table().head_at(bound)
            && !traits.as_slice().contains(&trait_id)
        {
            traits.push(trait_id);
        }
    }
}
