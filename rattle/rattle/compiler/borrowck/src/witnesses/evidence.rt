// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a witness shows.

ghost {
  from Rattle.borrowck.specs.Ids.Tables use Grows, HasArgument, HasEvidence, IsInstance, world
};
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    AreForImpl, HasPart, IsWritten, Serves, Shows, SuppliesAll, shown_in
};
ghost {
  from Rattle.borrowck.specs.Internal.Terms.Evidence use
    HasWitnessPart, IsAssumed, IsImplAt, IsNoParameter, ReadsWitness
};
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost {
  from Rattle.borrowck.specs.Internal.Terms.Outcomes use
    IsOn, evidence_for, evidence_in, evidence_of, that_evidence
};
ghost { from Rattle.known.specs.Roles use IsFor, witness };
ghost { from Rattle.known.specs.Scopes use reach };
ghost { from Rattle.known.specs.World use Describes, IsImpl };
ghost { from Rattle.types.specs.Checks.Kinds use impl_shows, shows, trait_in };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::context::Scope;
use crate::families::applying::Naming;
use crate::families::bindings::find_fixed_witness;
use crate::families::fixes_any_witness;
use crate::families::members::require_limits;
use crate::ids::{ArgumentId, EvidenceId, OriginId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::shapes::{Entry, binder_count};
use crate::regions::terms::{
    Frame, Next, OnBound, OnDone, OnEvidence, OnInstance, OnRegions, Task, Term, Value,
};
use crate::regions::{Argument, Instance, Regions, Relations};
use crate::signature::{Requiring, at_home};
use crate::witnesses::bounds::{OwnBound, Started, start_bound};
use crate::witnesses::built_in::Rule;
use crate::witnesses::general::{apply_to_binder, finish_part, is_closed, reopen, takes_lifetimes};
use crate::witnesses::instances::{Use, trait_instance};
use crate::witnesses::meeting::Wanted;
use crate::witnesses::range::require_opened_well_formed;
use crate::witnesses::reading::{
    bound_of_part, header_in, is_on_family, witness_of_impl, written_in,
};
use crate::witnesses::stored::{Start, is_stored};
use crate::witnesses::unconditional::is_self_contained;
use crate::witnesses::{Evidence, Source, Written, copy_opened, fixed_in, source_of_part};
use base::ItemId;
use limits::MAX_UNSHARED_ORIGINS;
use stack::Step;
use std::mem::replace;
use types::{Head, Item, Ty};

/// `subject` has the regions that its `Self` will be equated with, or none.
pub fn read_witness<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    term: Term<'a>,
    subject: Regions,
) -> Next<'a>
    requires reads { ReadsWitness scope.now relations.old.tables term }
    requires subject { subject.end ≤ relations.old.tables.regions }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables
            (shown_in relations.old.tables term.home term.ty))
          relations.new.tables result
    }
{
    if let Head::Parameter(index) = scope.head(term.home, term.ty) {
        return read_parameter(relations, scope, term.instance.arguments.at(index));
    }
    if is_stored(&term.instance) {
        return read_written(relations, scope, term, subject);
    } else if !is_remembered(&term.instance) {
        return read_written(relations, scope, term, IdRange::empty());
    }
    if let Some(known) = remembered(relations, term.ty) {
        return Step::Done(Value::Evidence(known));
    }
    enter_witness(relations);
    let frame = OnEvidence::Own(term.ty, Start::now(relations), subject);
    Step::Call(Task::WrittenEvidence(term, subject), Frame::Evidence(frame))
}

#[inline]
fn remembered(relations: &mut Relations, ty: Ty) -> Option<EvidenceId>
    ensures same { relations.new.tables ≡ relations.old.tables }
    ensures valid { IfSome result (HasEvidence relations.old.tables) }
    ensures shows {
        let tables = relations.old.tables in
        IfSome result λ id. Shows tables id (shows (world tables) tables.table tables.generics ty)
    }
{
    let known = match relations.tables.entry(ty) {
        Entry::Witness(known) => return Some(known),
        Entry::Recent(known, _) => known,
        _ => return None,
    };
    let origins = relations.kept.origins_of(ty);
    let may_read_promises = relations.is_reading_promises || relations.tables.has_unread();
    if origins > 0 && relations.kept.reuses(known, origins, may_read_promises) {
        return Some(known);
    }
    None
}

/// The evidence for a witness, if it is already known. A `for<..>` is opened for each use.
#[inline]
pub fn known_evidence(
    relations: &Relations,
    scope: &Scope<'_>,
    term: &Term<'_>,
) -> Option<EvidenceId>
    requires { ReadsWitness scope.now relations.now.tables term.now }
    ensures valid { IfSome result (HasEvidence relations.now.tables) }
    ensures shows {
        IfSome result λ id.
          Shows relations.now.tables id (shown_in relations.now.tables term.now.home term.now.ty)
    }
{
    if let Head::Parameter(index) = scope.head(term.home, term.ty) {
        if let Argument::Witness(known) = relations
            .tables
            .argument(term.instance.arguments.at(index))
        {
            if is_closed(relations, known) {
                return None;
            }
            return Some(known);
        }
    } else if is_remembered(&term.instance)
        && let Entry::Witness(known) = relations.tables.entry(term.ty)
    {
        return Some(known);
    }
    None
}

/// The evidence that was last read for one of the body's witnesses, inside the outermost one, if that
/// was for the same `Self`.
#[inline]
pub fn recent_evidence(
    relations: &Relations,
    scope: &Scope<'_>,
    term: &Term<'_>,
    subject: Regions,
) -> Option<EvidenceId>
    requires reads { ReadsWitness scope.now relations.now.tables term.now }
    requires subject { subject.end ≤ relations.now.tables.regions }
    ensures valid { IfSome result (HasEvidence relations.now.tables) }
    ensures shows {
        IfSome result λ id.
          Shows relations.now.tables id (shown_in relations.now.tables term.now.home term.now.ty)
    }
{
    if is_remembered(&term.instance)
        && let Entry::Recent(known, earlier) = relations.tables.entry(term.ty)
        && relations.are_same(earlier, subject)
        && !is_only_kept(relations, scope, term, known)
    {
        return Some(known);
    }
    None
}

/// Whether a walk that keeps nothing for later calls wouldn't have it.
fn is_only_kept(relations: &Relations, scope: &Scope<'_>, term: &Term<'_>, id: EvidenceId) -> bool
    requires { ReadsWitness scope.now relations.now.tables term.now }
{
    relations.kept.origins_of(term.ty) > 0
        && (relations.witness_depth == 0
            || relations.kept.is_from_before(id)
            || term.home.table.mentions_family_at(term.ty))
}

/// Under an open `for<..>`, a witness shows something else at each use.
#[inline]
fn is_remembered(instance: &Instance) -> bool
    ensures { IsTrue result → instance.now.is_own ≡ true }
{
    instance.is_own && instance.binder.is_empty()
}

/// Keeps the evidence for one of the body's witnesses, unless it names a family. If it has inferred
/// origins, it is kept until the outermost witness ends, for bounds on the same origins. A very large
/// one is kept for any bound, as it may repeat very often. In a chain of calls, it may be kept for the next.
pub fn remember<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    ty: Ty,
    start: Start,
    id: EvidenceId,
    subject: Regions,
) -> Next<'a>
    requires subject { subject.end ≤ relations.old.tables.regions }
    requires ty { Has scope.now.table.now ty }
    requires id { HasEvidence relations.old.tables id }
    requires shows {
        let tables = relations.old.tables in
        Shows tables id (shows (world tables) tables.table tables.generics ty)
    }
    ensures { Leads scope.now (that_evidence relations.old.tables id) relations.new.tables result }
{
    keep(relations, scope, ty, start, id, subject);
    leave_witness(relations);
    Step::Done(Value::Evidence(id))
}

#[inline]
fn keep(
    relations: &mut Relations,
    scope: &Scope<'_>,
    ty: Ty,
    start: Start,
    id: EvidenceId,
    subject: Regions,
)
    requires subject { subject.end ≤ relations.old.tables.regions }
    requires ty { Has scope.now.table.now ty }
    requires id { HasEvidence relations.old.tables id }
    requires shows {
        let tables = relations.old.tables in
        Shows tables id (shows (world tables) tables.table tables.generics ty)
    }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let (first_origin, added) = (start.origin, start.origins_since(relations));
    let origins = relations.kept.with_saved(added);
    let is_shared = origins > MAX_UNSHARED_ORIGINS;
    let is_inside = relations.witness_depth > 1;
    if origins > 0
        && !relations.is_reading_promises
        && relations
            .kept
            .may_keep(first_origin, is_shared && is_inside)
    {
        relations.kept.types.push((ty, first_origin));
        relations.kept.set_origins(ty, origins);
        return relations.tables.set_entry(ty, Entry::Recent(id, subject));
    }
    if (origins > 0 && !is_inside) || scope.table.mentions_family_at(ty) {
        return;
    }
    let lasts = lasts(relations, origins, id);
    if !lasts && !is_inside {
        return;
    }
    note_shared(relations, ty, first_origin, lasts);
    if lasts || is_shared {
        relations.tables.set_entry(ty, Entry::Witness(id));
    } else {
        relations.tables.set_entry(ty, Entry::Recent(id, subject));
    }
}

#[inline]
fn lasts(relations: &mut Relations, origins: u32, id: EvidenceId) -> bool
    requires { HasEvidence relations.old.tables id }
    ensures { relations.new.tables ≡ relations.old.tables }
{
    origins == 0
        && !relations.lasting.has_openings
        && relations.lasting.includes(&relations.tables, id)
}

#[inline]
fn note_shared(relations: &mut Relations, ty: Ty, first_origin: OriginId, lasts: bool)
    ensures { relations.new.tables ≡ relations.old.tables }
{
    if !lasts {
        relations.shared_witnesses.push((ty, first_origin));
    }
    relations.kept.set_origins(ty, 0);
}

#[inline]
fn enter_witness(relations: &mut Relations)
    ensures { relations.new.tables ≡ relations.old.tables }
{
    if relations.witness_depth == 0 {
        let first = relations.tables.next_evidence();
        relations.kept.enter_outermost(first);
    }
    relations.witness_depth = relations.witness_depth.wrapping_add(1);
}

#[inline]
fn leave_witness(relations: &mut Relations)
    ensures { Grows relations.old.tables relations.new.tables }
{
    relations.witness_depth = relations.witness_depth.wrapping_sub(1);
    if relations.witness_depth == 0 {
        forget_shared(relations, 0);
    }
}

/// Those that were read since this origin was added.
#[inline]
pub fn forget_shared(relations: &mut Relations, since: u32)
    ensures { Grows relations.old.tables relations.new.tables }
{
    while let Some(&(ty, first)) = relations.shared_witnesses.last() {
        if first.index() < since {
            return;
        }
        relations.shared_witnesses.pop();
        relations.tables.set_entry(ty, Entry::Unknown);
    }
}

/// The same for those that were kept for later calls.
#[inline]
pub fn forget_kept(relations: &mut Relations, since: u32)
    ensures { Grows relations.old.tables relations.new.tables }
{
    while let Some(&(ty, first)) = relations.kept.types.last() {
        if first.index() < since {
            return;
        }
        relations.kept.types.pop();
        relations.tables.set_entry(ty, Entry::Unknown);
    }
}

pub fn read_written<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    term: Term<'a>,
    subject: Regions,
) -> Next<'a>
    requires reads { ReadsWitness scope.now relations.old.tables term }
    requires subject { subject.end ≤ relations.old.tables.regions }
    requires written { IsNoParameter term }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables
            (shown_in relations.old.tables term.home term.ty))
          relations.new.tables result
    }
{
    let written = written_in(scope, term.home, term.ty, term.instance);
    match scope.head(term.home, term.ty) {
        Head::Impl(id) => read_impl(relations, scope, id, written, subject),
        Head::BuiltIn(trait_id) => Rule { trait_id, written }.start(relations, scope),
        Head::Part(index) => {
            let ty = written.terms[0];
            Step::Call(
                Task::EvidenceAt(Term { ty, ..term }, written.lifetimes),
                Frame::Evidence(OnEvidence::Whole(index)),
            )
        }
        Head::Apply(index) => Naming { index, written }.start(relations, scope),
        _ => unreachable!(),
    }
}

fn read_parameter<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    argument: ArgumentId,
) -> Next<'a>
    requires serves { Serves scope.now relations.old.tables }
    requires ids { HasArgument relations.old.tables argument }
    requires witness {
        (trait : ℕ) × IsFor relations.old.tables.rows argument (witness (Some trait))
    }
    ensures {
        Leads scope.now (evidence_for relations.old.tables argument) relations.new.tables result
    }
{
    match relations.tables.argument(argument) {
        Argument::Witness(known) => Step::Done(Value::Evidence(reopen(relations, known))),
        Argument::Assumed(bound, origin) => {
            let assumed = Assumed {
                argument,
                bound,
                origin,
                was_reading_promises: replace(&mut relations.is_reading_promises, false),
            };
            assumed.start(relations, scope)
        }
        _ => unreachable!(),
    }
}

/// One of the function's own witnesses.
#[derive(Clone, Copy)]
pub struct Assumed {
    argument: ArgumentId,
    bound: Ty,
    origin: OriginId,
    /// Its evidence may be kept, so the parts in its bound count as named by the body.
    was_reading_promises: bool,
}

impl Assumed {
    ghost { from RattleLemmas.Options use IfSome };
    ghost { from Rattle.types.specs.Checks.Kinds use IsPlain };

    fn start<'a>(self, relations: &Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsAssumed scope.now relations.now.tables self }
        ensures {
            let tables = relations.now.tables in
            Leads scope.now (evidence_of tables (trait_in tables.table self.bound)) tables result
        }
    {
        let ((home, instance), ty) = (at_home(relations, scope), self.bound);
        let bound = Term { home, ty, instance };
        if binder_count(scope.table.head_at(ty)) == 0
            || scope.table.mentions_family_at(ty)
            || takes_lifetimes(scope.table, ty)
            || fixes_any_witness(scope, ty)
            || is_on_family(scope, ty)
        {
            return Step::Call(
                Task::Bound(bound, Holder::Statement),
                Frame::Bound(OnBound::Assumed(self)),
            );
        }
        Step::Call(
            Task::Regions(bound),
            Frame::Regions(OnRegions::Assumed(self)),
        )
    }

    pub fn after_regions<'a>(
        self,
        relations: &Relations,
        scope: &Scope<'a>,
        closed: Regions,
    ) -> Next<'a>
        requires state { IsAssumed scope.now relations.now.tables self }
        requires plain {
            IfSome (trait_in scope.now.table.now self.bound) (IsPlain (world relations.now.tables))
        }
        requires closed { closed.end ≤ relations.now.tables.regions }
        ensures {
            let tables = relations.now.tables in
            Leads scope.now (evidence_of tables (trait_in tables.table self.bound)) tables result
        }
    {
        let bound = OwnBound {
            bound: self.bound,
            closed,
            self_type: None,
            holder: Holder::Statement,
        };
        Step::Call(Task::OwnBound(bound), Frame::Bound(OnBound::Assumed(self)))
    }

    pub fn after_bound<'a>(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        bound: Evidence,
        binder: IdRange<key::Origin>,
    ) -> Next<'a>
        requires state { IsAssumed scope.now relations.old.tables self }
        requires bound {
            IsOn relations.old.tables bound (trait_in relations.old.tables.table self.bound)
        }
        requires binder { binder.end ≤ relations.old.tables.origins }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (trait_in relations.old.tables.table self.bound))
              relations.new.tables result
        }
    {
        relations.is_reading_promises = self.was_reading_promises;
        let id = relations.tables.push_evidence(Evidence {
            source: Source::Opaque(self.origin),
            ..bound
        });
        if binder.is_empty() {
            relations.tables.set_witness(self.argument, id);
            return Step::Done(Value::Evidence(id));
        }
        require_limits(relations, scope, self.bound, binder);
        Step::Done(Value::Evidence(apply_to_binder(relations, id)))
    }
}

fn read_impl<'a>(
    relations: &Relations,
    scope: &Scope<'a>,
    id: ItemId,
    written: Written<'a>,
    subject: Regions,
) -> Next<'a>
    requires subject { subject.end ≤ relations.now.tables.regions }
    requires serves { Serves scope.now relations.now.tables }
    requires ids { IsInstance relations.now.tables written.within }
    requires reads { IsWritten scope.now written }
    requires known { IsImpl (reach scope.now) id }
    requires supplies { SuppliesAll relations.now.tables written }
    requires suit { AreForImpl relations.now.tables written id }
    ensures {
        let tables = relations.now.tables in
        Leads scope.now (evidence_of tables (impl_shows (world tables) id)) tables result
    }
{
    let it = Use {
        item: scope.items.item(id),
        lifetimes: IdRange::empty(),
        arguments: IdRange::empty(),
        written,
        subject,
    };
    Step::Call(
        Task::FillIn(it),
        Frame::Instance(OnInstance::Impl(id, written.within.is_checked)),
    )
}

pub fn after_impl_arguments<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    id: ItemId,
    found: Instance,
    is_checked: bool,
) -> Next<'a>
    requires { IsImplAt scope.now relations.old.tables id found }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables (impl_shows (world relations.old.tables) id))
          relations.new.tables result
    }
{
    let instance = Instance {
        is_checked,
        ..found
    };
    let item = scope.items.item(id);
    let bounds = Requiring::new(relations, scope, item, instance);
    if bounds.is_empty() {
        return read_header(relations, scope, id, item, instance);
    }
    Step::Call(
        Task::RequireOutlives(bounds),
        Frame::Done(OnDone::ImplBounds(id, instance)),
    )
}

pub fn after_impl_bounds<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    id: ItemId,
    instance: Instance,
) -> Next<'a>
    requires { IsImplAt scope.now relations.old.tables id instance }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables (impl_shows (world relations.old.tables) id))
          relations.new.tables result
    }
{
    read_header(relations, scope, id, scope.items.item(id), instance)
}

fn read_header<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    id: ItemId,
    item: &'a Item,
    instance: Instance,
) -> Next<'a>
    requires state { IsImplAt scope.now relations.old.tables id instance }
    requires item { Describes (reach scope.now) id item.now }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables (impl_shows (world relations.old.tables) id))
          relations.new.tables result
    }
{
    let (home, ty) = header_in(scope, id, item);
    let term = Term {
        home,
        ty,
        instance: Instance {
            is_header: !is_self_contained(scope.items.items(), item),
            ..instance
        },
    };
    match start_bound(
        relations,
        scope,
        &term,
        Holder::Statement,
        instance.is_checked,
    ) {
        Started::Read(header, _) => after_header(relations, scope, id, instance, header),
        Started::Stopped(rest) => Step::Call(
            Task::RestOfBound(rest),
            Frame::Bound(OnBound::Header(id, instance)),
        ),
    }
}

/// An impl assumes that its header is well formed, with its associated types, so each use shows that.
/// A use in a checked impl has shown it already. Its values may lead back to that use, so they wait
/// until they are asked for.
#[inline(always)]
pub fn after_header<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    id: ItemId,
    instance: Instance,
    header: Evidence,
) -> Next<'a>
    requires state { IsImplAt scope.now relations.old.tables id instance }
    requires header {
        IsOn relations.old.tables header (impl_shows (world relations.old.tables) id)
    }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables (impl_shows (world relations.old.tables) id))
          relations.new.tables result
    }
{
    let shown = relations.tables.push_evidence(Evidence {
        source: Source::Impl(id, instance),
        fixed: if instance.is_checked {
            IdRange::empty()
        } else {
            header.fixed
        },
        opened: IdRange::empty(),
        ..header
    });
    require_opened_well_formed(relations, header.opened);
    relations.noted_references.clear();
    Step::Done(Value::Evidence(shown))
}

pub fn read_part<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    whole: EvidenceId,
    index: u32,
) -> Next<'a>
    requires { HasWitnessPart scope.now relations.old.tables whole index }
    ensures {
        Leads scope.now (evidence_in relations.old.tables whole index) relations.new.tables result
    }
{
    let Evidence {
        trait_id,
        fixed,
        ..
    } = relations.tables.evidence(whole);
    if let Some(shared) = find_fixed_witness(relations, fixed, index) {
        return Step::Done(Value::Evidence(shared));
    }
    let (home, ty) = bound_of_part(scope, trait_id, index);
    let instance = trait_instance(relations, scope, whole);
    Step::Call(
        Task::Bound(Term { home, ty, instance }, Holder::Statement),
        Frame::Bound(OnBound::OfPart(whole, index)),
    )
}

pub fn after_part_bound<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    whole: EvidenceId,
    index: u32,
    declared: Evidence,
) -> Next<'a>
    requires serves { Serves scope.now relations.old.tables }
    requires whole { HasEvidence relations.old.tables whole }
    requires part { HasPart relations.old.tables whole index (Some declared.trait_id) }
    requires declared { IsOn relations.old.tables declared (Some declared.trait_id) }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables (Some declared.trait_id))
          relations.new.tables result
    }
{
    let Evidence {
        fixed,
        source,
        opened,
        ..
    } = relations.tables.evidence(whole);
    if let Source::Impl(id, of_impl) = source {
        let (home, ty) = witness_of_impl(scope, id, index);
        let instance = Instance {
            is_checked: true,
            reading: relations.stored.new_reading(),
            ..of_impl
        };
        let wanted = Wanted::new(relations, &declared, None);
        return wanted.show(relations, scope, Term { home, ty, instance });
    }
    let source = source_of_part(relations, whole, source, index);
    let fixed = fixed_in(relations, fixed, index, declared.fixed);

    let first = relations.tables.next_opened();
    copy_opened(relations, opened);
    copy_opened(relations, declared.opened);
    let opened = relations.tables.opened_since(first);
    let part = Evidence {
        fixed,
        source,
        opened,
        ..declared
    };
    finish_part(relations, scope, whole, index, part)
}
