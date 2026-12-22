// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The witness of a `for<..>` bound, at the lifetimes of each use.
//!
//! Under `for<'a> &'a T: IntoIterator`, `Item` is a different type at each lifetime. If the witness is
//! the function's own, that is like a generic associated type whose value isn't known. If it is an
//! argument, it is checked once, at placeholders. An associated type depends only on its trait's
//! arguments, so each use then renames the value that was found there.

ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasArgument, HasEvidence, HasOrigin, IsEvidence, IsRenaming
};
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    Covers, HasPart, IsComplete, Serves, Shows, shown_in
};
ghost { from Rattle.borrowck.specs.Internal.Terms.Evidence use IsGeneral, ReadsWitness };
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost {
  from Rattle.borrowck.specs.Internal.Terms.Outcomes use ShowsSame, evidence_like, evidence_of
};
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };

use crate::context::Scope;
use crate::ids::{ArgumentId, EvidenceId, OriginId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::renaming::Renaming;
use crate::regions::terms::{Frame, Next, OnEvidence, Task, Term, Value};
use crate::regions::{Argument, Instance, Region, Regions, Relations};
use crate::witnesses::evidence::read_witness;
use crate::witnesses::instances::extend_arguments;
use crate::witnesses::{Evidence, Source};
use stack::Step;
use types::{Head, Lifetime, Table, Ty};

// Opening a `for<..>`

/// The origins at which a bound was opened, unless its trait's arguments have none of them.
#[inline]
pub fn binder_of_arguments(
    table: &Table,
    bound: Ty,
    binder: IdRange<key::Origin>,
) -> IdRange<key::Origin>
    requires { Has table.now bound }
    ensures { result.end ≤ binder.end }
{
    if binder.is_empty() || table.taken_at(bound) == 0 {
        return IdRange::empty();
    }
    binder
}

/// Whether it names an associated type of a `for<..>` bound.
pub fn takes_lifetimes(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    table.any_part(ty, |part| is_taken(table, part))
}

#[inline]
fn is_taken(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    matches!(table.head_at(ty), Head::Part(_)) && !table.lifetimes_at(ty).is_empty()
}

/// Makes the associated types of one of the function's own witnesses depend on its binder.
#[inline]
pub fn apply_to_binder(relations: &mut Relations, id: EvidenceId) -> EvidenceId
    requires { HasEvidence relations.old.tables id }
    ensures { ShowsSame relations.old.tables relations.new.tables id result }
{
    let it = relations.tables.evidence(id);
    if it.of.binder.is_empty() {
        return id;
    }
    match it.source {
        Source::Opaque(origin) => apply(relations, id, origin, id, IdRange::empty()),
        Source::Applied {
            origin,
            root,
            arguments,
        } => apply(relations, id, origin, root, arguments),
        _ => id,
    }
}

fn apply(
    relations: &mut Relations,
    id: EvidenceId,
    origin: OriginId,
    root: EvidenceId,
    earlier: Regions,
) -> EvidenceId
    requires id { HasEvidence relations.old.tables id }
    requires origin { HasOrigin relations.old.tables origin }
    requires root { HasEvidence relations.old.tables root }
    requires earlier { earlier.end ≤ relations.old.tables.regions }
    ensures { ShowsSame relations.old.tables relations.new.tables id result }
{
    let binder = relations.tables.evidence(id).of.binder;
    let own = as_regions(relations, binder);
    let source = Source::Applied {
        origin,
        root,
        arguments: relations.concat(own, earlier),
    };
    let it = relations.tables.evidence(id);
    relations.tables.push_evidence(Evidence { source, ..it })
}

fn as_regions(relations: &mut Relations, origins: IdRange<key::Origin>) -> Regions
    requires { origins.end ≤ relations.old.tables.origins }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.regions }
{
    let start = relations.tables.next_region();
    for offset in 0..origins.len() {
        relations
            .tables
            .push_region(Region::Origin(origins.at(offset)));
    }
    relations.tables.regions_since(start)
}

// Keeping a witness that has met such a bound

/// A bound under a `for<..>`, and the first origin that was made under that.
#[derive(Clone, Copy)]
pub struct General {
    bound: Evidence,
    first: OriginId,
}

impl General {
    /// The bound, with the associated types that this witness gives it.
    fn shown_by(self, relations: &mut Relations, witness: EvidenceId) -> EvidenceId
        requires { IsGeneral relations.old.tables self witness }
        ensures { ShowsSame relations.old.tables relations.new.tables witness result }
    {
        let Source::General { shown, first } = relations.tables.evidence(witness).source else {
            return self.push(relations, witness);
        };
        let first = earlier(first, self.first);
        General { first, ..self }.push(relations, shown)
    }

    fn push(self, relations: &mut Relations, shown: EvidenceId) -> EvidenceId
        requires { IsGeneral relations.old.tables self shown }
        ensures { ShowsSame relations.old.tables relations.new.tables shown result }
    {
        let General { bound, first } = self;
        let source = Source::General { shown, first };
        relations.tables.push_evidence(Evidence { source, ..bound })
    }

    pub fn after_witness<'a>(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        witness: EvidenceId,
    ) -> Next<'a>
        requires { IsGeneral relations.old.tables self witness }
        ensures {
            Leads scope.now (evidence_like relations.old.tables witness) relations.new.tables result
        }
    {
        Step::Done(Value::Evidence(self.shown_by(relations, witness)))
    }
}

fn earlier(origin: OriginId, other: OriginId) -> OriginId {
    if origin.index() < other.index() {
        origin
    } else {
        other
    }
}

/// What a witness shows once it has met a bound that has a binder.
pub fn generalize(relations: &mut Relations, bound: Evidence, witness: EvidenceId) -> EvidenceId
    requires bound { IsEvidence relations.old.tables bound × IsComplete relations.old.tables bound }
    requires witness { HasEvidence relations.old.tables witness }
    requires same { Shows relations.old.tables witness (Some bound.trait_id) }
    ensures { ShowsSame relations.old.tables relations.new.tables witness result }
{
    let first = bound.of.binder.start();
    General { bound, first }.shown_by(relations, witness)
}

/// Ends the reading of a part of `whole`, which is no impl. `part` is what its trait declares.
pub fn finish_part<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    whole: EvidenceId,
    index: u32,
    part: Evidence,
) -> Next<'a>
    requires serves { Serves scope.now relations.old.tables }
    requires whole { HasEvidence relations.old.tables whole }
    requires index { HasPart relations.old.tables whole index (Some part.trait_id) }
    requires valid { IsEvidence relations.old.tables part }
    requires complete { IsComplete relations.old.tables part }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables (Some part.trait_id))
          relations.new.tables result
    }
{
    if let Source::General { shown, first } = relations.tables.evidence(whole).source {
        let frame = OnEvidence::General(General { bound: part, first });
        return Step::Call(Task::PartEvidence(shown, index), Frame::Evidence(frame));
    }
    let id = relations.tables.push_evidence(part);
    Step::Done(Value::Evidence(apply_to_binder(relations, id)))
}

// Using it

/// Whether it is at the placeholders where it was checked.
#[inline]
pub fn is_closed(relations: &Relations, id: EvidenceId) -> bool
    requires { HasEvidence relations.now.tables id }
{
    let binder = relations.tables.evidence(id).of.binder;
    !binder.is_empty() && matches!(relations.tables.holder(binder.start()), Holder::Placeholder)
}

/// An argument's evidence, with new origins in place of any placeholders.
pub fn reopen(relations: &mut Relations, id: EvidenceId) -> EvidenceId
    requires { HasEvidence relations.old.tables id }
    ensures { ShowsSame relations.old.tables relations.new.tables id result }
{
    if !is_closed(relations, id) {
        return id;
    }
    let Evidence { of, opened, .. } = relations.tables.evidence(id);
    let (closed, first) = (of.binder, of.binder.start());
    let binder = relations
        .tables
        .add_origins(closed.len(), Holder::Statement);
    let (old, new) = (as_regions(relations, closed), as_regions(relations, binder));
    let renaming = Renaming { old, new, first };
    let implied = rename_opened(relations, renaming, closed, opened);
    renamed(relations, id, renaming, binder, implied)
}

/// Reads a witness from which a part is taken at these lifetimes.
#[inline]
pub fn read_witness_at<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    term: Term<'a>,
    lifetimes: &[Lifetime],
) -> Next<'a>
    requires reads { ReadsWitness scope.now relations.old.tables term }
    requires covers { All (Covers term.instance) lifetimes.now }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables
            (shown_in relations.old.tables term.home term.ty))
          relations.new.tables result
    }
{
    if lifetimes.is_empty() {
        return read_witness(relations, scope, term, IdRange::empty());
    }
    let taken = relations.lifetimes(lifetimes, &term.instance);
    Step::Call(
        Task::Evidence(term),
        Frame::Evidence(OnEvidence::Taken(taken)),
    )
}

pub fn after_taken<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    id: EvidenceId,
    taken: Regions,
) -> Next<'a>
    requires id { HasEvidence relations.old.tables id }
    requires taken { taken.end ≤ relations.old.tables.regions }
    ensures { Leads scope.now (evidence_like relations.old.tables id) relations.new.tables result }
{
    Step::Done(Value::Evidence(take_at(relations, id, taken)))
}

/// The flows hold only at this step, and a type may be kept. So the result has `taken` itself.
fn take_at(relations: &mut Relations, id: EvidenceId, taken: Regions) -> EvidenceId
    requires id { HasEvidence relations.old.tables id }
    requires taken { taken.end ≤ relations.old.tables.regions }
    ensures { ShowsSame relations.old.tables relations.new.tables id result }
{
    let Evidence { of, opened, .. } = relations.tables.evidence(id);
    if of.binder.is_empty() {
        return id;
    }
    let renaming = Renaming {
        old: as_regions(relations, of.binder),
        new: taken,
        first: of.binder.start(),
    };
    relations.equate(renaming.old, taken);
    rename_opened(relations, renaming, of.binder, opened);
    renamed(relations, id, renaming, IdRange::empty(), opened)
}

/// The same witness at other lifetimes, with the binder and the implied bounds that it has there.
fn renamed(
    relations: &mut Relations,
    id: EvidenceId,
    renaming: Renaming,
    binder: IdRange<key::Origin>,
    opened: IdRange<key::Opened>,
) -> EvidenceId
    requires id { HasEvidence relations.old.tables id }
    requires renaming { IsRenaming relations.old.tables renaming }
    requires binder { binder.end ≤ relations.old.tables.origins }
    requires opened { opened.end ≤ relations.old.tables.opened }
    ensures { ShowsSame relations.old.tables relations.new.tables id result }
{
    let Evidence { trait_id, of, .. } = relations.tables.evidence(id);
    let arguments = extend_arguments(relations, of.arguments, 0);
    rename_types(relations, renaming, arguments);
    let lifetimes = renaming.regions(relations, of.lifetimes);
    let bound = Evidence {
        trait_id,
        of: Instance {
            lifetimes,
            arguments,
            binder,
            ..of
        },
        fixed: IdRange::empty(),
        source: Source::Other,
        opened,
    };
    let first = renaming.first;
    General { bound, first }.shown_by(relations, id)
}

fn rename_types(relations: &mut Relations, renaming: Renaming, arguments: IdRange<key::Argument>)
    requires renaming { IsRenaming relations.old.tables renaming }
    requires arguments { arguments.end ≤ relations.old.tables.arguments }
    ensures { Grows relations.old.tables relations.new.tables }
{
    for offset in 0..arguments.len() {
        rename_type(relations, renaming, arguments.at(offset));
    }
}

fn rename_type(relations: &mut Relations, renaming: Renaming, argument: ArgumentId)
    requires renaming { IsRenaming relations.old.tables renaming }
    requires argument { HasArgument relations.old.tables argument }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let Argument::Type(old) = relations.tables.argument(argument) else {
        return;
    };
    let new = renaming.regions(relations, old);
    relations.tables.set_type(argument, new);
}

/// The implied bounds on the binder's lifetimes. A bound that is being read takes these on too, so
/// `for<'b> <&'b T as IntoIterator>::Item: Drop` ranges only over the lifetimes that `T` outlives.
fn rename_opened(
    relations: &mut Relations,
    renaming: Renaming,
    binder: IdRange<key::Origin>,
    opened: IdRange<key::Opened>,
) -> IdRange<key::Opened>
    requires renaming { IsRenaming relations.old.tables renaming }
    requires opened { opened.end ≤ relations.old.tables.opened }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.opened }
{
    let start = relations.tables.next_opened();
    for offset in 0..opened.len() {
        let (longer, shorter) = relations.tables.opened(opened.at(offset));
        if binder.offset_of(shorter).is_some() || binder.offset_of(longer).is_some() {
            rename_pair(relations, renaming, longer, shorter);
        }
    }
    relations.tables.opened_since(start)
}

fn rename_pair(relations: &mut Relations, renaming: Renaming, longer: OriginId, shorter: OriginId)
    requires renaming { IsRenaming relations.old.tables renaming }
    requires longer { HasOrigin relations.old.tables longer }
    requires shorter { HasOrigin relations.old.tables shorter }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let from = renaming.origin(relations, longer);
    let to = renaming.origin(relations, shorter);
    relations.tables.push_opened((from, to));
}
