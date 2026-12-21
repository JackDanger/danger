// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a witness meets a bound.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, HasArgument, HasEvidence, IsEvidence };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use IsComplete, Serves, Shows, shown_in };
ghost {
  from Rattle.borrowck.specs.Internal.Terms.Evidence use
    CanFix, IsMeeting, IsWanted, ReadsWitness, ShowAlike
};
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost {
  from Rattle.borrowck.specs.Internal.Terms.Outcomes use
    ShowsSame, evidence_like, evidence_of, only_growth
};
ghost { from RattleLemmas.Options use IfSome, OnNone };

use crate::context::Scope;
use crate::families::Clauses;
use crate::families::bindings::meet_binding;
use crate::ids::{ArgumentId, EvidenceId, key};
use crate::range::IdRange;
use crate::regions::terms::{Frame, Next, OnDone, OnEvidence, OnRegions, Task, Term, Value};
use crate::regions::{Argument, Instance, Regions, Relations};
use crate::witnesses::evidence::{forget_kept, forget_shared, known_evidence, recent_evidence};
use crate::witnesses::general::generalize;
use crate::witnesses::promises::start_reading;
use crate::witnesses::range::{close_within, require_opened_well_formed};
use crate::witnesses::stored::{Part, last_read, note_read, part_at};
use crate::witnesses::values::{is_unread, ready_value};
use crate::witnesses::{Evidence, Source};
use base::ItemId;
use stack::Step;

impl Relations {
    /// Requires a witness to show the bound that is wanted, at every value of its placeholders. It
    /// gives the evidence to keep as an argument.
    pub fn meet(
        &mut self,
        scope: &Scope<'_>,
        id: EvidenceId,
        wanted: Evidence,
        placeholders: IdRange<key::Origin>,
    ) -> EvidenceId
        requires serves { Serves scope.now self.old.tables }
        requires id { HasEvidence self.old.tables id }
        requires wanted { IsEvidence self.old.tables wanted }
        requires same {
            Shows self.old.tables id (Some wanted.trait_id) × IsComplete self.old.tables wanted
        }
        requires placeholders { placeholders.end ≤ self.old.tables.origins }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { HasEvidence self.new.tables result }
        ensures shows { Shows self.new.tables result (Some wanted.trait_id) }
    {
        let wanted = Wanted::new(self, &wanted, Some(placeholders));
        self.run(scope, Task::Meet(id, wanted)).evidence()
    }
}

/// The parts of a bound that a witness has to match.
#[derive(Clone, Copy)]
pub struct Wanted {
    trait_id: ItemId,
    lifetimes: Regions,
    arguments: IdRange<key::Argument>,
    binder: IdRange<key::Origin>,
    fixed: IdRange<key::Argument>,
    opened: IdRange<key::Opened>,
    /// The placeholders of the bound's `for<..>`, if they have to be checked.
    placeholders: Option<IdRange<key::Origin>>,
    /// The part of a stored witness that is being read for it.
    part: Option<Part>,
}

impl Wanted {
    #[inline]
    pub fn new(
        relations: &Relations,
        bound: &Evidence,
        placeholders: Option<IdRange<key::Origin>>,
    ) -> Self
        requires valid { IsEvidence relations.now.tables bound.now }
        requires complete { IsComplete relations.now.tables bound.now }
        requires placeholders {
            IfSome placeholders λ range. range.end ≤ relations.now.tables.origins
        }
        ensures wanted { IsWanted relations.now.tables result }
        ensures same { result.trait_id ≡ bound.now.trait_id }
    {
        Wanted {
            trait_id: bound.trait_id,
            lifetimes: bound.of.lifetimes,
            arguments: bound.of.arguments,
            binder: bound.of.binder,
            fixed: bound.fixed,
            opened: bound.opened,
            placeholders,
            part: None,
        }
    }

    pub fn show<'a>(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        witness: Term<'a>,
    ) -> Next<'a>
        requires wanted { IsWanted relations.old.tables self }
        requires reads { ReadsWitness scope.now relations.old.tables witness }
        requires same { shown_in relations.old.tables witness.home witness.ty ≡ Some self.trait_id }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        if let Some(shown) = known_evidence(relations, scope, &witness) {
            return self.meet(relations, scope, shown);
        }
        if !self.binder.is_empty() {
            return Step::Call(
                Task::Evidence(witness),
                Frame::Evidence(OnEvidence::Shown(self)),
            );
        }
        let subject = relations.argument_regions(self.arguments.at(0));
        if let Some(shown) = recent_evidence(relations, scope, &witness, subject)
            && has_other_arguments(relations, shown, &self)
        {
            relations.kept.note_recent(witness.ty);
            return self.meet(relations, scope, shown);
        }
        let part = part_at(relations, &witness);
        let asked = Wanted { part, ..self };
        if let Some((shown, origins)) = stored_evidence(relations, scope, &witness, &asked) {
            relations.stored.skip(origins);
            return self.meet(relations, scope, shown);
        }
        Step::Call(
            Task::EvidenceFor(witness, subject),
            Frame::Evidence(OnEvidence::Shown(asked)),
        )
    }

    pub fn after_shown<'a>(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        shown: EvidenceId,
    ) -> Next<'a>
        requires serves { Serves scope.now relations.old.tables }
        requires wanted { IsWanted relations.old.tables self }
        requires shown { HasEvidence relations.old.tables shown }
        requires same { Shows relations.old.tables shown (Some self.trait_id) }
        ensures {
            Leads scope.now (evidence_like relations.old.tables shown) relations.new.tables result
        }
    {
        note_stored(relations, &self, shown);
        self.meet(relations, scope, shown)
    }

    /// The same without the machine, if neither the witness nor a binding has to be read and the
    /// bound has no `for<..>`.
    #[inline]
    pub fn show_quickly(
        &self,
        relations: &mut Relations,
        scope: &Scope<'_>,
        witness: &Term<'_>,
    ) -> Option<EvidenceId>
        requires wanted { IsWanted relations.old.tables self.now }
        requires reads { ReadsWitness scope.now relations.old.tables witness.now }
        requires same {
            shown_in relations.old.tables witness.now.home witness.now.ty ≡ Some self.now.trait_id
        }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures kept { OnNone result (relations.new.tables ≡ relations.old.tables) }
        ensures valid { IfSome result (HasEvidence relations.new.tables) }
        ensures shows { IfSome result λ id. Shows relations.new.tables id (Some self.now.trait_id) }
    {
        if !self.fixed.is_empty() || matches!(self.placeholders, Some(it) if !it.is_empty()) {
            return None;
        }
        let shown = known_evidence(relations, scope, witness)?;
        equate_arguments(relations, shown, self);
        check_placeholders(relations, shown, self.opened, self.placeholders);
        Some(shown)
    }

    pub fn meet<'a>(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        shown: EvidenceId,
    ) -> Next<'a>
        requires serves { Serves scope.now relations.old.tables }
        requires wanted { IsWanted relations.old.tables self }
        requires shown { HasEvidence relations.old.tables shown }
        requires same { Shows relations.old.tables shown (Some self.trait_id) }
        ensures {
            Leads scope.now (evidence_like relations.old.tables shown) relations.new.tables result
        }
    {
        equate_arguments(relations, shown, &self);
        let meeting = Meeting {
            shown,
            fixed: self.fixed,
            wanted: self,
        };
        meeting.meet_rest(relations, scope)
    }

    /// What the witness shows once it has met the bound.
    #[inline]
    fn met_by(&self, relations: &mut Relations, shown: EvidenceId) -> EvidenceId
        requires wanted { IsWanted relations.old.tables self.now }
        requires shown { HasEvidence relations.old.tables shown }
        requires same { Shows relations.old.tables shown (Some self.now.trait_id) }
        ensures { ShowsSame relations.old.tables relations.new.tables shown result }
    {
        if self.binder.is_empty() {
            return shown;
        }
        let bound = Evidence {
            trait_id: self.trait_id,
            of: Instance {
                binder: self.binder,
                ..Instance::new(self.lifetimes, self.arguments)
            },
            fixed: self.fixed,
            source: Source::Other,
            opened: self.opened,
        };
        generalize(relations, bound, shown)
    }
}

/// What an equal part of the same stored witness showed of the same origins, and how many it added.
#[inline]
fn stored_evidence(
    relations: &Relations,
    scope: &Scope<'_>,
    witness: &Term<'_>,
    wanted: &Wanted,
) -> Option<(EvidenceId, u32)>
    requires reads { ReadsWitness scope.now relations.now.tables witness.now }
    requires wanted { IsWanted relations.now.tables wanted.now }
    ensures valid { IfSome result λ it. HasEvidence relations.now.tables it.0 }
    ensures shows { IfSome result λ it. Shows relations.now.tables it.0 (Some wanted.now.trait_id) }
{
    let part = wanted.part?;
    let subject = relations.argument_regions(wanted.arguments.at(0));
    let (shown, origins) = last_read(relations, part, wanted.trait_id, subject)?;
    if !has_other_arguments(relations, shown, wanted)
        || witness.home.table.mentions_family_at(witness.ty)
    {
        return None;
    }
    Some((shown, origins))
}

#[inline]
fn note_stored(relations: &mut Relations, wanted: &Wanted, shown: EvidenceId)
    requires wanted { IsWanted relations.old.tables wanted.now }
    requires shown { HasEvidence relations.old.tables shown }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if let Some(part) = wanted.part {
        let subject = relations.argument_regions(wanted.arguments.at(0));
        note_read(relations, part, shown, subject);
    }
}

/// Whether it has the same origins after `Self`, so that reading it again would relate nothing new.
fn has_other_arguments(relations: &Relations, id: EvidenceId, wanted: &Wanted) -> bool
    requires id { HasEvidence relations.now.tables id }
    requires wanted { IsWanted relations.now.tables wanted.now }
    requires shows { Shows relations.now.tables id (Some wanted.now.trait_id) }
{
    let given = relations.tables.evidence(id).of;
    if !relations.are_same(given.lifetimes, wanted.lifetimes) {
        return false;
    }
    for index in 1..wanted.arguments.len() {
        let left = relations.argument_regions(given.arguments.at(index));
        let right = relations.argument_regions(wanted.arguments.at(index));
        if !relations.are_same(left, right) {
            return false;
        }
    }
    true
}

fn equate_arguments(relations: &mut Relations, id: EvidenceId, wanted: &Wanted)
    requires id { HasEvidence relations.old.tables id }
    requires wanted { IsWanted relations.old.tables wanted.now }
    requires same { Shows relations.old.tables id (Some wanted.now.trait_id) }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let given = relations.tables.evidence(id).of;
    relations.equate(given.lifetimes, wanted.lifetimes);
    for index in 0..wanted.arguments.len() {
        let left = relations.argument_regions(given.arguments.at(index));
        let right = relations.argument_regions(wanted.arguments.at(index));
        relations.equate(left, right);
    }
}

/// What is left to check once a bound's arguments are equated.
#[derive(Clone, Copy)]
pub struct Meeting {
    shown: EvidenceId,
    fixed: IdRange<key::Argument>,
    wanted: Wanted,
}

impl Meeting {
    pub fn meet_rest<'a>(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsMeeting scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (evidence_like relations.old.tables self.shown)
              relations.new.tables result
        }
    {
        let mut fixed = self.fixed;
        while let Some(argument) = fixed.pop_front() {
            if !meet_at_once(relations, scope, self.shown, argument) {
                return Step::Call(
                    Task::MeetFixed(self.shown, argument),
                    Frame::Done(OnDone::Fixed(Meeting { fixed, ..self })),
                );
            }
        }
        // Ending a `for<..>` asks what is assumed.
        if let Some(outer) = start_reading_for(relations, self.wanted.placeholders) {
            let rest = Meeting { fixed, ..self };
            return Step::Call(Task::Promises(outer), Frame::Done(OnDone::Fixed(rest)));
        }
        self.end(relations, scope)
    }

    fn end<'a>(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsMeeting scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (evidence_like relations.old.tables self.shown)
              relations.new.tables result
        }
    {
        let Meeting { shown, wanted, .. } = self;
        check_placeholders(relations, shown, wanted.opened, wanted.placeholders);
        Step::Done(Value::Evidence(wanted.met_by(relations, shown)))
    }
}

/// Says whether it could, without the machine.
#[inline]
fn meet_at_once(
    relations: &mut Relations,
    scope: &Scope<'_>,
    shown: EvidenceId,
    wanted: ArgumentId,
) -> bool
    requires serves { Serves scope.now relations.old.tables }
    requires shown { HasEvidence relations.old.tables shown }
    requires wanted { HasArgument relations.old.tables wanted }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let Argument::Fixed(index, right) = relations.tables.argument(wanted) else {
        return false;
    };
    if is_unread(relations, scope, shown, index) {
        return false;
    }
    let left = ready_value(relations, scope, shown, index);
    relations.equate(left, right);
    true
}

fn start_reading_for(
    relations: &mut Relations,
    placeholders: Option<IdRange<key::Origin>>,
) -> Option<Clauses>
    ensures { relations.new.tables ≡ relations.old.tables }
{
    if placeholders?.is_empty() {
        return None;
    }
    start_reading(relations)
}

fn check_placeholders(
    relations: &mut Relations,
    shown: EvidenceId,
    wanted: IdRange<key::Opened>,
    placeholders: Option<IdRange<key::Origin>>,
)
    requires shown { HasEvidence relations.old.tables shown }
    requires wanted { wanted.end ≤ relations.old.tables.opened }
    requires placeholders { IfSome placeholders λ it. it.end ≤ relations.old.tables.origins }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if let Some(range) = placeholders {
        let opened = relations.tables.evidence(shown).opened;
        require_opened_well_formed(relations, opened);
        close_within(relations, wanted, range);
        // What was read under a `for<..>` is tied to its placeholders.
        if !range.is_empty() {
            forget_shared(relations, range.start().index());
            forget_kept(relations, range.start().index());
            relations.stored.forget(range.start().index());
        }
    }
}

pub fn meet_fixed<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    shown: EvidenceId,
    wanted: ArgumentId,
) -> Next<'a>
    requires { CanFix scope.now relations.old.tables shown wanted }
    ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
{
    match relations.tables.argument(wanted) {
        Argument::Fixed(index, right) => Step::Call(
            Task::Value(shown, index),
            Frame::Regions(OnRegions::Fixed(right)),
        ),
        Argument::FixedAt(index, position) => meet_binding(
            relations, scope, shown, index, position, None,
        ),
        Argument::FixedAtTypes(index, position, written) => meet_binding(
            relations,
            scope,
            shown,
            index,
            position,
            Some(written),
        ),
        Argument::FixedWitness(index, other) => Step::Call(
            Task::PartEvidence(shown, index),
            Frame::Evidence(OnEvidence::FixedWitness(other)),
        ),
        Argument::FixedIn(index, inner) => Step::Call(
            Task::PartEvidence(shown, index),
            Frame::Evidence(OnEvidence::Supertrait(inner)),
        ),
        _ => Step::Done(Value::Nothing),
    }
}

pub fn after_fixed_type<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    shown: Regions,
    wanted: Regions,
) -> Next<'a>
    requires shown { shown.end ≤ relations.old.tables.regions }
    requires wanted { wanted.end ≤ relations.old.tables.regions }
    ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
{
    relations.equate(shown, wanted);
    Step::Done(Value::Nothing)
}

pub fn after_fixed_witness<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    part: EvidenceId,
    other: EvidenceId,
) -> Next<'a>
    requires { ShowAlike relations.old.tables part other }
    ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
{
    let shown = relations.tables.evidence(other);
    let wanted = Wanted::new(relations, &shown, None);
    equate_arguments(relations, part, &wanted);
    Step::Done(Value::Nothing)
}
