// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the witnesses that come from rules of the language show.

ghost { from Rattle.borrowck.specs.Ids.Tables use HasEvidence, Sizes };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    AreBelow, AreOnArguments, Fits, IsPointerRule, IsWritten, Supplies, SuppliesAll
};
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use evidence_of };
ghost {
  from Rattle.borrowck.specs.Internal.Terms.Rules use
    AreConditions, IsLooking, IsMarker, IsOnParts, IsPartsRule, IsPointer, IsRuleUse
};
ghost { from Rattle.borrowck.specs.Internal.Terms.Types use Reads };
ghost { from Rattle.known.specs.Scopes use CanRead, reach, seen };
ghost { from Rattle.known.specs.World use IsData, parameters_of };
ghost { from Rattle.types.specs.Checks.Kinds use is_argument_list };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as slice_get };

use crate::context::{Home, Scope, homes};
use crate::families::Clauses;
use crate::ids::{EvidenceId, OpenedId};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::shapes::binder_count;
use crate::regions::terms::{Frame, Next, OnEvidence, OnRegions, Task, Term, Value};
use crate::regions::{Argument, Instance, Regions, Relations};
use crate::witnesses::{Evidence, Source, Written};
use base::ItemId;
use base::checked::to_u32;
use stack::Step;
use types::{Head, Table, Ty};

impl<'a> Written<'a> {
    #[inline]
    pub fn term(&self, scope: &Scope<'_>, index: usize) -> Ty
        requires reads { IsWritten scope.now self.now }
        requires index { index < length self.now.terms.now }
        ensures value { slice_get self.now.terms.now index ≡ Some result }
        ensures reads { CanRead scope.now self.now.home result }
        ensures fits { Fits self.now.within self.now.home result }
        ensures supplies {
            (tables : Sizes)
            → SuppliesAll tables self.now
            → Supplies tables self.now.within self.now.home result
        }
    {
        self.terms[index]
    }
}

/// A function pointer's `Fn` traits, or a trait that follows from a bound on each of a type's parts
/// or on the whole.
#[derive(Clone, Copy)]
pub struct Rule<'a> {
    pub trait_id: ItemId,
    pub written: Written<'a>,
}

impl<'a> Rule<'a> {
    pub fn start(self, relations: &Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsRuleUse scope.now relations.now.tables self }
        ensures {
            Leads scope.now
              (evidence_of relations.now.tables (Some self.trait_id))
              relations.now.tables result
        }
    {
        let (written, subject) = (self.written, self.term(relations, scope, 0));
        if written.terms.len() == 2
            && is_argument_list(written.home.table, written.term(scope, 1))
        {
            return Step::Call(
                Task::Regions(subject),
                Frame::Regions(OnRegions::Pointer(self)),
            );
        }
        Step::Call(
            Task::Regions(subject),
            Frame::Regions(OnRegions::Subject(self)),
        )
    }

    fn trait_id(&self) -> ItemId
        ensures { result ≡ self.now.trait_id }
    {
        self.trait_id
    }

    fn term(&self, relations: &Relations, scope: &Scope<'a>, index: usize) -> Term<'a>
        requires rule { IsRuleUse scope.now relations.now.tables self.now }
        requires index { index < length self.now.written.terms.now }
        ensures reads { Reads scope.now relations.now.tables result }
        ensures value { slice_get self.now.written.terms.now index ≡ Some result.ty }
        ensures home { result.home ≡ self.now.written.home }
    {
        Term {
            home: self.written.home,
            ty: self.written.term(scope, index),
            instance: self.written.within,
        }
    }

    /// What a named subject asks of its arguments to have the marker.
    fn conditions(&self, relations: &Relations, scope: &Scope<'a>) -> Option<&'a [(u32, ItemId)]>
        requires { IsRuleUse scope.now relations.now.tables self.now }
        ensures { IfSome result λ it. AreOnArguments self.now.written it.now }
    {
        // A future's witness has no parts in its own crate, whatever its conditions.
        if self.written.terms.len() == 1 {
            return None;
        }
        let subject = self.term(relations, scope, 0);
        let Head::Named(id) = scope.head(subject.home, subject.ty) else {
            return None;
        };
        self.conditions_on(scope, id)
    }

    fn conditions_on(&self, scope: &Scope<'a>, id: ItemId) -> Option<&'a [(u32, ItemId)]>
        requires { IsData (reach scope.now) id }
        ensures { IfSome result λ it. AreBelow (parameters_of (seen scope.now) id) it.now }
    {
        for (marker, conditions) in scope.items.data(id).1.markers() {
            if *marker == self.trait_id {
                return Some(conditions.as_slice());
            }
        }
        None
    }

    pub fn after_subject(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        subject: Regions,
    ) -> Next<'a>
        requires rule { IsPartsRule scope.now relations.old.tables self }
        requires subject { subject.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        let on_parts = OnParts {
            rule: self,
            subject,
            parts: IdRange::empty(),
            next: 1,
        };
        on_parts.read_rest(relations, scope)
    }

    pub fn after_pointer(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        closed: Regions,
    ) -> Next<'a>
        requires rule { IsRuleUse scope.now relations.old.tables self }
        requires pointer { IsPointerRule relations.old.tables self.written self.trait_id }
        requires closed { closed.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        let Term { home, ty, instance } = self.term(relations, scope, 0);
        let count = binder_count(home.table.head_at(ty));
        let inside = Instance {
            binder: relations.tables.add_origins(count, Holder::Statement),
            depth: 0,
            ..instance
        };
        let pointer = Pointer {
            trait_id: self.trait_id,
            opened: Term {
                home,
                ty,
                instance: inside,
            },
            closed,
            output: IdRange::empty(),
            inputs: IdRange::empty(),
            next: 1,
            first_opened: relations.tables.next_opened(),
            outer: relations.families.enter(Clauses::Ignored),
        };
        let output = Term {
            ty: homes::parts(home, ty, &inside)[0],
            ..pointer.opened
        };
        Step::Call(
            Task::Regions(output),
            Frame::Regions(OnRegions::Output(pointer)),
        )
    }
}

/// A rule that has a witness for each part of its subject.
#[derive(Clone, Copy)]
pub struct OnParts<'a> {
    rule: Rule<'a>,
    subject: Regions,
    /// The regions of what the terms before the next are about.
    parts: Regions,
    next: usize,
}

impl<'a> OnParts<'a> {
    fn read_rest(mut self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsOnParts scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.rule.trait_id))
              relations.new.tables result
        }
    {
        if self.next >= self.rule.written.terms.len() {
            return self.match_parts(relations, scope);
        }
        let part = self.rule.term(relations, scope, self.next);
        self.next += 1;
        Step::Call(
            Task::Evidence(part),
            Frame::Evidence(OnEvidence::OfPart(self)),
        )
    }

    /// The parts come last in a type's regions, unless conditions choose them.
    fn match_parts(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsOnParts scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.rule.trait_id))
              relations.new.tables result
        }
    {
        let (trait_id, subject, parts) = (self.rule.trait_id(), self.subject, self.parts);
        let Some(left) = self.rule.conditions(relations, scope) else {
            relations.equate(last(subject, parts.len()), parts);
            return show_marker(relations, scope, trait_id, subject);
        };
        let Term { home, ty, instance } = self.rule.term(relations, scope, 0);
        let conditions = Conditions {
            trait_id,
            left,
            home,
            instance,
            ty,
            next: 0,
            subject,
            rest: IdRange::empty(),
            chosen: IdRange::empty(),
            parts,
        };
        conditions.choose(relations, scope)
    }

    pub fn after_part(
        mut self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        shown: EvidenceId,
    ) -> Next<'a>
        requires state { IsOnParts scope.now relations.old.tables self }
        requires shown { HasEvidence relations.old.tables shown }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.rule.trait_id))
              relations.new.tables result
        }
    {
        let more = relations.self_type(shown);
        self.parts = relations.concat(self.parts, more);
        self.read_rest(relations, scope)
    }
}

fn show_marker<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    trait_id: ItemId,
    subject: Regions,
) -> Next<'a>
    requires marker { IsMarker scope.now relations.old.tables trait_id }
    requires subject { subject.end ≤ relations.old.tables.regions }
    ensures {
        Leads scope.now
          (evidence_of relations.old.tables (Some trait_id))
          relations.new.tables result
    }
{
    let first = relations.tables.push_argument(Argument::Type(subject));
    let of = Instance::new(IdRange::empty(), relations.tables.arguments_since(first));
    let shown = relations.tables.push_evidence(Evidence {
        trait_id,
        of,
        fixed: IdRange::empty(),
        source: Source::Other,
        opened: IdRange::empty(),
    });
    Step::Done(Value::Evidence(shown))
}

/// Out of a named type's regions, collects those of the argument that each condition is on.
#[derive(Clone, Copy)]
pub struct Conditions<'a> {
    trait_id: ItemId,
    /// The conditions still to check. The first one's argument is being looked for.
    left: &'a [(u32, ItemId)],
    home: Home<'a>,
    instance: Instance,
    ty: Ty,
    next: u32,
    subject: Regions,
    /// The regions of the arguments from the next on.
    rest: Regions,
    chosen: Regions,
    /// What the chosen regions have to be.
    parts: Regions,
}

impl<'a> Conditions<'a> {
    fn choose(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { AreConditions scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        if self.left.is_empty() {
            relations.equate(self.chosen, self.parts);
            return show_marker(relations, scope, self.trait_id, self.subject);
        }
        let lifetimes = homes::lifetimes(self.home, self.ty, &self.instance);
        let (next, mut rest) = (0, self.subject);
        relations.cut(&mut rest, to_u32(lifetimes.len()));
        Conditions { next, rest, ..self }.read_argument(relations, scope)
    }

    fn read_argument(self, relations: &Relations, scope: &Scope<'a>) -> Next<'a>
        requires state { AreConditions scope.now relations.now.tables self }
        requires next { IsLooking self }
        ensures {
            Leads scope.now
              (evidence_of relations.now.tables (Some self.trait_id))
              relations.now.tables result
        }
    {
        let argument = Term {
            home: self.home,
            ty: homes::parts(self.home, self.ty, &self.instance)[self.next as usize],
            instance: self.instance,
        };
        Step::Call(
            Task::Regions(argument),
            Frame::Regions(OnRegions::Conditioned(self)),
        )
    }

    pub fn after_argument(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        read: Regions,
    ) -> Next<'a>
        requires state { AreConditions scope.now relations.old.tables self }
        requires next { IsLooking self }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        let mut rest = self.rest;
        let argument = relations.cut(&mut rest, read.len());
        if self.next < self.left[0].0 {
            let next = self.next + 1;
            return Conditions { next, rest, ..self }.read_argument(relations, scope);
        }
        let (chosen, left) = (relations.concat(self.chosen, argument), &self.left[1..]);
        Conditions {
            chosen,
            left,
            ..self
        }
        .choose(relations, scope)
    }
}

#[derive(Clone, Copy)]
pub struct Pointer<'a> {
    trait_id: ItemId,
    /// Its type, at the instance that has its `for<..>` open.
    opened: Term<'a>,
    closed: Regions,
    output: Regions,
    /// The regions of the parts after the output and before the next.
    inputs: Regions,
    next: usize,
    first_opened: OpenedId,
    outer: Clauses,
}

impl<'a> Pointer<'a> {
    pub fn after_output(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        output: Regions,
    ) -> Next<'a>
        requires state { IsPointer scope.now relations.old.tables self }
        requires output { output.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        Pointer { output, ..self }.read_rest(relations, scope)
    }

    pub fn after_input(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        input: Regions,
    ) -> Next<'a>
        requires state { IsPointer scope.now relations.old.tables self }
        requires input { input.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        let inputs = relations.concat(self.inputs, input);
        Pointer { inputs, ..self }.read_rest(relations, scope)
    }

    fn read_rest(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsPointer scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.trait_id))
              relations.new.tables result
        }
    {
        let parts = homes::parts(self.opened.home, self.opened.ty, &self.opened.instance);
        if self.next < parts.len() {
            let (ty, next) = (parts[self.next], self.next + 1);
            return Step::Call(
                Task::Regions(Term { ty, ..self.opened }),
                Frame::Regions(OnRegions::Input(Pointer { next, ..self })),
            );
        }
        relations.families.clauses = self.outer;
        let all = relations.concat(self.output, self.inputs);
        relations.equate_free(self.closed, all);

        let first = relations.tables.push_argument(Argument::Type(self.closed));
        relations.tables.push_argument(Argument::Type(self.inputs));
        let of = Instance::new(IdRange::empty(), relations.tables.arguments_since(first));
        let opened = relations.tables.opened_since(self.first_opened);
        let shown = relations.tables.push_evidence(Evidence {
            trait_id: self.trait_id,
            of,
            fixed: IdRange::empty(),
            source: Source::Pointer {
                output: self.output,
            },
            opened,
        });
        Step::Done(Value::Evidence(shown))
    }
}

fn is_argument_list(table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
    ensures { result ≡ is_argument_list (node_at table.now ty).head }
{
    matches!(table.head_at(ty), Head::Tuple | Head::Scalar(_))
}

/// All of them, if there are fewer.
fn last(regions: Regions, count: u32) -> Regions
    ensures { result.end ≡ regions.end }
{
    let mut rest = regions;
    if count <= regions.len() {
        rest.split_front(regions.len() - count);
    }
    rest
}
