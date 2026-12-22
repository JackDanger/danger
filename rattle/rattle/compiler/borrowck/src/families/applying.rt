// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A family at its arguments.

ghost { from Rattle.borrowck.specs.Ids.Tables use Grows, IsInstance };
ghost { from Rattle.borrowck.specs.Internal.Known.Families use IsApplied };
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Fills, FitsBound, Suits, applied };
ghost {
  from Rattle.borrowck.specs.Internal.Terms.Families use
    AreWhereClauses, HasSource, IsApplication, IsNamed, IsNaming, ShowsOuter
};
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use evidence_of, only_growth };
ghost { from Rattle.known.specs.Families use IsFamilyOf };
ghost { from Rattle.known.specs.Scopes use reach };
ghost { from Rattle.known.specs.World use IsUsable };
ghost { from Rattle.types.specs.Checks.Kinds use parameter_count };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::{Home, Scope};
use crate::families::bindings::{binding_at, binding_value, refuse_bound};
use crate::families::{
    Binding, Clauses, Families, applied_family, family_source, fix_family,
    has_parameter_under_binder, limit, take_fuel, type_regions,
};
use crate::ids::{EvidenceId, key};
use crate::range::IdRange;
use crate::regions::terms::{
    Frame, Next, OnDone, OnEvidence, OnInstance, OnRegions, Task, Term, Value,
};
use crate::regions::{Instance, Regions, Relations};
use crate::signature::{Longer, assume};
use crate::witnesses::instances::{Use, trait_instance};
use crate::witnesses::{Evidence, Source, Written};
use stack::Step;
use types::{Family, Item, Outlives};

/// The index, lifetimes and children of an `Apply`.
#[derive(Clone, Copy)]
pub struct Naming<'a> {
    pub index: u32,
    pub written: Written<'a>,
}

impl<'a> Naming<'a> {
    pub fn start(self, relations: &Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsNaming scope.now relations.now.tables self }
        ensures {
            let tables = relations.now.tables in
            Leads scope.now
              (evidence_of tables (applied tables self.written self.index))
              tables result
        }
    {
        let outer = Term {
            home: self.written.home,
            ty: self.written.term(scope, 0),
            instance: self.written.within,
        };
        Step::Call(
            Task::Evidence(outer),
            Frame::Evidence(OnEvidence::Outer(self)),
        )
    }

    pub fn after_outer(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        whole: EvidenceId,
    ) -> Next<'a>
        requires state { IsNaming scope.now relations.old.tables self }
        requires whole { ShowsOuter relations.old.tables self whole }
        ensures {
            let old = relations.old.tables in
            Leads scope.now
              (evidence_of old (applied old self.written self.index))
              relations.new.tables result
        }
    {
        relations.kept.is_in_doubt = true;
        let written = self.written;
        let family = applied_family(relations, scope, whole, self.index, &written);

        // Another item's witnesses are checked where it is written.
        let within = Instance {
            is_checked: !written.within.is_own,
            ..written.within
        };
        let own = Written {
            terms: &written.terms[1..],
            within,
            ..written
        };
        let known = trait_instance(relations, scope, whole);
        let it = Use {
            item: family.item(),
            lifetimes: known.lifetimes,
            arguments: known.arguments,
            written: own,
            subject: IdRange::empty(),
        };
        let named = Named { whole, family, own };
        Step::Call(Task::FillIn(it), Frame::Instance(OnInstance::Family(named)))
    }
}

/// A family in what `whole` shows, and the arguments that are its own.
#[derive(Clone, Copy)]
pub struct Named<'a> {
    whole: EvidenceId,
    family: Family<'a>,
    own: Written<'a>,
}

impl<'a> Named<'a> {
    pub fn after_arguments(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        instance: Instance,
    ) -> Next<'a>
        requires state { IsNamed scope.now relations.old.tables self }
        requires ids { IsInstance relations.old.tables instance }
        requires room { IsApplied relations.old.tables instance self.family }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.family.item.now.path.id))
              relations.new.tables result
        }
    {
        // `binding_at` reads `families.clauses`, which changes below until the clauses are read.
        let Named { whole, family, own } = self;
        let application = Application {
            whole,
            family,
            instance,
            binding: binding_at(
                relations,
                scope,
                whole,
                family.index(),
                &own,
                instance.lifetimes,
            ),
            is_under_binder: own.within.depth > 0,
        };
        let clauses = WhereClauses {
            family,
            home: scope.home_of(family.item()),
            instance,
            binder: own.within.binder,
            bounds: scope.clauses(family),
            outer: relations.families.enter(Clauses::Ignored),
        };
        Step::Call(
            Task::WhereClauses(clauses),
            Frame::Done(OnDone::Clauses(application)),
        )
    }
}

/// The clauses of a family that are still to be read.
#[derive(Clone, Copy)]
pub struct WhereClauses<'a> {
    family: Family<'a>,
    home: Home<'a>,
    instance: Instance,
    binder: IdRange<key::Origin>,
    bounds: &'a [Outlives],
    /// What is done with them, which is also the mode to go back to.
    outer: Clauses,
}

impl<'a> WhereClauses<'a> {
    pub fn read_rest(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { AreWhereClauses scope.now relations.old.tables self }
        ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
    {
        for index in 0..self.bounds.len() {
            let bound = self.bounds[index];
            if self.outer == Clauses::Ignored || self.family.promises(bound) {
                continue;
            }
            match relations.longer_side(scope, self.home, bound, self.instance) {
                Longer::Regions(longer) => self.act_on(relations, bound, longer),
                Longer::Of(term) => {
                    let (bound, bounds) = (&self.bounds[index], &self.bounds[index + 1..]);
                    let frame = OnRegions::LongerInClause(WhereClauses { bounds, ..self }, bound);
                    return Step::Call(Task::Regions(term), Frame::Regions(frame));
                }
            }
        }
        relations.families.clauses = self.outer;
        Step::Done(Value::Nothing)
    }

    pub fn after_longer(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        bound: Outlives,
        longer: Regions,
    ) -> Next<'a>
        requires state { AreWhereClauses scope.now relations.old.tables self }
        requires bound { FitsBound self.instance self.home bound }
        requires longer { longer.end ≤ relations.old.tables.regions }
        ensures { Leads scope.now (only_growth relations.old.tables) relations.new.tables result }
    {
        self.act_on(relations, bound, longer);
        self.read_rest(relations, scope)
    }

    fn act_on(&self, relations: &mut Relations, bound: Outlives, longer: Regions)
        requires ids { IsInstance relations.old.tables self.now.instance }
        requires bound { FitsBound self.now.instance self.now.home bound }
        requires longer { longer.end ≤ relations.old.tables.regions }
        ensures { Grows relations.old.tables relations.new.tables }
    {
        let Some(shorter) = relations.shorter_side(self.home, bound, self.instance) else {
            return;
        };
        match self.outer {
            Clauses::Assumed => assume(relations, longer, shorter),
            Clauses::Limiting if self.binder.offset_of(shorter).is_some() => {
                limit(relations, longer, shorter)
            }
            Clauses::Required => relations.outlive(longer, shorter),
            _ => {}
        }
    }
}

#[derive(Clone, Copy)]
pub struct Application<'a> {
    pub whole: EvidenceId,
    pub family: Family<'a>,
    /// The family's.
    pub instance: Instance,
    pub binding: Option<Binding>,
    /// Whether it is named under a `for<..>` that hasn't been opened.
    pub is_under_binder: bool,
}

impl<'a> Application<'a> {
    pub fn start(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsApplication scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.family.item.now.path.id))
              relations.new.tables result
        }
    {
        let (family, instance) = (self.family, self.instance);
        let (outer, mut own) = (family.outer().generics(), instance);
        own.lifetimes.split_front(outer.lifetimes().len() as u32);
        own.arguments.split_front(outer.parameters().len() as u32);

        let source = family_source(relations, scope, self.whole, family, instance, own);
        if relations.is_reading_promises {
            relations
                .openings
                .note_family(&relations.tables, scope, family, source);
        }
        let applied = Applied {
            family,
            instance,
            source,
        };
        if let Source::Impl(id, hidden) = source {
            let item = scope.items.impl_item(id).0;
            return applied.read_value(relations, scope, item, hidden, self.is_under_binder);
        }
        let Some(binding) = self.binding else {
            return applied.finish(relations, scope, static_value(scope, family, source));
        };
        let value = binding_value(relations, binding, own);
        applied.finish(relations, scope, Some(value))
    }
}

/// An unknown type has no lifetimes if its family says that it is `'static`.
fn static_value(scope: &Scope<'_>, family: Family<'_>, source: Source) -> Option<Regions>
    requires { IsFamilyOf (reach scope.now) family }
    ensures { (count : _) → IfSome result λ it. it.end ≤ count }
{
    if matches!(source, Source::Other) && is_always_static(scope, family) {
        Some(IdRange::empty())
    } else {
        None
    }
}

fn is_always_static(scope: &Scope<'_>, family: Family<'_>) -> bool
    requires { IsFamilyOf (reach scope.now) family }
{
    for &bound in scope.clauses(family) {
        if family.promises(bound) && matches!(bound, Outlives::Type(_, types::Lifetime::Static)) {
            return true;
        }
    }
    false
}

/// All of a family's evidence but its value.
#[derive(Clone, Copy)]
pub struct Applied<'a> {
    family: Family<'a>,
    instance: Instance,
    source: Source,
}

impl<'a> Applied<'a> {
    fn read_value(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        hidden: &'a Item,
        instance: Instance,
        is_named_under_binder: bool,
    ) -> Next<'a>
        requires state { HasSource scope.now relations.old.tables self }
        requires ids { IsInstance relations.old.tables instance }
        requires hidden { IsUsable (reach scope.now) hidden.now }
        requires suits { Suits instance hidden.now.generics }
        requires fills {
            Fills relations.old.tables instance hidden.now (parameter_count hidden.now)
        }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.family.item.now.path.id))
              relations.new.tables result
        }
    {
        let is_under_binder = relations.families.is_under_binder | is_named_under_binder;
        if is_under_binder {
            refuse_moved_bound(relations, scope, hidden, instance);
        }
        let Some(ty) = scope.family_type(hidden) else {
            return self.finish(relations, scope, None);
        };
        let outer = relations.families;
        if !take_fuel(relations, scope.items.limits()) {
            return self.finish(relations, scope, Some(IdRange::empty()));
        }

        relations.families = Families {
            clauses: Clauses::Ignored,
            depth: outer.depth + 1,
            is_under_binder,
            ..relations.families
        };
        let home = scope.home_of(hidden);
        Step::Call(
            Task::Regions(Term { home, ty, instance }),
            Frame::Regions(OnRegions::FamilyValue(outer, self)),
        )
    }

    pub fn after_value(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        outer: Families,
        value: Regions,
    ) -> Next<'a>
        requires state { HasSource scope.now relations.old.tables self }
        requires value { value.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.family.item.now.path.id))
              relations.new.tables result
        }
    {
        let fuel = relations.families.fuel;
        relations.families = Families { fuel, ..outer };
        self.finish(relations, scope, Some(value))
    }

    fn finish(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        value: Option<Regions>,
    ) -> Next<'a>
        requires state { HasSource scope.now relations.old.tables self }
        requires value { IfSome value λ it. it.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (evidence_of relations.old.tables (Some self.family.item.now.path.id))
              relations.new.tables result
        }
    {
        let fixed = fix_family(relations, value);
        let shown = relations.tables.push_evidence(Evidence {
            trait_id: self.family.id(),
            of: self.instance,
            fixed,
            source: self.source,
            opened: IdRange::empty(),
        });
        Step::Done(Value::Evidence(shown))
    }
}

/// Refuses bound lifetimes in the arguments, unless the value keeps every parameter outside binders.
fn refuse_moved_bound(
    relations: &mut Relations,
    scope: &Scope<'_>,
    hidden: &Item,
    instance: Instance,
)
    requires ids { IsInstance relations.old.tables instance }
    requires hidden { IsUsable (reach scope.now) hidden.now }
    ensures { Grows relations.old.tables relations.new.tables }
{
    if let Some(ty) = scope.family_type(hidden)
        && !has_parameter_under_binder(hidden.table(), ty)
    {
        return;
    }
    let types = type_regions(relations, instance);
    refuse_bound(relations, types);
}
