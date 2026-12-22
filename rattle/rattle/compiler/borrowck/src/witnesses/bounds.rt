// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a bound asks for.

ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasEvidence, HasRoom, IsEvidence, IsHolder, IsInstance, IsShape, world
};
ghost { from Rattle.borrowck.specs.Internal.Known.Reading use AreOfBound };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    Fits, IsBoundIn, IsComplete, IsOwnWitness, Serves, Supplies
};
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use IsOwn };
ghost { from Rattle.borrowck.specs.Internal.Terms.Bounds use ReadsBound, Starts };
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use IsOn, bound_on };
ghost { from Rattle.borrowck.types use witnesses-Source as Source };
ghost { from Rattle.known.specs.Scopes use CanRead };
ghost { from Rattle.known.specs.Witnesses use IsBound };
ghost { from Rattle.types.specs.Checks.Kinds use IsPlain, World, shows, trait_in };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Options use IfSome, OnNone };
ghost { from RattleLemmas.Tests use IsFalse };

use crate::context::{Home, Scope, homes};
use crate::families::nested::{bind_witness, bound_witness};
use crate::families::{Clauses, fixes_witness};
use crate::ids::{EvidenceId, OpenedId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::shapes::{Shape, binder_count, implied_origins};
use crate::regions::terms::{
    Frame, Next, OnEvidence, OnInstance, OnRegions, OnShape, Task, Term, Value,
};
use crate::regions::{Argument, Instance, Regions, Relations};
use crate::witnesses::general::binder_of_arguments;
use crate::witnesses::instances::{Split, argument_for};
use crate::witnesses::reading::{asked_bound, trait_of};
use crate::witnesses::{Evidence, Source};
use stack::Step;
use types::{Head, Item, Parameter, Ty};

impl Relations {
    /// A bound in an item's table, with a new origin for each lifetime that it binds.
    pub fn bound_in(
        &mut self,
        scope: &Scope<'_>,
        home: Home<'_>,
        bound: Ty,
        instance: Instance,
        holder: Holder,
    ) -> (Evidence, IdRange<key::Origin>)
        requires serves { Serves scope.now self.old.tables }
        requires instance { IsInstance self.old.tables instance }
        requires holder { IsHolder self.old.tables holder }
        requires reads { CanRead scope.now home bound }
        requires bound { IsBoundIn self.old.tables home 0 bound }
        requires fits { Fits instance home bound }
        requires supplies { Supplies self.old.tables instance home bound }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid {
            IsEvidence self.new.tables result.0 × (result.1.end ≤ self.new.tables.origins)
        }
        ensures complete { IsComplete self.new.tables result.0 }
        ensures describes {
            (Some result.0.trait_id ≡ trait_in home.table.now bound)
            × (result.0.source ≡ Source.Other)
        }
    {
        let term = Term {
            home,
            ty: bound,
            instance,
        };
        self.run(scope, Task::Bound(term, holder)).bound()
    }

    /// A bound in the body's table, on a trait that is no family. A `dyn`'s bounds leave out
    /// `self_type`.
    pub fn own_bound(
        &mut self,
        scope: &Scope<'_>,
        bound: Ty,
        closed: Regions,
        self_type: Option<Regions>,
        holder: Holder,
    ) -> (Evidence, IdRange<key::Origin>)
        requires serves { Serves scope.now self.old.tables }
        requires closed { closed.end ≤ self.old.tables.regions }
        requires self_type { IfSome self_type (λ it. (it.end ≤ self.old.tables.regions)) }
        requires holder { IsHolder self.old.tables holder }
        requires has { Has scope.now.table.now bound }
        requires bound {
            IsBound
              (world self.old.tables)
              scope.now.table.now scope.now.generics.now
              (cond (is_some self_type) 1 0)
              bound
        }
        requires plain {
            IfSome (trait_in scope.now.table.now bound) (IsPlain (world self.old.tables))
        }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid {
            IsEvidence self.new.tables result.0 × (result.1.end ≤ self.new.tables.origins)
        }
        ensures complete { IsComplete self.new.tables result.0 }
        ensures describes {
            (Some result.0.trait_id ≡ trait_in scope.now.table.now bound)
            × (result.0.source ≡ Source.Other)
        }
    {
        let it = OwnBound {
            bound,
            closed,
            self_type,
            holder,
        };
        self.run(scope, Task::OwnBound(it)).bound()
    }

    #[inline]
    pub fn open_binder(&mut self, count: u32, holder: Holder) -> IdRange<key::Origin>
        requires { IsHolder self.old.tables holder }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { result.end ≤ self.new.tables.origins }
    {
        self.kept.note_binder(count, holder);
        self.tables.add_origins(count, holder)
    }

    /// Requires a witness to be of the type with these regions.
    pub fn meet_for(&mut self, id: EvidenceId, self_type: Regions)
        requires id { HasEvidence self.old.tables id }
        requires self_type { self_type.end ≤ self.old.tables.regions }
        ensures { Grows self.old.tables self.new.tables }
    {
        let shown = self.self_type(id);
        self.equate(shown, self_type);
    }

    pub fn self_type(&self, id: EvidenceId) -> Regions
        requires { HasEvidence self.now.tables id }
        ensures { result.end ≤ self.now.tables.regions }
    {
        self.argument_regions(self.tables.evidence(id).of.arguments.at(0))
    }
}

pub fn read_bound<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    bound: Term<'a>,
    holder: Holder,
) -> Next<'a>
    requires bound { ReadsBound scope.now relations.old.tables bound }
    requires holder { IsHolder relations.old.tables holder }
    ensures {
        Leads scope.now
          (bound_on relations.old.tables (trait_in bound.home.table.now bound.ty))
          relations.new.tables result
    }
{
    match start_bound(relations, scope, &bound, holder, false) {
        Started::Read(evidence, binder) => Step::Done(Value::Bound(evidence, binder)),
        Started::Stopped(rest) => rest.read_argument(relations, scope),
    }
}

/// How far a bound can be read without the machine.
#[derive(Clone, Copy)]
pub enum Started<'a> {
    Read(Evidence, IdRange<key::Origin>),
    Stopped(Bounding<'a>),
}

pub fn start_bound<'a>(
    relations: &mut Relations,
    scope: &Scope<'a>,
    bound: &Term<'a>,
    holder: Holder,
    skips_values: bool,
) -> Started<'a>
    requires bound { ReadsBound scope.now relations.old.tables bound.now }
    requires holder { IsHolder relations.old.tables holder }
    ensures {
        Starts scope.now
          (bound_on relations.old.tables (trait_in bound.now.home.table.now bound.now.ty))
          relations.new.tables result
    }
{
    let Term { home, ty, instance } = *bound;
    let count = binder_count(scope.head(home, ty));
    let inside = Instance {
        binder: relations.open_binder(count, holder),
        depth: 0,
        ..instance
    };

    let is_wanted = matches!(holder, Holder::Placeholder);
    let outer = relations.families.enter(if is_wanted {
        Clauses::Limiting
    } else {
        Clauses::Required
    });
    let opened = Term {
        instance: inside,
        ..*bound
    };
    if let Some(evidence) = read_plain(relations, scope, &opened) {
        relations.families.clauses = outer;
        return Started::Read(evidence, inside.binder);
    }
    let first_opened = relations.tables.next_opened();
    let lifetimes = relations.lifetimes(homes::lifetimes(home, ty, &instance), &inside);
    let arguments = relations.reserve_arguments(homes::parts(home, ty, &instance).len());
    let bounding = Bounding {
        bound: opened,
        item: trait_of(scope, home, ty),
        lifetimes,
        arguments,
        next: 0,
        first_opened,
        outer,
        skips_values,
    };
    bounding.read_quickly(relations, scope)
}

/// Most bounds have only a type to be on, so there is no need to look the trait up.
#[inline(always)]
fn read_plain(relations: &mut Relations, scope: &Scope<'_>, bound: &Term<'_>) -> Option<Evidence>
    requires { ReadsBound scope.now relations.old.tables bound.now }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures kept { OnNone result (relations.new.tables ≡ relations.old.tables) }
    ensures on {
        IfSome result
          λ it. IsOn relations.new.tables it (trait_in bound.now.home.table.now bound.now.ty)
    }
{
    let Term { home, ty, instance } = *bound;
    let Head::Bound {
        trait_id,
        has_self: true,
        binds: 0,
    } = scope.head(home, ty)
    else {
        return None;
    };
    let &[subject] = homes::parts(home, ty, &instance) else {
        return None;
    };
    if !home.table.lifetimes_at(ty).is_empty() || may_be_witness(home, subject) {
        return None;
    }
    let first_opened = relations.tables.next_opened();
    let part = Term {
        home,
        ty: subject,
        instance,
    };
    let regions = relations.quick_regions(scope, &part)?;
    let first = relations.tables.push_argument(Argument::Type(regions));
    Some(Evidence {
        trait_id,
        of: Instance::new(IdRange::empty(), relations.tables.arguments_since(first)),
        fixed: IdRange::empty(),
        source: Source::Other,
        opened: relations.tables.opened_since(first_opened),
    })
}

#[inline]
fn may_be_witness(home: Home<'_>, ty: Ty) -> bool
    requires { Has home.table.now ty }
    ensures {
        IsFalse result
        → (world : World) → shows world home.table.now home.generics.now ty ≡ None
    }
{
    match home.table.head_at(ty) {
        Head::Parameter(index) => matches!(
            home.generics.parameters().get(index as usize),
            Some(Parameter::Witness(_))
        ),
        Head::Impl(_) | Head::BuiltIn(_) | Head::Part(_) | Head::Apply(_) => true,
        _ => false,
    }
}

/// A bound on `item`, whose arguments before the next have been read.
#[derive(Clone, Copy)]
pub struct Bounding<'a> {
    /// At the instance that has its `for<..>` open.
    bound: Term<'a>,
    item: &'a Item,
    lifetimes: Regions,
    arguments: IdRange<key::Argument>,
    next: u32,
    first_opened: OpenedId,
    outer: Clauses,
    /// Its bindings get no regions, and the caller drops them.
    skips_values: bool,
}

impl<'a> Bounding<'a> {
    ghost { from Rattle.borrowck.specs.Ids.Rows use len };
    ghost {
      from Rattle.borrowck.specs.Internal.Terms.Bounds use
        IsBounding, IsNextPart, ShowsNext, SuitsNext, TakesType, TakesWitness, rest_of_bound
    };
    ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use Refills };
    ghost { from Rattle.borrowck.specs.Internal.Terms.Types use Reads };
    ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
    ghost { from Rattle.types.specs.Checks.Kinds use parameter_count };

    fn read_rest(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsBounding scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (rest_of_bound relations.old.tables self)
              relations.new.tables result
        }
    {
        match self.read_quickly(relations, scope) {
            Started::Read(evidence, binder) => Step::Done(Value::Bound(evidence, binder)),
            Started::Stopped(rest) => rest.read_argument(relations, scope),
        }
    }

    #[inline(always)]
    fn read_quickly(self, relations: &mut Relations, scope: &Scope<'a>) -> Started<'a>
        requires { IsBounding scope.now relations.old.tables self }
        ensures {
            Starts scope.now
              (rest_of_bound relations.old.tables self)
              relations.new.tables result
        }
    {
        for next in self.next..self.arguments.len() {
            let at = Bounding { next, ..self };
            let Some(argument) = at.quick_argument(relations, scope) else {
                return Started::Stopped(at);
            };
            at.set(relations, scope, argument);
        }
        relations.families.clauses = self.outer;

        let parts = Instance::new(self.lifetimes, self.arguments);
        let Term { home, ty, instance } = self.bound;
        let binder = binder_of_arguments(home.table, ty, instance.binder);
        let evidence = describe(relations, self.item, parts, binder);
        let opened = relations.tables.opened_since(self.first_opened);
        Started::Read(Evidence { opened, ..evidence }, instance.binder)
    }

    #[inline]
    fn part(&self, relations: &Relations, scope: &Scope<'a>) -> Term<'a>
        requires state { IsBounding scope.now relations.now.tables self.now }
        requires next { self.now.next < len self.now.arguments }
        ensures reads { Reads scope.now relations.now.tables result }
        ensures next { IsNextPart self.now result }
    {
        let Term { home, ty, instance } = self.bound;
        let ty = homes::parts(home, ty, &instance)[self.next as usize];
        Term { home, ty, instance }
    }

    /// Whether the next argument is the trait's, and not a binding.
    #[inline]
    fn is_given(&self) -> bool
        requires { 1 < parameter_count self.now.item.now }
        ensures { IsTrue result ↔ (self.now.next + 1 < parameter_count self.now.item.now) }
    {
        (self.next as usize) < self.item.generics().parameters().len() - 1
    }

    /// The argument, if no witness has to be read for it. A witness that is a parameter is passed
    /// on as it is.
    #[inline]
    fn quick_argument(&self, relations: &mut Relations, scope: &Scope<'a>) -> Option<Argument>
        requires state { IsBounding scope.now relations.old.tables self.now }
        requires next { self.now.next < len self.now.arguments }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures suits { IfSome result (SuitsNext relations.new.tables self.now) }
    {
        if !self.is_given() {
            if self.skips_values {
                return Some(self.value(relations, scope, IdRange::empty()));
            }
            return self.quick_binding(relations, scope);
        }
        let part = self.part(relations, scope);
        if asked_bound(scope, self.item, self.next).is_none() {
            return Some(Argument::Type(relations.quick_regions(scope, &part)?));
        }
        let Head::Parameter(index) = scope.head(part.home, part.ty) else {
            return None;
        };
        Some(relations.tables.argument(part.instance.arguments.at(index)))
    }

    fn quick_binding(&self, relations: &mut Relations, scope: &Scope<'a>) -> Option<Argument>
        requires state { IsBounding scope.now relations.old.tables self.now }
        requires next { self.now.next < len self.now.arguments }
        requires late { parameter_count self.now.item.now ≤ self.now.next + 1 }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures suits { IfSome result (SuitsNext relations.new.tables self.now) }
    {
        let part = self.part(relations, scope);
        if self.takes_witness(relations, scope, part) {
            return None;
        }
        let regions = relations.quick_regions(scope, &part)?;
        Some(self.value(relations, scope, regions))
    }

    pub fn read_argument(self, relations: &Relations, scope: &Scope<'a>) -> Next<'a>
        requires state { IsBounding scope.now relations.now.tables self }
        requires next { self.next < len self.arguments }
        ensures {
            Leads scope.now
              (rest_of_bound relations.now.tables self)
              relations.now.tables result
        }
    {
        let part = self.part(relations, scope);
        if !self.takes_witness(relations, scope, part) {
            return Step::Call(
                Task::Regions(part),
                Frame::Regions(OnRegions::BoundArgument(self)),
            );
        }
        let ty = bound_witness(relations, scope, part.home, part.ty, &part.instance);
        Step::Call(
            Task::Evidence(Term { ty, ..part }),
            Frame::Evidence(OnEvidence::BoundArgument(self)),
        )
    }

    /// Whether the next argument is a witness, or a binding that gives one.
    fn takes_witness(&self, relations: &Relations, scope: &Scope<'a>, part: Term<'a>) -> bool
        requires state { IsBounding scope.now relations.now.tables self.now }
        requires part { Reads scope.now relations.now.tables part × IsNextPart self.now part }
        ensures witness { IsTrue result → TakesWitness relations.now.tables self.now }
        ensures plain { IsFalse result → TakesType self.now }
    {
        if self.is_given() {
            asked_bound(scope, self.item, self.next).is_some()
        } else {
            fixes_witness(
                scope,
                part.home,
                scope.head(part.home, self.bound.ty),
                part.ty,
            )
        }
    }

    pub fn after_type(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        regions: Regions,
    ) -> Next<'a>
        requires state { IsBounding scope.now relations.old.tables self }
        requires next { (self.next < len self.arguments) × TakesType self }
        requires regions { regions.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (rest_of_bound relations.old.tables self)
              relations.new.tables result
        }
    {
        if self.is_given() {
            return self.after_argument(relations, scope, Argument::Type(regions));
        }
        let argument = self.value(relations, scope, regions);
        self.after_argument(relations, scope, argument)
    }

    fn value(&self, relations: &mut Relations, scope: &Scope<'a>, regions: Regions) -> Argument
        requires state { IsBounding scope.now relations.old.tables self.now }
        requires next { self.now.next < len self.now.arguments }
        requires late { parameter_count self.now.item.now ≤ self.now.next + 1 }
        requires regions { regions.end ≤ relations.old.tables.regions }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures suits { SuitsNext relations.new.tables self.now result }
    {
        let part = self.part(relations, scope);
        argument_for(relations, scope, part.home, part.ty, regions)
    }

    pub fn after_witness(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        shown: EvidenceId,
    ) -> Next<'a>
        requires state { IsBounding scope.now relations.old.tables self }
        requires next { (self.next < len self.arguments) × TakesWitness relations.old.tables self }
        requires shown {
            HasEvidence relations.old.tables shown × ShowsNext relations.old.tables self shown
        }
        ensures {
            Leads scope.now
              (rest_of_bound relations.old.tables self)
              relations.new.tables result
        }
    {
        let part = self.part(relations, scope);
        let argument = bind_witness(relations, scope, part.home, part.ty, shown);
        self.after_argument(relations, scope, argument)
    }

    fn after_argument(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        argument: Argument,
    ) -> Next<'a>
        requires state { IsBounding scope.now relations.old.tables self }
        requires next { self.next < len self.arguments }
        requires argument { SuitsNext relations.old.tables self argument }
        ensures {
            Leads scope.now
              (rest_of_bound relations.old.tables self)
              relations.new.tables result
        }
    {
        self.set(relations, scope, argument);
        let next = self.next + 1;
        Bounding { next, ..self }.read_rest(relations, scope)
    }

    #[inline]
    fn set(&self, relations: &mut Relations, scope: &Scope<'a>, argument: Argument)
        requires state { IsBounding scope.now relations.old.tables self.now }
        requires next { self.now.next < len self.now.arguments }
        requires argument { SuitsNext relations.old.tables self.now argument }
        ensures refills {
            Refills self.now.arguments.start relations.old.tables relations.new.tables
        }
        ensures state {
            IsBounding scope.now relations.new.tables (record self.now { next = self.now.next + 1 })
        }
    {
        let place = self.arguments.at(self.next);
        relations.tables.set_argument(place, argument);
    }
}

/// The arguments of [`Relations::own_bound`].
#[derive(Clone, Copy)]
pub struct OwnBound {
    pub bound: Ty,
    pub closed: Regions,
    pub self_type: Option<Regions>,
    pub holder: Holder,
}

impl OwnBound {
    ghost { from Rattle.borrowck.specs.Internal.Terms.Bounds use IsOwnBound };

    pub fn start<'a>(self, relations: &Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsOwnBound scope.now relations.now.tables self }
        ensures {
            Leads scope.now
              (bound_on relations.now.tables (trait_in relations.now.tables.table self.bound))
              relations.now.tables result
        }
    {
        Step::Call(
            Task::Shape(self.bound),
            Frame::Shape(OnShape::OwnBound(self)),
        )
    }

    pub fn after_shape<'a>(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        shape: Shape,
    ) -> Next<'a>
        requires state { IsOwnBound scope.now relations.old.tables self }
        requires shape { IsShape relations.old.tables shape }
        ensures {
            Leads scope.now
              (bound_on relations.old.tables (trait_in relations.old.tables.table self.bound))
              relations.new.tables result
        }
    {
        let (bound, head) = (self.bound, scope.table.head_at(self.bound));
        relations.kept.note_binder(binder_count(head), self.holder);
        let (regions, binder) = relations.open_shape(head, shape, self.closed, self.holder);
        let split = Split {
            ty: bound,
            regions,
            first: self.self_type,
        };
        let opened = Opened {
            item: trait_of(scope, scope.home(), bound),
            shape,
            regions,
            binder,
            of_arguments: binder_of_arguments(scope.table, bound, binder),
        };
        Step::Call(
            Task::Split(split),
            Frame::Instance(OnInstance::OwnBound(opened)),
        )
    }
}

/// One of the body's bounds on `item`, with origins for the lifetimes that it binds.
#[derive(Clone, Copy)]
pub struct Opened<'a> {
    item: &'a Item,
    shape: Shape,
    regions: Regions,
    binder: IdRange<key::Origin>,
    of_arguments: IdRange<key::Origin>,
}

impl<'a> Opened<'a> {
    ghost { from Rattle.borrowck.specs.Internal.Terms.Bounds use IsOpened };

    pub fn after_split(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        parts: Instance,
    ) -> Next<'a>
        requires state { IsOpened relations.old.tables self }
        requires parts {
            IsInstance relations.old.tables parts
            × AreOfBound relations.old.tables self.item.now parts
        }
        ensures {
            Leads scope.now
              (bound_on relations.old.tables (Some self.item.now.path.id))
              relations.new.tables result
        }
    {
        let evidence = describe(relations, self.item, parts, self.of_arguments);
        let first = relations.tables.next_opened();
        self.note_implied(relations);
        let opened = relations.tables.opened_since(first);
        Step::Done(Value::Bound(Evidence { opened, ..evidence }, self.binder))
    }

    #[inline]
    fn note_implied(&self, relations: &mut Relations)
        requires { IsOpened relations.old.tables self.now }
        ensures { Grows relations.old.tables relations.new.tables }
    {
        if self.binder.is_empty() {
            return;
        }
        for &bound in relations.tables.all_implied(self.shape).as_slice() {
            if let Some(pair) = implied_origins(relations, self.shape, bound, self.regions) {
                relations.tables.push_opened(pair);
            }
        }
    }
}

/// The trait's arguments come first, but for its own witness.
fn describe(
    relations: &Relations,
    item: &Item,
    parts: Instance,
    binder: IdRange<key::Origin>,
) -> Evidence
    requires binder { binder.end ≤ relations.now.tables.origins }
    requires ids { IsInstance relations.now.tables parts }
    requires parts { AreOfBound relations.now.tables item.now parts }
    ensures valid { IsEvidence relations.now.tables result }
    ensures complete { IsComplete relations.now.tables result }
    ensures describes { (result.trait_id ≡ item.now.path.id) × (result.source ≡ Source.Other) }
{
    let mut fixed = parts.arguments;
    let given = fixed.split_front((item.generics().parameters().len() - 1) as u32);
    Evidence {
        trait_id: item.id(),
        of: Instance {
            binder,
            ..Instance::new(parts.lifetimes, given)
        },
        fixed,
        source: Source::Other,
        opened: IdRange::empty(),
    }
}

/// Requires a witness to be about the type that has these regions.
pub fn require_witness_for(
    relations: &mut Relations,
    scope: &Scope<'_>,
    witness: Ty,
    regions: Regions,
)
    requires serves { Serves scope.now relations.old.tables }
    requires ids { regions.end ≤ relations.old.tables.regions }
    requires witness { IsOwnWitness scope.now witness }
    ensures { Grows relations.old.tables relations.new.tables }
{
    let within = Instance {
        reading: relations.stored.new_reading(),
        ..own_uncached(relations)
    };
    let shown = relations.evidence_of(scope, scope.home(), witness, within);
    let about = relations.self_type(shown);
    relations.equate(regions, about);
}

/// The function's own parameters, at which nothing that is read is remembered.
pub fn own_uncached(relations: &Relations) -> Instance
    ensures ids { IsInstance relations.now.tables result }
    ensures room {
        HasRoom result relations.now.tables.own_arguments relations.now.tables.own_lifetimes
    }
    ensures filled {
        IsOwn relations.now.tables.rows relations.now.tables.table relations.now.tables.generics
          result
    }
    ensures other { result.is_own ≡ false }
{
    let own = relations.tables.own();
    Instance::new(own.lifetimes, own.arguments)
}
