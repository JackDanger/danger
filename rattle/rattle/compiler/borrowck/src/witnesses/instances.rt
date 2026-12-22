// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an item's generic parameters stand for at each use of it.

ghost { from Rattle.borrowck.specs.Ids.Rows use HasMore, len };
ghost {
  from Rattle.borrowck.specs.Ids.Tables use
    Grows, HasEvidence, HasNoMore, HasRoom, IsArgument, IsInstance, role_in, world
};
ghost { from Rattle.borrowck.specs.Internal.Known.Families use IsOwnIfTyped };
ghost { from Rattle.borrowck.specs.Internal.Known.Reading use IsAskedAt };
ghost { from Rattle.borrowck.specs.Internal.Known.Roles use ArePlain, Copies, EndsBefore };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Scopes use
    AreFor, Fills, IsOfTrait, IsWritten, Sees, Serves, Shows, Suits, SuppliesAll, shown_in
};
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use IsNamedBy, StandFor, Stands };
ghost { from Rattle.borrowck.specs.Internal.Terms.Machine use Leads };
ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use Refills };
ghost { from Rattle.known.specs.Scopes use CanRead, reach, seen };
ghost { from Rattle.known.specs.Typed use IsValueOf };
ghost { from Rattle.known.specs.Witnesses use early_parameters };
ghost { from Rattle.known.specs.World use IsUsable };
ghost { from Rattle.types.specs.Checks.Kinds use AreArguments };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from RattleLemmas.Options use IfSome, OnNone };

use crate::context::{Home, Scope};
use crate::families::add_binding;
use crate::families::nested::{innermost, wrap};
use crate::ids::{EvidenceId, key};
use crate::origins::Holder;
use crate::range::IdRange;
use crate::regions::shapes::take_lifetimes;
use crate::regions::terms::{
    Frame, Next, OnBound, OnEvidence, OnRegions, OnShape, Task, Term, Value,
};
use crate::regions::{Argument, Instance, Regions, Relations};
use crate::witnesses::bounds::{Started, start_bound};
use crate::witnesses::meeting::Wanted;
use crate::witnesses::reading::asked_bound;
use crate::witnesses::unconditional::is_unconditional;
use crate::witnesses::{Evidence, Written, is_forwarded};
use stack::Step;
use types::{Head, Item, ItemKind, Lifetime, Ty};
use walk::Preorder;

impl Relations {
    /// Fills in an item's parameters after the `known` ones, and requires its bounds.
    pub fn instantiate(
        &mut self,
        scope: &Scope<'_>,
        item: &Item,
        known: Instance,
        written: &Written<'_>,
    ) -> Instance
        requires serves { Serves scope.now self.old.tables }
        requires known { IsInstance self.old.tables known }
        requires written { IsInstance self.old.tables written.now.within }
        requires item { IsUsable (reach scope.now) item.now }
        requires reads { IsWritten scope.now written.now }
        requires supplies { SuppliesAll self.old.tables written.now }
        requires filled { Fills self.old.tables known item.now (len known.arguments) }
        requires suit { AreFor self.old.tables written.now item.now (len known.arguments) }
        requires all {
            length item.now.generics.parameters
            ≤ (len known.arguments) + length written.now.terms.now
        }
        requires terms {
            AreArguments
              (seen scope.now)
              written.now.home.table.now written.now.home.generics.now item.now
              (len known.arguments)
              written.now.terms.now 0
        }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { IsInstance self.new.tables result }
        ensures len { HasMore known.arguments result.arguments (length written.now.terms.now) }
        ensures filled { Fills self.new.tables result item.now (len result.arguments) }
        ensures room { HasRoom result 0 (length item.now.generics.lifetimes) }
        ensures suits { Suits result item.now.generics }
        ensures other { result.is_own ≡ false }
    {
        let instance = self.fill_in(scope, item, known, written);
        self.require_outlives(scope, item, instance);
        instance
    }

    /// The same, but for its bounds on lifetimes.
    #[inline]
    fn fill_in(
        &mut self,
        scope: &Scope<'_>,
        item: &Item,
        known: Instance,
        written: &Written<'_>,
    ) -> Instance
        requires serves { Serves scope.now self.old.tables }
        requires known { IsInstance self.old.tables known }
        requires written { IsInstance self.old.tables written.now.within }
        requires item { IsUsable (reach scope.now) item.now }
        requires reads { IsWritten scope.now written.now }
        requires supplies { SuppliesAll self.old.tables written.now }
        requires filled { Fills self.old.tables known item.now (len known.arguments) }
        requires suit { AreFor self.old.tables written.now item.now (len known.arguments) }
        requires enough {
            early_parameters item.now ≤ (len known.arguments) + length written.now.terms.now
        }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { IsInstance self.new.tables result }
        ensures len { HasMore known.arguments result.arguments (length written.now.terms.now) }
        ensures longer { HasNoMore known result }
        ensures filled { Fills self.new.tables result item.now (len result.arguments) }
        ensures room { HasRoom result 0 (length item.now.generics.lifetimes) }
        ensures other { result.is_own ≡ false }
    {
        let it = Use {
            item,
            lifetimes: known.lifetimes,
            arguments: known.arguments,
            written: *written,
            subject: IdRange::empty(),
        };
        self.run(scope, Task::FillIn(it)).instance()
    }

    /// Divides the regions of one of the body's entries among its parts, after an optional `first`.
    pub fn split(
        &mut self,
        scope: &Scope<'_>,
        ty: Ty,
        regions: Regions,
        first: Option<Regions>,
    ) -> Instance
        requires serves { Serves scope.now self.old.tables }
        requires regions { regions.end ≤ self.old.tables.regions }
        requires first { IfSome first (λ it. (it.end ≤ self.old.tables.regions)) }
        requires ty { Has scope.now.table.now ty }
        ensures grows { Grows self.old.tables self.new.tables }
        ensures valid { IsInstance self.new.tables result }
        ensures len {
            first ≡ None
            → result.arguments.end ≡ result.arguments.start
                + length (node_at scope.now.table.now ty).children
        }
        ensures len_after_first {
            IfSome first λ _.
              result.arguments.end ≡ result.arguments.start
                + 1
                + length (node_at scope.now.table.now ty).children
        }
        ensures lifetimes {
            result.lifetimes.end - result.lifetimes.start
            ≡ length (node_at scope.now.table.now ty).lifetimes
        }
        ensures closed { HasRoom result 0 0 × (result.is_own ≡ false) }
        ensures last { EndsBefore self.old.tables.rows result.arguments.start }
        ensures roles {
            StandFor
              (world self.new.tables)
              self.new.tables.rows self.new.tables.table self.new.tables.generics
              (node_at scope.now.table.now ty).children
              (result.arguments.end - length (node_at scope.now.table.now ty).children)
        }
    {
        self.run(scope, Task::Split(Split { ty, regions, first }))
            .instance()
    }
}

/// An item, the lifetimes and arguments that it starts with, and what is written for the rest.
#[derive(Clone, Copy)]
pub struct Use<'a> {
    pub item: &'a Item,
    pub lifetimes: Regions,
    pub arguments: IdRange<key::Argument>,
    pub written: Written<'a>,
    /// For an impl, the regions that its type will be equated with, or none.
    pub subject: Regions,
}

impl<'a> Use<'a> {
    ghost { from Rattle.borrowck.specs.Internal.Terms.Instances use IsUse, instance_for };

    #[inline(always)]
    pub fn fill_in(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsUse scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (instance_for relations.old.tables self)
              relations.new.tables result
        }
    {
        let (item, written) = (self.item, self.written);
        let given = relations.lifetimes(written.lifetimes, &written.within);
        let mut lifetimes = relations.concat(self.lifetimes, given);
        for count in lifetimes.len() as usize..item.generics().lifetimes().len() {
            let inferred = relations.lifetimes(&[Lifetime::Inferred], &written.within);
            lifetimes = relations.concat(lifetimes, inferred);
        }

        let arguments = extend_arguments(relations, self.arguments, written.terms.len());
        let filling = Filling {
            item,
            written,
            lifetimes,
            arguments,
            first: self.arguments.len(),
            next: self.arguments.len(),
            subject: self.subject,
        };
        filling.fill_rest(relations, scope)
    }
}

/// An instance whose arguments before the next have been read.
#[derive(Clone, Copy)]
pub struct Filling<'a> {
    item: &'a Item,
    written: Written<'a>,
    lifetimes: Regions,
    arguments: IdRange<key::Argument>,
    /// The parameter that the first term is for.
    first: u32,
    next: u32,
    subject: Regions,
}

impl<'a> Filling<'a> {
    ghost { from Rattle.borrowck.specs.Internal.Terms.Bounds use ReadsBound };
    ghost {
      from Rattle.borrowck.specs.Internal.Terms.Instances use
        FillsNext, HasNext, IsFilling, asked_next, rest_of_instance
    };
    ghost { from Rattle.borrowck.specs.Internal.Terms.Outcomes use IsOn };
    ghost { from Rattle.borrowck.specs.Internal.Terms.Types use Reads };
    ghost { from Rattle.types.specs.Checks.Kinds use trait_in };

    fn fill_rest(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsFilling scope.now relations.old.tables self }
        ensures {
            Leads scope.now
              (rest_of_instance relations.old.tables self)
              relations.new.tables result
        }
    {
        for next in self.next..self.arguments.len() {
            let at = Filling { next, ..self };
            if let Some(bound) = asked_bound(scope, self.item, next) {
                if let Some(step) = at.fill_witness(relations, scope, bound) {
                    return step;
                }
                continue;
            }
            let term = at.term(relations, scope);
            let Some(regions) = relations.quick_regions(scope, &term) else {
                return Step::Call(Task::Regions(term), Frame::Regions(OnRegions::Argument(at)));
            };
            let shared = at.shared(relations, scope, regions);
            at.set(relations, scope, Argument::Type(shared));
        }
        Step::Done(Value::Instance(Instance::new(self.lifetimes, self.arguments)))
    }

    /// Sets the next argument, or gives the step to take if something has to be read first.
    #[inline(always)]
    fn fill_witness(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        bound: Ty,
    ) -> Option<Next<'a>>
        requires state { HasNext scope.now relations.old.tables self }
        requires bound { IsAskedAt (seen scope.now) self.item.now self.next bound }
        ensures step {
            IfSome result (
              Leads scope.now
                (rest_of_instance relations.old.tables self)
                relations.new.tables)
        }
        ensures set {
            OnNone result (
              Refills self.arguments.start relations.old.tables relations.new.tables
              × IsFilling scope.now relations.new.tables
                  (record self { next = self.next + 1 }))
        }
    {
        let asked = self.asked(relations, scope, bound);
        if self.is_forwarded(relations, scope, &asked) {
            let frame = Frame::Bound(OnBound::Forwarded(self));
            return Some(Step::Call(Task::Bound(asked, Holder::Statement), frame));
        }
        let (read, binder) = match start_bound(relations, scope, &asked, Holder::Placeholder, false)
        {
            Started::Read(read, binder) => (read, binder),
            Started::Stopped(rest) => {
                let frame = Frame::Bound(OnBound::Asked(self));
                return Some(Step::Call(Task::RestOfBound(rest), frame));
            }
        };
        let Some(shown) = self.quick_witness(relations, scope, &read, binder) else {
            return Some(self.show(relations, scope, read, Some(binder)));
        };
        self.set(relations, scope, Argument::Witness(shown));
        None
    }

    #[inline]
    fn term(&self, relations: &Relations, scope: &Scope<'a>) -> Term<'a>
        requires { HasNext scope.now relations.now.tables self.now }
        ensures reads { Reads scope.now relations.now.tables result }
        ensures home { result.home.table.now ≡ self.now.written.home.table.now }
        ensures within { result.instance ≡ self.now.written.within }
        ensures suits {
            (trait : ℕ)
            → asked_next self.now ≡ Some trait
            → shown_in relations.now.tables result.home result.ty ≡ Some trait
        }
    {
        Term {
            home: self.written.home,
            ty: self.written.term(scope, (self.next - self.first) as usize),
            instance: self.written.within,
        }
    }

    pub fn after_type(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        regions: Regions,
    ) -> Next<'a>
        requires state { HasNext scope.now relations.old.tables self }
        requires plain { asked_next self ≡ None }
        requires regions { regions.end ≤ relations.old.tables.regions }
        ensures {
            Leads scope.now
              (rest_of_instance relations.old.tables self)
              relations.new.tables result
        }
    {
        let shared = self.shared(relations, scope, regions);
        self.after_argument(relations, scope, Argument::Type(shared))
    }

    /// The next argument's regions. Those of the subject stand for them where the two will be equated,
    /// so that the witnesses for one type ask their own bounds of the same origins.
    #[inline]
    fn shared(&self, relations: &mut Relations, scope: &Scope<'a>, own: Regions) -> Regions
        requires state { HasNext scope.now relations.old.tables self.now }
        requires own { own.end ≤ relations.old.tables.regions }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures valid { result.end ≤ relations.new.tables.regions }
    {
        if self.subject.is_empty() || own.is_empty() {
            return own;
        }
        let mut rest = self.subject;
        let Some(before) = self.place_in_subject(relations, scope) else {
            return own;
        };
        if before > rest.len() || own.len() > rest.len() - before {
            return own;
        }
        rest.split_front(before);
        let part = rest.split_front(own.len());
        relations.equate(own, part);
        relations.held_like(own, part)
    }

    /// How many regions of the impl's type come before the next parameter's, if its parts up to there
    /// bind no lifetime and name only earlier parameters.
    fn place_in_subject(&self, relations: &Relations, scope: &Scope<'a>) -> Option<u32>
        requires { HasNext scope.now relations.now.tables self.now }
    {
        let (table, ItemKind::Impl(it)) = (self.item.table(), self.item.kind()) else {
            return None;
        };
        let (mut walk, mut before) = (Preorder::new(it.self_ty()), 0u32);
        while let Some(part) = walk.next() {
            let count = match table.head_at(part) {
                Head::Parameter(index) if index == self.next => return Some(before),
                Head::Parameter(index) if index < self.next => {
                    let Argument::Type(regions) = relations
                        .tables
                        .argument(self.arguments.at(index))
                    else {
                        return None;
                    };
                    regions.len()
                }
                head if lists_its_parts(head) => {
                    walk.enter(table.children_at(part));
                    u32::try_from(table.lifetimes_at(part).len()).ok()?
                }
                _ => return None,
            };
            before = before.checked_add(count)?;
        }
        None
    }

    #[inline]
    fn asked(&self, relations: &Relations, scope: &Scope<'a>, bound: Ty) -> Term<'a>
        requires state { HasNext scope.now relations.now.tables self.now }
        requires bound { IsAskedAt (seen scope.now) self.now.item.now self.now.next bound }
        ensures reads { ReadsBound scope.now relations.now.tables result }
        ensures on { trait_in result.home.table.now result.ty ≡ asked_next self.now }
    {
        Term {
            home: scope.home_of(self.item),
            ty: bound,
            instance: Instance::new(self.lifetimes, self.arguments),
        }
    }

    #[inline]
    fn is_forwarded(&self, relations: &Relations, scope: &Scope<'a>, asked: &Term<'a>) -> bool
        requires state { HasNext scope.now relations.now.tables self.now }
        requires asked { ReadsBound scope.now relations.now.tables asked.now }
    {
        let witness = self.term(relations, scope).ty;
        is_forwarded(asked.home.table, asked.ty, &self.written, witness)
    }

    /// The evidence for the next argument, if its witness doesn't have to be read.
    #[inline]
    fn quick_witness(
        &self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        bound: &Evidence,
        placeholders: IdRange<key::Origin>,
    ) -> Option<EvidenceId>
        requires state { HasNext scope.now relations.old.tables self.now }
        requires bound { IsOn relations.old.tables bound.now (asked_next self.now) }
        requires placeholders { placeholders.end ≤ relations.old.tables.origins }
        ensures grows { Grows relations.old.tables relations.new.tables }
        ensures kept { OnNone result (relations.new.tables ≡ relations.old.tables) }
        ensures valid { IfSome result (HasEvidence relations.new.tables) }
        ensures shows { IfSome result λ id. Shows relations.new.tables id (asked_next self.now) }
    {
        let witness = self.term(relations, scope);
        if witness.instance.is_own
            && is_unconditional(&mut relations.holding, scope, bound.trait_id, witness.ty)
        {
            return Some(relations.tables.push_evidence(*bound));
        }
        let wanted = Wanted::new(relations, bound, Some(placeholders));
        wanted.show_quickly(relations, scope, &witness)
    }

    pub fn show(
        self,
        relations: &Relations,
        scope: &Scope<'a>,
        bound: Evidence,
        placeholders: Option<IdRange<key::Origin>>,
    ) -> Next<'a>
        requires state { HasNext scope.now relations.now.tables self }
        requires bound { IsOn relations.now.tables bound (asked_next self) }
        requires placeholders { IfSome placeholders λ it. it.end ≤ relations.now.tables.origins }
        ensures {
            Leads scope.now
              (rest_of_instance relations.now.tables self)
              relations.now.tables result
        }
    {
        let wanted = Wanted::new(relations, &bound, placeholders);
        Step::Call(
            Task::Show(self.term(relations, scope), wanted),
            Frame::Evidence(OnEvidence::Argument(self)),
        )
    }

    pub fn after_asked(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        bound: Evidence,
        placeholders: IdRange<key::Origin>,
    ) -> Next<'a>
        requires state { HasNext scope.now relations.old.tables self }
        requires bound { IsOn relations.old.tables bound (asked_next self) }
        requires placeholders { placeholders.end ≤ relations.old.tables.origins }
        ensures {
            Leads scope.now
              (rest_of_instance relations.old.tables self)
              relations.new.tables result
        }
    {
        match self.quick_witness(relations, scope, &bound, placeholders) {
            Some(shown) => self.after_witness(relations, scope, shown),
            None => self.show(relations, scope, bound, Some(placeholders)),
        }
    }

    pub fn after_witness(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        shown: EvidenceId,
    ) -> Next<'a>
        requires state { HasNext scope.now relations.old.tables self }
        requires shown { HasEvidence relations.old.tables shown }
        requires shows { Shows relations.old.tables shown (asked_next self) }
        ensures {
            Leads scope.now
              (rest_of_instance relations.old.tables self)
              relations.new.tables result
        }
    {
        self.after_argument(relations, scope, Argument::Witness(shown))
    }

    fn after_argument(
        self,
        relations: &mut Relations,
        scope: &Scope<'a>,
        argument: Argument,
    ) -> Next<'a>
        requires state { HasNext scope.now relations.old.tables self }
        requires argument { FillsNext relations.old.tables self argument }
        ensures {
            Leads scope.now
              (rest_of_instance relations.old.tables self)
              relations.new.tables result
        }
    {
        self.set(relations, scope, argument);
        let next = self.next + 1;
        Filling { next, ..self }.fill_rest(relations, scope)
    }

    #[inline]
    fn set(&self, relations: &mut Relations, scope: &Scope<'a>, argument: Argument)
        requires state { HasNext scope.now relations.old.tables self.now }
        requires argument { FillsNext relations.old.tables self.now argument }
        ensures refills {
            Refills self.now.arguments.start relations.old.tables relations.new.tables
        }
        ensures state {
            IsFilling scope.now relations.new.tables (record self.now { next = self.now.next + 1 })
        }
    {
        let (term, place) = (self.term(relations, scope), self.arguments.at(self.next));
        relations.tables.set_argument(place, argument);
        if term.instance.is_own {
            relations.note_type(place, term.ty);
        }
    }
}

/// Whether the regions of such a type are its lifetimes, and then its parts' regions.
fn lists_its_parts(head: Head) -> bool {
    matches!(
        head,
        Head::Named(_)
            | Head::Tuple
            | Head::Array
            | Head::Reference(_)
            | Head::Pointer { .. }
            | Head::Scalar(_)
            | Head::Number(_)
    )
}

/// The arguments of [`Relations::split`].
#[derive(Clone, Copy)]
pub struct Split {
    pub ty: Ty,
    pub regions: Regions,
    pub first: Option<Regions>,
}

impl Split {
    ghost { from Rattle.borrowck.specs.Internal.Terms.Instances use IsSplit, parts_of };

    pub fn start<'a>(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsSplit scope.now relations.old.tables self }
        ensures { Leads scope.now (parts_of relations.old.tables self) relations.new.tables result }
    {
        let (ty, mut rest) = (self.ty, self.regions);
        let lifetimes = take_lifetimes(relations, scope, ty, &mut rest);

        let start = relations.tables.next_argument();
        if let Some(regions) = self.first {
            relations.tables.push_argument(Argument::Type(regions));
        }
        let parts = relations.reserve_arguments(scope.table.children_at(ty).len());
        let splitting = Splitting {
            ty,
            instance: Instance::new(lifetimes, IdRange::new(start, parts.end())),
            parts,
            next: 0,
            rest,
        };
        splitting.split_rest(relations, scope)
    }
}

#[derive(Clone, Copy)]
pub struct Splitting {
    ty: Ty,
    instance: Instance,
    /// The arguments that are for the type's parts.
    parts: IdRange<key::Argument>,
    next: u32,
    /// The regions of the parts from the next on.
    rest: Regions,
}

impl Splitting {
    ghost { from Rattle.borrowck.specs.Internal.Terms.Instances use IsSplitting, rest_of_parts };

    pub fn split_rest<'a>(self, relations: &mut Relations, scope: &Scope<'a>) -> Next<'a>
        requires { IsSplitting scope.now relations.old.tables self }
        ensures {
            Leads scope.now (rest_of_parts relations.old.tables self) relations.new.tables result
        }
    {
        let (children, mut rest) = (scope.table.children_at(self.ty), self.rest);
        for next in self.next..self.parts.len() {
            let part = children[next as usize];
            let Some(shape) = relations.known_shape(scope, part) else {
                let at = Splitting { next, rest, ..self };
                return Step::Call(Task::Shape(part), Frame::Shape(OnShape::Split(at)));
            };
            let own = relations.cut(&mut rest, shape.len());
            let argument = argument_for(relations, scope, scope.home(), part, own);
            relations.tables.set_argument(self.parts.at(next), argument);
        }
        Step::Done(Value::Instance(self.instance))
    }
}

/// The instance of a struct or an enum, for a value with these regions.
pub fn instance_of(
    relations: &mut Relations,
    scope: &Scope<'_>,
    item: &Item,
    ty: Ty,
    regions: Regions,
) -> Instance
    requires serves { Serves scope.now relations.old.tables }
    requires ids { regions.end ≤ relations.old.tables.regions }
    requires item { IsUsable (reach scope.now) item.now }
    requires ty { Has scope.now.table.now ty }
    requires named { IsNamedBy (world relations.old.tables) scope.now.table.now ty item.now }
    requires value { IsValueOf scope.now item.now ty }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsInstance relations.new.tables result }
    ensures suits { Suits result item.now.generics }
    ensures filled {
        Fills relations.new.tables result item.now (length item.now.generics.parameters)
    }
{
    let split = relations.split(scope, ty, regions, None);
    let children = scope.table.children_at(ty);
    let was_tracked = relations.unheld.pause_inside(scope, ty);
    for index in 0..split.arguments.len() {
        if let Some(bound) = asked_bound(scope, item, index) {
            let (wanted, placeholders) = relations.bound_in(
                scope,
                scope.home_of(item),
                bound,
                split,
                Holder::Placeholder,
            );
            let own = relations.tables.own();
            let shown = relations.evidence_of(scope, scope.home(), children[index as usize], own);
            let met = relations.meet(scope, shown, wanted, placeholders);
            relations
                .tables
                .set_argument(split.arguments.at(index), Argument::Witness(met));
        }
    }
    relations.unheld.is_tracked = was_tracked;
    split
}

/// A trait's instance, which its methods' instances start with.
pub fn trait_instance(
    relations: &mut Relations,
    scope: &Scope<'_>,
    evidence: EvidenceId,
) -> Instance
    requires sees { Sees scope.now relations.old.tables }
    requires has { HasEvidence relations.old.tables evidence }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsInstance relations.new.tables result }
    ensures len { result.arguments.start < result.arguments.end }
    ensures suits {
        (trait : ℕ)
        → Shows relations.old.tables evidence (Some trait)
        → IsOfTrait relations.new.tables result trait
    }
{
    let of = relations.tables.evidence(evidence).of;
    let arguments = extend_arguments(relations, of.arguments, 1);
    relations.tables.set_argument(
        arguments.at(of.arguments.len()),
        Argument::Witness(evidence),
    );
    Instance::new(of.lifetimes, arguments)
}

pub fn extend_arguments(
    relations: &mut Relations,
    first: IdRange<key::Argument>,
    more: usize,
) -> IdRange<key::Argument>
    requires { first.end ≤ relations.old.tables.arguments }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { result.end ≤ relations.new.tables.arguments }
    ensures len { HasMore first result more }
    ensures start { result.start ≡ relations.old.tables.arguments }
    ensures last { EndsBefore relations.old.tables.rows result.start }
    ensures copies {
        Copies relations.old.tables.rows relations.new.tables.rows first.start
          (len first)
          result.start
    }
    ensures plain { ArePlain relations.new.tables.rows (result.end - more) result.end }
    ensures end { result.end ≡ relations.new.tables.arguments }
{
    let start = relations.tables.next_argument();
    for offset in 0..first.len() {
        let argument = relations.tables.argument(first.at(offset));
        relations.tables.push_argument(argument);
    }
    IdRange::new(start, relations.reserve_arguments(more).end())
}

pub fn argument_for(
    relations: &mut Relations,
    scope: &Scope<'_>,
    home: Home<'_>,
    part: Ty,
    regions: Regions,
) -> Argument
    requires serves { Serves scope.now relations.old.tables }
    requires regions { regions.end ≤ relations.old.tables.regions }
    requires reads { CanRead scope.now home part }
    requires own { IsOwnIfTyped relations.old.tables home part }
    ensures grows { Grows relations.old.tables relations.new.tables }
    ensures valid { IsArgument relations.new.tables result }
    ensures role {
        Stands
          (world relations.new.tables)
          relations.new.tables.rows home.table.now home.generics.now part
          (role_in relations.new.tables result)
    }
{
    let Head::Binding(index) = scope.head(home, part) else {
        return Argument::Type(regions);
    };
    let last = innermost(scope, home, part, index, false);
    let inner = if home.table.is_generic_binding_at(last.binding) {
        add_binding(relations, home.table, last.index, last.binding, regions)
    } else {
        Argument::Fixed(last.index, regions)
    };
    wrap(relations, last.supertraits, inner)
}
