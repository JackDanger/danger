// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic associated types, where a type or a bound names one.

mod arguments;

ghost { from Rattle.resolve.specs.Scopes use Continues, Declares, IsReady, Stays, items_of };
ghost {
  from Rattle.resolve.specs.Terms use
    Adds, AreFacts, HasSubject, HasSubjects, HasTrait, IsBound, IsFact, IsFamily, reduced_type
};
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use super::named_impl::bounds_of;
use super::search::{Frame, Next, Task, Wanted, met_by, or_unmet};
use crate::definitions::supertraits::{Supertraits, any_outlives};
use crate::error::{Outcome, at};
use crate::scope::bound::sharing::are_identical;
use crate::scope::witness::{Reduced, is_same_bound};
use crate::scope::{Bounds, Fact, Scope, Subject};
use crate::terms::{
    Arguments, Rebinding, TraitBound, add_bound_lifetimes, add_needed_lifetimes, are_all_same,
    out_of_binder, trait_arguments,
};
use crate::{Error, Feature};
pub(super) use arguments::FamilyArguments;
use base::{ItemId, SmallVec, checked};
use stack::Step;
use syntax::Bound;
use types::proved::Inference;
use types::{FAMILY_TYPE, Family, Goal, Head, Item, Items, LangItem, Lifetime, Outlives, Part, Ty};
use walk::Preorder;

/// A family whose `where` clauses are partly met, with its arguments so far.
#[derive(Drop)]
pub(crate) struct Clauses<'a> {
    outer: TraitBound,
    family: Family<'a>,
    own: Arguments,
}

impl<'a> Scope<'a> {
    ghost { from Rattle.resolve.specs.Steps.Search use AreClauses, IsNext };

    /// A part of a trait, if that is a family.
    pub(crate) fn family(&self, trait_id: ItemId, index: u32) -> Result<Option<Family<'a>>, Error>
        requires { HasTrait (items_of self.now) trait_id }
        ensures { IfOk result (λ it. IfSome it (IsFamily (items_of self.now))) }
    {
        match self
            .items()
            .present_trait(trait_id)
            .parts()
            .get(index as usize)
        {
            Some(Part::Family(_)) => Ok(Some(
                self.items()
                    .family(trait_id, index)
                    .ok_or(Error::Unavailable)?,
            )),
            _ => Ok(None),
        }
    }

    /// `own` has the fact's witness, and then the written arguments.
    fn apply(
        &mut self,
        types: &mut Inference,
        fact: Fact,
        family: Family<'_>,
        mut own: Arguments,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        requires family { IsFamily (items_of self.old) family }
        requires own { HasAll types.old.table own.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        while let Some(declared) = next_clause(self.items(), types, fact.shown(), family, &own) {
            let bound = self.normalize_bound(types, declared);
            own.push(self.require(types, bound)?.witness);
        }
        let witness = own.make(types, Head::Apply(family.index()));

        let reduced = self.family_type(types, fact.shown(), family, witness, true)?;

        // `traits::check_families` does this for each use that is in a header's table. One that has
        // given way to its value is kept there only if it is in doubt.
        if self.is_body {
            self.require_clauses(types, fact.shown(), family.id(), own)?;
        } else if let Reduced::Expanded(ty) = reduced
            && !self.assumes_needs
            && self
                .require_clauses(types, fact.shown(), family.id(), own)
                .is_err()
        {
            let index = FAMILY_TYPE;
            self.push_goal(types, Goal::Part { witness, index, ty });
        }

        match reduced {
            Reduced::Normal(ty) => Ok(ty),
            Reduced::Expanded(ty) => Ok(self.normalize_after(types, ty, 1)),
        }
    }

    /// A type can be named even at arguments that can't be dropped.
    fn require_clauses(
        &mut self,
        types: &mut Inference,
        outer: TraitBound,
        first: ItemId,
        mut own: Arguments,
    ) -> Result<(), Error>
        requires ready { IsReady self.old types.old }
        requires outer { IsBound (items_of self.old) types.old.table outer }
        requires own { HasAll types.old.table own.terms }
        ensures { Continues self.old self.new types.old types.new }
    {
        let Some(family) = self.items().bounds_family(first) else {
            return Ok(());
        };

        while let Some(declared) = next_clause(self.items(), types, outer, family, &own) {
            if self.items().lang(LangItem::Drop) == Some(declared.trait_id) {
                own.push(types.leaf(Head::Never));
            } else {
                let bound = self.normalize_bound(types, declared);
                own.push(self.require(types, bound)?.witness);
            }
        }
        Ok(())
    }

    /// The type of a family's witness. This gives up if it has a value and may not expand to it.
    pub(super) fn type_of_applied(
        &mut self,
        types: &mut Inference,
        witness: Ty,
        may_expand: bool,
    ) -> Option<Reduced>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfSome result (λ it. Has types.new.table (reduced_type it)) }
    {
        let (outer, family) = self.applied(types, witness)?;
        if family.has_type() {
            self.family_type(types, outer, family, witness, may_expand)
                .ok()
        } else {
            None
        }
    }

    /// What an impl or the outer bound says the type is, or else a projection.
    fn family_type(
        &mut self,
        types: &mut Inference,
        outer: TraitBound,
        family: Family<'_>,
        witness: Ty,
        may_expand: bool,
    ) -> Result<Reduced, Error>
        requires ready { IsReady self.old types.old }
        requires outer { IsBound (items_of self.old) types.old.table outer }
        requires family { IsFamily (items_of self.old) family }
        requires has { Has types.old.table witness }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. Has types.new.table (reduced_type it)) }
    {
        let whole = types.child(witness, 0);
        let value = match types.head(whole) {
            Head::Impl(id) if self.items().find(id).is_none() => {
                return Err(Error::Unsupported(Feature::PlainTypeFromFamily));
            }
            Head::Impl(id) => Some(self.type_in_hidden_impl(types, family.impl_in(id), witness)?),
            _ => type_in_bound(types, outer.ty, family, witness)?,
        };

        if value.is_some() && !may_expand {
            types.give_up();
        }
        match value {
            Some(ty) if may_expand => Ok(Reduced::Expanded(ty)),
            // With no goal, a body keeps the lifetimes that it wrote.
            None if matches!(types.head(whole), Head::Parameter(_)) => Ok(Reduced::Normal(
                types.make(Head::Part(FAMILY_TYPE), &[], &[witness]),
            )),
            _ => Ok(Reduced::Normal(self.part_of(types, witness, &[], FAMILY_TYPE))),
        }
    }

    fn type_in_hidden_impl(
        &self,
        types: &mut Inference,
        id: ItemId,
        witness: Ty,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let item = self.item(id)?;
        let mut arguments = Arguments::of(types, types.child(witness, 0));
        arguments.add_own(&Arguments::of(types, witness));
        Ok(arguments.apply(
            types,
            item.own_table(),
            item.family_type().ok_or(Error::Unavailable)?,
        ))
    }

    /// For an `Apply`: the outer witness's bound, and the family.
    fn applied(&self, types: &mut Inference, witness: Ty) -> Option<(TraitBound, Family<'a>)>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has {
            IfSome result (λ it.
              IsBound (items_of self.now) types.new.table it.0 × IsFamily (items_of self.now) it.1)
        }
    {
        let Head::Apply(index) = types.head(witness) else {
            return None;
        };
        let outer = self.trait_shown(types, types.child(witness, 0))?;
        Some((outer, self.items().family(outer.trait_id, index)?))
    }

    /// The witness of a generic associated type's bounds, if its `where` clauses plainly hold. The
    /// type's own witness is from the subject of a bound.
    pub(super) fn find_bounds(&self, types: &mut Inference, of_type: Ty) -> Result<Next<'a>, Error>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table of_type }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.now) types.new.table) }
    {
        let Some((outer, family)) = self.applied(types, of_type) else {
            return Ok(Step::Done(Ok(None)));
        };
        // Its bounds are resolved after its own trait's.
        if matches!(&self.open_trait, Some(open) if open.id == family.outer().id()) {
            return Ok(Step::Done(Ok(None)));
        }

        let first = out_of_binder(types, of_type, 0);
        let clauses = Clauses {
            outer,
            family: self
                .items()
                .bounds_family(family.id())
                .ok_or(Error::Unavailable)?,
            own: Arguments::of(types, first),
        };
        Ok(or_unmet(self.meet_next_clause(types, clauses)))
    }

    pub(super) fn after_clause(
        &self,
        types: &mut Inference,
        mut clauses: Clauses<'a>,
        found: Option<Fact>,
    ) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires clauses { AreClauses (items_of self.now) types.old.table clauses }
        requires found { IfSome found (IsFact (items_of self.now) types.old.table) }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        clauses.own.push(found?.witness);
        self.meet_next_clause(types, clauses)
    }

    fn meet_next_clause(&self, types: &mut Inference, clauses: Clauses<'a>) -> Option<Next<'a>>
        requires ready { IsReady self.now types.old }
        requires clauses { AreClauses (items_of self.now) types.old.table clauses }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsNext (items_of self.now) types.new.table) }
    {
        let family = clauses.family;
        if let Some(bound) = next_clause(self.items(), types, clauses.outer, family, &clauses.own) {
            return Some(Step::Call(
                Task::Any(Wanted::new(bound)),
                Frame::Clause(Box::new(clauses)),
            ));
        }

        let witness = clauses.own.make(types, Head::Apply(family.index()));
        let outer = self.bound_of(types, types.child(witness, 0));
        let bound = self.bound_of_apply(types, witness, outer, family.index())?;
        Some(met_by(Fact::new(bound, witness)))
    }

    // Declarations

    /// Whether a bound in scope has a generic associated type.
    pub(crate) fn may_name_family(&self, types: &Inference) -> bool
        requires { IsReady self.now types.now }
    {
        for fact in self.facts() {
            if self.has_family(fact.trait_id) {
                return true;
            }
        }
        false
    }

    /// In a trait or its supertraits.
    pub(super) fn has_family(&self, trait_id: ItemId) -> bool
        requires { HasTrait (items_of self.now) trait_id }
    {
        let mut walk = Supertraits::new(self.definitions, trait_id);
        while let Some(implied) = walk.next() {
            if self.items().present_trait(implied).has_family() {
                return true;
            }
        }
        false
    }

    /// The first family takes no witness of a bound, but its type may need the `T: 'static` that one implies.
    pub(crate) fn assume_static_subjects(
        &mut self,
        types: &mut Inference,
        clauses: &Bounds<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires clauses { HasSubjects types.old.table clauses.now }
        ensures { Declares self.old self.new types.old types.new }
    {
        let all = clauses.as_slice();
        for index in 0..all.len() {
            let (subject, bound) = all[index];
            self.assume_if_static(types, subject, bound)?;
        }
        Ok(())
    }

    fn assume_if_static(
        &mut self,
        types: &mut Inference,
        subject: Subject<'a>,
        bound: Bound<'a>,
    ) -> Outcome<()>
        requires ready { IsReady self.old types.old }
        requires subject { HasSubject types.old.table subject }
        ensures { Declares self.old self.new types.old types.new }
    {
        if !self.implies_static(bound)? {
            return Ok(());
        }
        let Some(ty) = self.subject_so_far(types, subject) else {
            return Ok(());
        };
        self.cover(types);
        self.outlives.push(Outlives::Type(ty, Lifetime::Static));
        Ok(())
    }

    fn implies_static(&mut self, bound: Bound<'a>) -> Outcome<bool>
        ensures { Stays self.old self.new }
    {
        if let Bound::Trait { path, .. } = bound
            && let Ok(item) = self.trait_named(path)
        {
            at(path.span(), self.definitions.check_finished(item.id()))?;
            let wanted = Outlives::Type(Ty::from_index(0), Lifetime::Static);
            return Ok(any_outlives(self.items(), vec![item.id()], Some(wanted)));
        }
        Ok(false)
    }

    /// For a derived impl. A field may have its traits only if `T` meets the type's bounds.
    /// It leaves out those that imply the trait `rival`.
    pub(crate) fn assume_bounds_of(
        &mut self,
        types: &mut Inference,
        item: &Item,
        rival: Option<base::ItemId>,
    )
        requires given { IsReady self.old types.old }
        requires names { HasItsTraits (items_of self.old) item.now }
        ensures { Declares self.old self.new types.old types.new }
    {
        let own = self.own_arguments(types);
        for index in 0..bounds_of(item).len() {
            // To show a bound that mentions the type could take the very impl.
            if let Some(declared) = self.items().other_bound(item, index)
                && !item.table().contains_at(declared.1, Head::Named(item.id()))
                && !matches!(rival, Some(id) if self.definitions().implies(declared.0, id))
            {
                self.assume_declared(types, &own, item.table(), declared);
            }
        }
    }

    /// Whether a member's own bound has a table, and mentions a parameter of its trait.
    pub(crate) fn has_own_bound_on_inherited(&self, types: &Inference) -> bool
        requires { IsReady self.now types.now }
    {
        for index in self.inherited..checked::to_u32(self.parameters.len()) {
            if let Some(fact) = self.fact_of_parameter(types, index)
                && !self.items().present_trait(fact.trait_id).is_marker()
                && mentions_first(types, fact.bound, self.inherited)
            {
                return true;
            }
        }
        false
    }

    /// What shows a bound, with each associated type as it says.
    pub(crate) fn exact_fact(&self, types: &mut Inference, bound: TraitBound) -> Option<Fact>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfSome result (IsFact (items_of self.now) types.new.table) }
    {
        let fact = self.find_fact(types, bound).ok()?;
        for &wanted in types.children(bound.ty) {
            if !has_same(types, types.children(fact.bound), wanted) {
                return None;
            }
        }
        if types.lifetimes(fact.bound) == types.lifetimes(bound.ty) {
            Some(fact)
        } else {
            None
        }
    }

    /// Whether these facts alone show a bound. `Drop` may be left unwritten, as it is in one dialect.
    pub(crate) fn follows_from(
        &self,
        types: &mut Inference,
        known: &[Fact],
        bound: TraitBound,
    ) -> Result<bool, Error>
        requires ready { IsReady self.now types.old }
        requires known { AreFacts (items_of self.now) types.old.table known.now }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures { Grows types.old.table types.new.table }
    {
        let subject = types.child(bound.ty, 0);
        for fact in self.facts_about(types, known, subject)?.as_slice() {
            if is_same_bound(types, fact.shown(), bound) {
                return Ok(true);
            }
        }
        Ok(self.items().lang(LangItem::Drop) == Some(bound.trait_id))
    }

    // Bindings

    /// Where a bound's `for<..>` may put its lifetimes.
    pub(super) fn check_binder(&self, types: &mut Inference, bound: Ty) -> Result<(), Error>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table bound }
        ensures { Adds (items_of self.now) types.old types.new }
    {
        if matches!(types.head(bound), Head::Bound { binds: 0, .. }) {
            return Ok(());
        }

        let (mut anywhere, mut decided) = (
            SmallVec::from_slice(types.lifetimes(bound)),
            SmallVec::from_slice(types.lifetimes(bound)),
        );
        for &argument in trait_arguments(types, bound) {
            add_bound_lifetimes(types, argument, 0, true, &mut anywhere);
            add_bound_lifetimes(types, argument, 0, false, &mut decided);
        }
        for &child in types.children(bound) {
            check_binding(
                types,
                &self.goals,
                child,
                anywhere.as_slice(),
                decided.as_slice(),
            )?;
        }
        Ok(())
    }

    /// In the trait or a supertrait.
    fn family_named(&self, trait_id: ItemId, name: &str) -> Result<Option<Family<'a>>, Error>
        requires { HasTrait (items_of self.now) trait_id }
        ensures { IfOk result (λ it. IfSome it (IsFamily (items_of self.now))) }
    {
        let mut walk = Supertraits::new(self.definitions, trait_id);
        while let Some(implied) = walk.next() {
            if let Some(index) = self.definitions.part_named(implied, name) {
                if let Some(family) = self.family(implied, index)? {
                    return Ok(Some(family));
                }
                walk.leave();
            } else if self.part_count(implied)? == 0 {
                walk.leave();
            }
        }
        Ok(None)
    }
}

pub(super) fn mentions_first(types: &Inference, ty: Ty, parameter_count: u32) -> bool
    requires { Has types.now.table ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if matches!(types.head(part), Head::Parameter(index) if index < parameter_count) {
            return true;
        }
        walk.enter(types.children(part));
    }
    false
}

pub(crate) fn has_same(types: &Inference, list: &[Ty], ty: Ty) -> bool
    requires list { HasAll types.now.table list.now }
    requires has { Has types.now.table ty }
{
    for &other in list {
        if are_identical(types, &[other], &[ty]) {
            return true;
        }
    }
    false
}

/// The bound of the first of a family's parameters that `own` lacks.
fn next_clause(
    items: &Items,
    types: &mut Inference,
    outer: TraitBound,
    family: Family<'_>,
    own: &Arguments,
) -> Option<TraitBound>
    requires outer { IsBound items.now types.old.table outer }
    requires family { IsFamily items.now family }
    requires own { HasAll types.old.table own.now.terms }
    requires names { HasItsTraits items.now family.item.now }
    ensures keeps { Adds items.now types.old types.new }
    ensures has { IfSome result (IsBound items.now types.new.table) }
{
    let declared = items.clause_bound(family, own.terms.len().checked_sub(1)?)?;
    let mut arguments = Arguments::of_trait(types, outer.ty, *own.terms.as_slice().first()?);
    arguments.add_own(own);
    Some(arguments.apply_bound(types, family.item().table(), declared))
}

fn type_in_bound(
    types: &mut Inference,
    bound: Ty,
    family: Family<'_>,
    witness: Ty,
) -> Result<Option<Ty>, Error>
    requires { HasBoth types.old.table bound witness }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { IfOk result (HasAny types.new.table) }
{
    let lifetimes = SmallVec::from_slice(types.lifetimes(witness));
    for position in 0..types.children(bound).len() {
        let binding = types.child(bound, position);
        if types.head(binding) != Head::Binding(family.index()) {
            continue;
        }
        return if may_be_at(types.lifetimes(binding), lifetimes.as_slice()) {
            let given = values_of_binder(types.lifetimes(binding), lifetimes.as_slice());
            let value = types.child(binding, 0);
            Ok(Some(Rebinding::Remove(&given).apply(types, value, 0)))
        } else {
            Err(Error::BoundAtOtherLifetime)
        };
    }
    Ok(None)
}

/// What each lifetime of a bound's `for<..>` is, where its binding is taken at `wanted`.
fn values_of_binder(of_binding: &[Lifetime], wanted: &[Lifetime]) -> Vec<Lifetime> {
    let mut values = Vec::new();
    for (&own, &other) in of_binding.iter().zip(wanted) {
        if let Lifetime::HigherRanked { depth: 0, index } = own {
            values.resize(values.len().max(index as usize + 1), Lifetime::Inferred);
            if let Some(value) = values.get_mut(index as usize) {
                *value = other;
            }
        }
    }
    values
}

/// `of_binding` is inside its bound, and `wanted` outside.
fn may_be_at(of_binding: &[Lifetime], wanted: &[Lifetime]) -> bool {
    for (&own, &other) in of_binding.iter().zip(wanted) {
        let is_general = matches!(own, Lifetime::HigherRanked { depth: 0, .. });
        if !is_general && own != other.under(1) && !matches!(other, Lifetime::InferredTogether(_)) {
            return false;
        }
    }
    true
}

/// Whether two of a bound's bindings are of one associated type, at the same types.
pub(super) fn are_rivals(types: &Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth types.now.table a b }
{
    let (mut left, mut right) = (a, b);
    while types.head(left) == types.head(right)
        && let ([first, these @ ..], [second, those @ ..]) = (
            types.children(left),
            types.children(right),
        )
    {
        if !matches!(types.head(*first), Head::Binding(_)) {
            return are_all_same(types, these, those);
        }
        left = *first;
        right = *second;
    }
    false
}

/// A generic binding is either for all lifetimes, or has none of the `for<..>`. Any other's value has
/// only those that the trait's arguments decide.
fn check_binding(
    types: &Inference,
    goals: &[Goal],
    outermost: Ty,
    in_trait: &[Lifetime],
    decided: &[Lifetime],
) -> Result<(), Error>
    requires { Has types.now.table outermost }
{
    let binding = innermost_binding(types, outermost);
    let (Head::Binding(_), [value, arguments @ ..]) = (types.head(binding), types.children(binding))
    else {
        return Ok(());
    };

    let (mut own, mut used) = (SmallVec::new(), SmallVec::new());
    for &lifetime in types.lifetimes(binding) {
        if matches!(lifetime, Lifetime::HigherRanked { depth: 0, .. })
            && !own.as_slice().contains(&lifetime)
        {
            own.push(lifetime);
        }
    }
    for &argument in arguments {
        add_bound_lifetimes(types, argument, 0, true, &mut used);
    }
    let partly = Error::Unsupported(Feature::PartlyGeneralBinding);
    if !used.is_empty() || (!own.is_empty() && own.len() < types.lifetimes(binding).len()) {
        return Err(partly);
    }

    used.extend_from_slice(own.as_slice());
    add_needed_lifetimes(types, goals, *value, &mut used);
    for lifetime in used.as_slice() {
        if in_trait.contains(lifetime) && types.is_generic_binding(binding) {
            return Err(partly);
        } else if !decided.contains(lifetime) && !own.as_slice().contains(lifetime) {
            return Err(Error::LifetimeOnlyInResult);
        }
    }
    Ok(())
}

/// Follows a binding's value for as long as that is another binding.
fn innermost_binding(types: &Inference, outermost: Ty) -> Ty
    requires { Has types.now.table outermost }
    ensures { Has types.now.table result }
{
    let mut binding = outermost;
    while let (Head::Binding(_), &[value, ..]) = (types.head(binding), types.children(binding))
        && matches!(types.head(value), Head::Binding(_))
    {
        binding = value;
    }
    binding
}
