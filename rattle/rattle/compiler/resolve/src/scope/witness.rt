// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Witnesses and associated types in written types.
//!
//! The trait solver needs every header, so a header can't use it. This finds a witness among the
//! bounds in scope and the impls, and knows only some of the built-in rules.

ghost { from Rattle.resolve.specs.Scopes use Continues, Declares, IsOver, IsReady, items_of };
ghost {
  from Rattle.resolve.specs.Terms use Adds, AreFacts, HasTrait, IsBound, IsFact, reduced_type
};
ghost { from Rattle.types.specs.Closure.Closed use KnowsNode };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasBoth, HasGoal };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::error::Outcome;
use crate::scope::projection::opened_at;
use crate::scope::{Elision, Fact, Scope};
use crate::terms::{TraitBound, are_all_same, trait_arguments};
use base::{ItemId, SmallVec, Span, checked};
use types::proved::Inference;
use types::{Goal, Head, Lifetime, Part, Ty, UnknownKind};
use walk::{Postorder, Preorder, Step};

/// Once normalizing has made so many types, a projection that needs a second impl stays as it is.
/// The number is fixed, since a header mustn't vary with the search depth.
const MAX_TYPES_BEFORE_SEARCH: u32 = 1024;

/// What normalizing replaces a type by.
#[derive(Clone, Copy)]
pub(crate) enum Reduced {
    Normal(Ty),
    /// The value of a generic associated type, which has yet to be normalized.
    Expanded(Ty),
}

/// Where a part is, while a type is normalized.
#[derive(Clone, Copy)]
struct Place {
    /// How many associated types around it were replaced by their values, at a cost in depth.
    expansions: u32,
    /// Expanding a witness with a lower index than this costs no depth. It is older than the last one.
    first_new: u32,
    /// A witness with a lower index than this can't wait.
    first_to_wait: u32,
    /// Whether an associated type is taken from it.
    is_projected: bool,
}

impl Place {
    /// What waits may need a second try, which would repeat a body's goals. So in a body only witnesses
    /// that this walk has made, which are normal, can wait.
    fn new(expansions: u32, first_new: u32, is_body: bool) -> Place {
        Place {
            expansions,
            first_new,
            first_to_wait: if is_body { first_new } else { 0 },
            is_projected: false,
        }
    }

    /// Such a witness usually disappears with its projection, so normalizing it waits.
    fn waits(self, types: &Inference, part: Ty) -> bool
        requires { Has types.now.table part }
    {
        types.children(part).is_empty()
            || (self.is_projected
                && part.index() >= self.first_to_wait
                && part.index() < self.first_new
                && matches!(types.head(part), Head::Impl(_)))
    }

    fn inside(self, head: Head) -> Place {
        let is_projected = match head {
            Head::Part(_) => true,
            Head::Apply(_) => self.is_projected,
            _ => false,
        };
        Place {
            is_projected,
            ..self
        }
    }

    /// The place of the value that `witness` gives.
    fn of_value(self, types: &Inference, witness: Ty) -> Place
        requires { Has types.now.table witness }
    {
        let whole = match types.head(witness) {
            Head::Apply(_) => types.child(witness, 0),
            _ => witness,
        };
        let cost = u32::from(whole.index() >= self.first_new);
        Place {
            expansions: self.expansions.saturating_add(cost),
            first_new: whole.index(),
            is_projected: false,
            ..self
        }
    }

    /// Whether this witness or an argument of it may have yet to be normalized.
    fn has_waited(self, types: &Inference, witness: Ty) -> bool
        requires { Has types.now.table witness }
    {
        self.first_to_wait == 0
            && self.first_new > 0
            && match types.head(witness) {
                Head::Impl(_) => !types.children(witness).is_empty(),
                Head::Apply(_) => has_arguments(types, types.children(witness)),
                _ => false,
            }
    }
}

fn may_copy(types: &Inference, last: u32) -> bool {
    if types.count() >= last {
        types.give_up();
    }
    !types.has_given_up()
}

/// Whether any is a witness with arguments.
fn has_arguments(types: &Inference, list: &[Ty]) -> bool
    requires { HasAll types.now.table list.now }
{
    for &ty in list {
        if matches!(types.head(ty), Head::Impl(_) | Head::Apply(_)) {
            return true;
        }
    }
    false
}

impl<'a> Scope<'a> {
    pub(crate) fn require(
        &mut self,
        types: &mut Inference,
        bound: TraitBound,
    ) -> Result<Fact, Error>
        requires ready { IsReady self.old types.old }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsFact (items_of self.old) types.new.table) }
    {
        if self.assumes_needs && self.can_assume(types, bound.ty) {
            return self.assume_needed(types, bound);
        } else if !self.is_body {
            return self.find_fact(types, bound);
        }

        let witness = types.fresh(UnknownKind::Any);
        self.push_goal(
            types,
            Goal::Holds {
                bound: bound.ty,
                witness,
            },
        );
        Ok(Fact::new(bound, witness))
    }

    fn can_assume(&self, types: &Inference, bound: Ty) -> bool
        requires { Has types.now.table bound }
    {
        is_generic(types, bound)
            && (self.binders.is_empty() || !types.any_has_bound_lifetime(&[bound]))
    }

    /// An alias leaves the choice of an impl to each of its uses.
    fn assume_needed(&mut self, types: &mut Inference, bound: TraitBound) -> Result<Fact, Error>
        requires ready { IsReady self.old types.old }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (IsFact (items_of self.old) types.new.table) }
    {
        match self.find_fact(types, bound) {
            Ok(fact) if matches!(types.head(fact.witness), Head::Parameter(_) | Head::Part(_)) => {
                return Ok(fact);
            }
            Err(error) if error != Error::UnmetBound => return Err(error),
            _ => {}
        }

        let witness = self.add_witness(types, bound);
        let fact = Fact::new(bound, witness);
        self.push_fact(types, fact);
        Ok(fact)
    }

    /// A header's goals aren't solved. Their witnesses go in its table, for a later check.
    pub(super) fn push_goal(&mut self, types: &Inference, goal: Goal)
        requires ready { IsReady self.old types.now }
        requires goal { HasGoal types.now.table goal }
        ensures { IsOver (items_of self.old) self.new types.now }
    {
        self.cover(types);
        self.goals.push(goal);
    }

    /// Resolves a type that mustn't hold an item which isn't defined yet. If that fails it leaves no
    /// goal, so it can be tried again.
    pub(crate) fn ty_without(
        &mut self,
        types: &mut Inference,
        span: Span,
        written: syntax::Type<'a>,
        undefined: Head,
    ) -> Outcome<Ty>
        requires { IsReady self.old types.old }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        let earlier = self.goals.to_vec();
        self.recover(Elision::Forbidden);
        let error = match self.ty(types, written) {
            Ok(ty) if types.contains(ty, undefined) => (span, Error::Unavailable),
            Ok(ty) => return Ok(ty),
            Err(error) => error,
        };
        self.cover(types);
        self.goals = earlier;
        Err(error)
    }

    pub(crate) fn normalize_bound(&mut self, types: &mut Inference, bound: TraitBound) -> TraitBound
        requires ready { IsReady self.old types.old }
        requires bound { IsBound (items_of self.old) types.old.table bound }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IsBound (items_of self.old) types.new.table result }
    {
        bound.like(self.normalize(types, bound.ty))
    }

    /// The fact and the part that `ty::name` is, by an impl's own trait for its `Self`, and otherwise
    /// by the bounds on `ty`.
    pub(crate) fn associated_type(
        &mut self,
        types: &mut Inference,
        ty: Ty,
        is_of_impl: bool,
        name: &str,
    ) -> Result<(Fact, u32), Error>
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table ty }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. IsFact (items_of self.old) types.new.table it.0) }
    {
        let facts = self.facts_toward(
            types,
            self.facts_where(types, is_of_impl).as_slice(),
            ty,
            Some(name),
        )?;
        self.associated_type_among(types, facts.as_slice(), name)
    }

    /// Those whose witness is an impl, or else the others.
    pub(super) fn facts_where(&self, types: &Inference, is_of_impl: bool) -> SmallVec<Fact>
        requires { IsReady self.now types.now }
        ensures { AreFacts (items_of self.now) types.now.table result }
    {
        let mut known = SmallVec::new();
        for &fact in self.facts() {
            if matches!(types.head(fact.witness), Head::Impl(_)) == is_of_impl {
                known.push(fact);
            }
        }
        known
    }

    /// `<T as Trait>::name`
    pub(crate) fn associated_type_among(
        &mut self,
        types: &mut Inference,
        facts: &[Fact],
        name: &str,
    ) -> Result<(Fact, u32), Error>
        requires ready { IsReady self.old types.old }
        requires facts { AreFacts (items_of self.old) types.old.table facts.now }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (λ it. IsFact (items_of self.old) types.new.table it.0) }
    {
        let mut found: Option<(usize, u32)> = None;
        for position in 0..facts.len() {
            let fact = &facts[position];
            let Some(index) = self.definitions.part_named(fact.trait_id, name) else {
                continue;
            };
            if let Some((first, _)) = found {
                if !is_same_bound(types, facts[first].shown(), fact.shown()) {
                    return Err(Error::AmbiguousName);
                }
                // Of two routes to one trait, the first that fixes the type wins.
                if !fixed_parts(types, facts[first].bound, index).is_empty()
                    || fixed_parts(types, fact.bound, index).is_empty()
                {
                    continue;
                }
            }
            found = Some((position, index));
        }

        let Some((position, index)) = found else {
            return Err(Error::UnknownAssociatedType);
        };
        Ok((facts[position], index))
    }

    /// Replaces each associated type whose value is known, as after expanding an alias.
    pub(crate) fn normalize(&mut self, types: &mut Inference, ty: Ty) -> Ty
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table ty }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        if types.children(ty).is_empty() {
            return ty;
        }
        self.normalize_after(types, ty, 0)
    }

    /// Whether a header's type is within the size limit, apart from the witnesses that wait.
    pub(super) fn is_small_to_normalize(&self, types: &Inference, ty: Ty) -> bool
        requires { Has types.now.table ty }
    {
        if self.is_body {
            return false;
        }

        let mut left = self.items().limits().max_type_size().saturating_sub(1) as usize;
        let mut walk = Preorder::new((ty, Place::new(0, types.count(), false)));
        while let Some((part, place)) = walk.next() {
            if place.waits(types, part) {
                continue;
            }
            let Some(fewer) = left.checked_sub(types.children(part).len()) else {
                return false;
            };
            left = fewer;
            walk.enter_with(types.children(part), place.inside(types.head(part)));
        }
        true
    }

    /// For a type inside `expansions` associated types that were replaced by their values.
    pub(super) fn normalize_after(&mut self, types: &mut Inference, ty: Ty, expansions: u32) -> Ty
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table ty }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        let (outermost, last) = self.start_normalizing(types, expansions);
        let mut walk = Postorder::new((ty, (types.head(ty), outermost)));
        loop {
            match walk.step() {
                Step::Enter((part, (_, place))) if place.waits(types, part) => walk.finish(part),
                Step::Enter((part, (_, place))) => {
                    let (head, children) = types.node(part);
                    walk.open_with((part, (head, place)), children, (head, place.inside(head)));
                }
                Step::Leave((part, (head, mut place))) => {
                    match self.normalize_head(types, part, head, walk.results(), &mut place, last) {
                        Reduced::Normal(normal) => walk.finish(normal),
                        Reduced::Expanded(value) => walk.redo((value, (head, place))),
                    }
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// Also gives the count of types at which to give up.
    fn start_normalizing(&self, types: &Inference, expansions: u32) -> (Place, u32) {
        let (count, most) = (types.count(), self.items().limits().max_goal_types());
        (
            Place::new(expansions, count, self.is_body),
            count.saturating_add(most),
        )
    }

    /// `inner` has the normal forms of the type's children. `place` becomes that of the result.
    /// It gives up once there are `last` types.
    fn normalize_head(
        &mut self,
        types: &mut Inference,
        ty: Ty,
        head: Head,
        inner: &[Ty],
        place: &mut Place,
        last: u32,
    ) -> Reduced
        requires ready { IsReady self.old types.old }

        requires has { Has types.old.table ty }
        requires inner { HasAll types.old.table inner.now }
        ensures declares { Declares self.old self.new types.old types.new }
        ensures keeps {
            KnowsNode (items_of self.old) head (length inner.now)
            → Adds (items_of self.old) types.old types.new
        }
        ensures has { Has types.new.table (reduced_type result) }
    {
        let (Head::Part(index), Some(&witness)) = (head, inner.first()) else {
            return Reduced::Normal(types.with_children(ty, head, inner));
        };

        // Each value may double the type, or be defined by itself.
        let may_expand = place.expansions < self.items().limits().search_depth()
            && types.count() < last;
        let taken = SmallVec::from_slice(types.lifetimes(ty));
        let first = last.saturating_sub(self.items().limits().max_goal_types());
        let may_search = types.count().saturating_sub(first) < MAX_TYPES_BEFORE_SEARCH;
        match self.expand(
            types,
            witness,
            taken.as_slice(),
            index,
            may_expand,
            may_search,
        ) {
            Reduced::Normal(_) if place.has_waited(types, witness) && may_copy(types, last) => {
                place.first_new = 0;
                Reduced::Expanded(ty)
            }
            Reduced::Normal(part) => Reduced::Normal(part),
            Reduced::Expanded(value) => {
                *place = place.of_value(types, witness);
                Reduced::Expanded(value)
            }
        }
    }

    fn expand(
        &mut self,
        types: &mut Inference,
        witness: Ty,
        taken: &[Lifetime],
        index: u32,
        may_expand: bool,
        may_search: bool,
    ) -> Reduced
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table (reduced_type result) }
    {
        if let Some(value) = self.type_of_applied(types, witness, may_expand) {
            return value;
        }
        let part = self.normal_part(types, witness, taken, index);
        if !self.is_from_other_header(types, witness, part) {
            if !may_search {
                return Reduced::Normal(part);
            }
            return Reduced::Normal(self.impl_for_bound(types, witness, index).unwrap_or(part));
        }
        if may_expand {
            return Reduced::Expanded(part);
        }
        types.give_up();
        Reduced::Normal(part)
    }

    /// The impl that another has for a supertrait or a type's bound, which gives its types values.
    fn impl_for_bound(&self, types: &mut Inference, witness: Ty, index: u32) -> Option<Ty>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { HasAny types.new.table result }
    {
        if self.is_body
            || !matches!(types.head(witness), Head::Impl(_))
            || self.assumed_bound(types, witness).is_some()
        {
            return None;
        }
        let whole = Fact::new(self.bound_of(types, witness)?, witness);

        // Under a `for<..>` the impl's types vary with a lifetime that has no name here.
        let part = self.part_fact(types, whole, index)?;
        if !matches!(types.head(part.bound), Head::Bound { binds: 0, .. }) {
            return None;
        }
        let reduced = self
            .search(types, self.reducing(part.shown()))
            .ok()?
            .unwrap_or(part);
        let by_impl = self.part_impl(types, whole, index, reduced.shown())?;
        Some(self.search(types, by_impl).ok()??.witness)
    }

    fn normal_part(
        &mut self,
        types: &mut Inference,
        witness: Ty,
        taken: &[Lifetime],
        index: u32,
    ) -> Ty
        requires ready { IsReady self.old types.old }
        requires has { Has types.old.table witness }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        if taken.is_empty()
            && let Some(value) = self.value_in_impl(types, witness, index)
        {
            return value;
        }
        match self.bound_of(types, witness) {
            Some(bound) if self.is_type_part(bound.trait_id, index) => {
                let fact = Fact::new(opened_at(self.items(), types, bound, taken), witness);
                self.project_at(types, fact, taken, index)
            }
            Some(bound) if let Some(fixed) = fixed_witness(types, bound.ty, index) => fixed,
            _ => self.part_of(types, witness, taken, index),
        }
    }

    /// Replaces each supertrait's witness that is taken from an impl by that supertrait's own impl.
    pub(crate) fn with_supertrait_impls(&self, types: &mut Inference, ty: Ty) -> Ty
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table ty }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { Has types.new.table result }
    {
        let mut walk = Postorder::new(ty);
        loop {
            match walk.step() {
                Step::Enter(part) => walk.open(part, types.children(part)),
                Step::Leave(part) => walk.finish(self.with_own_impl(types, part, walk.results())),
                Step::Done => return walk.result(),
            }
        }
    }

    /// `inner` replaces the type's children.
    fn with_own_impl(&self, types: &mut Inference, ty: Ty, inner: &[Ty]) -> Ty
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table ty }
        requires inner { HasAll types.old.table inner.now }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { Has types.new.table result }
    {
        if let (Head::Part(index), &[witness]) = (types.head(ty), inner)
            && matches!(types.head(witness), Head::Impl(_))
            && let Some(bound) = self.bound_of(types, witness)
            && let Some(part) = self.part_fact(types, Fact::new(bound, witness), index)
            && let Some(by_impl) = self.part_impl(
                types,
                Fact::new(bound, witness),
                index,
                part.shown(),
            )
            && let Ok(Some(found)) = self.search(types, by_impl)
        {
            return found.witness;
        }
        types.with_children(ty, types.head(ty), inner)
    }

    /// A type that an impl or a trait's bound gives is normal in that header, and may not be at its
    /// arguments.
    pub(super) fn normal_projection(&mut self, types: &mut Inference, fact: Fact, index: u32) -> Ty
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        let ty = self.project(types, fact, index);
        if self.is_from_other_header(types, fact.witness, ty) {
            self.normalize_after(types, ty, 1)
        } else {
            ty
        }
    }

    /// Whether `ty` is a value that this impl or trait's bound gives. A body leaves that to the solver.
    fn is_from_other_header(&self, types: &Inference, witness: Ty, ty: Ty) -> bool
        requires { Has types.now.table witness × Has types.now.table ty }
    {
        // A projection that `part_of` has just made isn't.
        let is_newest = ty.index().checked_add(1) == Some(types.count());
        !self.is_body
            && matches!(types.head(witness), Head::Impl(_) | Head::Part(_))
            && !(is_newest && types.children(ty) == &[witness])
    }

    pub(crate) fn is_type_part(&self, trait_id: ItemId, index: u32) -> bool
        requires { HasTrait (items_of self.now) trait_id }
    {
        matches!(
            self.items()
                .present_trait(trait_id)
                .parts()
                .get(index as usize),
            Some(Part::Type(_))
        )
    }

    /// Inside a trait, the bounds on its parameters are parts of its own witness.
    pub(crate) fn assume_conditions(&mut self, types: &mut Inference, item: &types::Item)
        requires ready { IsReady self.old types.old }
        requires is_trait { HasTrait (items_of self.old) item.now.path.id }
        ensures { Continues self.old self.new types.old types.new }
    {
        let own = self.own_fact(types, item);
        self.assume_conditions_of(types, own);
    }

    /// A trait's witness for itself comes right after its other parameters.
    fn own_fact(&self, types: &mut Inference, item: &types::Item) -> Fact
        requires { HasTrait (items_of self.now) item.now.path.id }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IsFact (items_of self.now) types.new.table result }
    {
        let (trait_id, count) = (item.id(), item.generics().written_count());
        let own = super::identity(
            types,
            item.generics().lifetimes().len(),
            item.generics().levels().len(),
            count,
        );
        let ty = own.make_counted(
            self.items(),
            types,
            Head::Bound {
                trait_id,
                binds: 0,
                has_self: true,
            },
        );
        Fact::new(
            TraitBound { trait_id, ty },
            types.leaf(Head::Parameter(checked::to_u32(count))),
        )
    }

    fn assume_conditions_of(&mut self, types: &mut Inference, own: Fact)
        requires ready { IsReady self.old types.old }
        requires own { IsFact (items_of self.old) types.old.table own }
        ensures { Continues self.old self.new types.old types.new }
    {
        let (items, trait_id) = (self.items(), own.trait_id);
        for index in 0..checked::to_u32(items.present_trait(trait_id).parts().len()) {
            let Some(is_condition) = traits::is_condition(items, trait_id, index) else {
                return types.note_flaw();
            };
            if is_condition
                && let Some(fact) = self.part_fact(types, own, index)
            {
                self.push_fact(types, fact);
            }
        }
    }

    pub(super) fn part_count(&self, trait_id: ItemId) -> Result<u32, Error>
        requires { HasTrait (items_of self.now) trait_id }
    {
        match &self.open_trait {
            Some(open) if open.id == trait_id => Ok(0),
            _ => Ok(checked::to_u32(self.definitions.finished_trait(trait_id)?.parts().len())),
        }
    }
}

/// Whether a parameter is among a bound's arguments.
pub(super) fn is_generic(types: &Inference, bound: Ty) -> bool
    requires { Has types.now.table bound }
{
    for &argument in trait_arguments(types, bound) {
        if super::family::mentions_first(types, argument, u32::MAX) {
            return true;
        }
    }
    false
}

/// A projection keeps only its witness, so an assumption has to be at the written lifetimes.
pub(super) fn has_lifetimes_of(types: &Inference, assumed: Ty, wanted: Ty) -> bool
    requires { HasBoth types.now.table assumed wanted }
{
    if !covers(types.lifetimes(assumed), types.lifetimes(wanted)) {
        return false;
    }

    let mut walk = Preorder::empty();
    walk.enter_pairs(types.children(assumed), types.children(wanted));
    while let Some((given, asked)) = walk.next() {
        if matches!(types.head(given), Head::Binding(_) | Head::Impl(_)) {
            continue;
        }
        if !covers(types.lifetimes(given), types.lifetimes(asked)) {
            return false;
        }
        walk.enter_pairs(types.children(given), types.children(asked));
    }
    true
}

fn covers(assumed: &[Lifetime], written: &[Lifetime]) -> bool {
    for position in 0..assumed.len() {
        let is_any = matches!(
            assumed[position],
            Lifetime::HigherRanked { .. } | Lifetime::Inferred
        );
        if !is_any && written.get(position).copied() != Some(assumed[position]) {
            return false;
        }
    }
    true
}

/// For a part that is a witness: the one that a bound fixes it to, if any.
pub(super) fn fixed_witness(types: &Inference, bound: Ty, index: u32) -> Option<Ty>
    requires { Has types.now.table bound }
    ensures { HasAny types.now.table result }
{
    for &value in fixed_parts(types, bound, index).as_slice() {
        if !matches!(types.head(value), Head::Binding(_)) {
            return Some(value);
        }
    }
    None
}

pub(super) fn is_same_bound(types: &Inference, a: TraitBound, b: TraitBound) -> bool
    requires a { Has types.now.table a.ty }
    requires b { Has types.now.table b.ty }
{
    a.trait_id == b.trait_id
        && are_all_same(
            types,
            trait_arguments(types, a.ty),
            trait_arguments(types, b.ty),
        )
}

/// What a bound says of a part: its value, or for a supertrait what is fixed in that.
pub(crate) fn fixed_parts(types: &Inference, bound: Ty, index: u32) -> SmallVec<Ty>
    requires { Has types.now.table bound }
    ensures { HasAll types.now.table result }
{
    let mut fixed = SmallVec::new();
    for &part in types.children(bound) {
        if types.head(part) == Head::Binding(index) {
            fixed.extend_from_slice(types.children(part));
        }
    }
    fixed
}
