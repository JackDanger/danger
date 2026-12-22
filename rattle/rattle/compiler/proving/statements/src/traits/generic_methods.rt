// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's generic methods. A bound has one at any arguments that meet the method's own bounds.
//!
//! The logic can quantify over those bounds' ghost members there, if they are data and laws. It also
//! quantifies over when their methods end or panic, so an impl may mark the method as it would any function.

use crate::callable::{Constraint, constraints_from};
use crate::clauses::{all_clauses, reads};
use crate::names::{Named, list, logic, quote_id, quote_index};
use crate::scope::{Arguments, Region, Scope, Sort, Value, is_own_slot};
use crate::stating::Written;
use crate::terms::{Taken, Terms};
use crate::{Error, Feature, Summaries, Summary};
use antt::Term;
use base::Name;
use types::{FunctionRef, GhostMembers, Head, ItemRef, LangItem, OwnerRef, ParameterRef, TraitRef};

pub fn is_generic_method(method: FunctionRef<'_>) -> bool {
    let generics = method.item().generics();
    generics.parameters().len() > generics.inherited() as usize
}

/// The generic methods that an impl may mark as total or as never panicking. Each has two members.
pub fn markable_methods<'a>(of: TraitRef<'a>) -> Vec<FunctionRef<'a>> {
    let mut markable = Vec::new();
    for method in of.methods() {
        if is_generic_method(method) && !of.get().is_unsafe() {
            markable.push(method);
        }
    }
    markable
}

/// Those that a mark on a caller counts: all but the ones whose default body has no mark.
pub fn counted_methods<'a>(summaries: &Summaries, of: TraitRef<'a>) -> Vec<FunctionRef<'a>> {
    let mut counted = Vec::new();
    for method in markable_methods(of) {
        if !method.get().has_body()
            || matches!(summaries.find(method.id()), Some(it) if it.never_panics)
        {
            counted.push(method);
        }
    }
    counted
}

pub fn is_counted(summaries: &Summaries, method: FunctionRef<'_>) -> bool {
    matches!(method.owner(), OwnerRef::Trait(of, _) if crate::is_among(&counted_methods(summaries, of), method))
}

fn is_markable(method: FunctionRef<'_>) -> bool {
    matches!(method.owner(), OwnerRef::Trait(of, _) if markable_methods(of).iter().any(|it| it.id() == method.id()))
}

/// Adds their members, with this value.
pub(crate) fn add_marks(fields: &mut Named, of: TraitRef<'_>, value: &str) {
    for method in &markable_methods(of) {
        for keyword in ["total_if", "allows"] {
            fields.push(&format!("{}-{keyword}", method.item().name()), logic(value));
        }
    }
}

/// Whether a generic method may have a bound on this trait, as far as its header shows.
pub(crate) fn can_be_picked(of: TraitRef<'_>) -> bool {
    (has_picked_ghosts(of) || of.ghosts() != GhostMembers::SomeLackDefaults)
        && !of.get().is_marker()
        && !of.get().has_family()
}

/// For each constraint of a trait's method, whether it doesn't get that from its trait.
pub fn own_constraints<'a>(
    summaries: &Summaries,
    method: FunctionRef<'a>,
    owner: TraitRef<'a>,
) -> Result<Vec<bool>, Error> {
    let (item, mut are_own) = (method.item(), Vec::new());
    let mut terms = Terms::new(item)?;
    terms.unassumed = crate::unassumed_in(summaries, method);
    let all = constraints_from(&mut terms, 0, 0)?;

    let (slots, first_bound) = (
        terms.scope.slots().len(),
        Scope::new(owner.item())?.assumed().len(),
    );
    let first = all
        .iter()
        .filter(|it| !matches!(it, Constraint::TypeLives(..)))
        .count()
        .saturating_sub(constraints_from(&mut terms, slots, first_bound)?.len());
    for (position, constraint) in all.iter().enumerate() {
        are_own.push(match constraint {
            Constraint::LastsTheCall(slot) | Constraint::Fits(slot, ..) => {
                is_own_slot(item, slot)
            }
            Constraint::TypeLives(it, _) => is_own_slot(item, &it.slot),
            _ => position >= first,
        });
    }
    Ok(are_own)
}

/// Refuses a trait's generic method, or an impl of one, that a bound couldn't have.
pub(crate) fn check_generic_method<'a>(
    written: &Written<'a>,
    method: FunctionRef<'a>,
    summary: &Summary,
    terms: &mut Terms<'a>,
) -> Result<(), Error> {
    let may_be_marked = match method.owner() {
        OwnerRef::Impl(owner) if let Some(of) = owner.trait_of() => markable_methods(of)
            .iter()
            .any(|it| it.item().name() == method.item().name()),
        _ => is_markable(method),
    };
    if method.get().has_body()
        && (summary.never_panics && !may_be_marked || summary.has_guarantees)
    {
        return Err(Error::TotalGenericMethod);
    }

    let OwnerRef::Trait(owner, _) = method.owner() else {
        return Ok(());
    };
    if summary.has_starred || summary.has_guarantees {
        return Err(Error::Unsupported(Feature::GenericMethod));
    }

    for slot in terms.scope.slots() {
        if slot.sort == Sort::ByLifetimes && is_own_slot(method.item(), slot) {
            return Err(Error::Unsupported(Feature::BoundOfGenericMember));
        }
    }

    let first = Scope::new(owner.item())?.assumed().len();
    for witness in terms.scope.assumed().into_iter().skip(first) {
        let (of, _) = terms.scope.bound_of(&witness)?;
        if of.get().is_marker() && can_promise_nothing(written.summaries, of)? {
            continue;
        }
        let keeps_defaults = of.ghosts() == GhostMembers::Absent || has_built_in_ghosts(of);
        if !can_be_picked(of)
            || !has_plain_methods(written.summaries, of)?
            || !keeps_defaults && !has_picked_ghosts(of)
        {
            return Err(Error::Unsupported(Feature::BoundOfGenericMember));
        }
        if keeps_defaults && is_in_a_clause(written, &terms.bound_name(&witness)?) {
            return Err(Error::MembersOfOwnBound);
        }
    }
    Ok(())
}

/// Whether whoever calls a generic method picks the ghost members of its bound on this trait.
pub fn has_picked_ghosts(of: TraitRef<'_>) -> bool {
    let declared = of.get();
    of.ghosts() != GhostMembers::Absent
        && !declared.is_marker()
        && !declared.is_unsafe()
        && !has_built_in_ghosts(of)
}

fn has_built_in_ghosts(of: TraitRef<'_>) -> bool {
    matches!(
        of.item().lang(),
        Some(
            LangItem::Drop
                | LangItem::Fn
                | LangItem::FnMut
                | LangItem::FnOnce
                | LangItem::DynFnOnce
        )
    )
}

fn is_in_a_clause(written: &Written<'_>, members: &str) -> bool {
    for clause in &all_clauses(written.syntax) {
        if reads(clause.text().as_str(), members) {
            return true;
        }
    }
    false
}

/// Whether every impl of a trait also has its methods at the members that promise nothing.
pub(crate) fn can_promise_nothing(summaries: &Summaries, of: TraitRef<'_>) -> Result<bool, Error> {
    if of.get().is_marker() {
        return Ok(of.item().lang() != Some(LangItem::DynDrop));
    }

    Ok(
        (of.ghosts() == GhostMembers::Absent || has_built_in_ghosts(of))
            && has_plain_methods(summaries, of)?
            && !of.methods().iter().any(|method| is_generic_method(*method))
            && !of.get().has_family(),
    )
}

/// Whether none of a trait's methods has a starred clause or a `spec`.
pub(crate) fn has_plain_methods(summaries: &Summaries, of: TraitRef<'_>) -> Result<bool, Error> {
    for id in of.get().methods() {
        let summary = summaries.required(*id)?;
        if summary.has_starred || summary.has_guarantees {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Leaves out those of the member's trait or impl.
pub(crate) fn own_arguments<'a>(member: ItemRef<'a>, at: &Arguments<'a>) -> Arguments<'a> {
    let mut own = Arguments::none();
    for value in at
        .values
        .iter()
        .skip(member.generics().inherited() as usize)
    {
        own.values.push(value.clone());
    }
    own
}

/// Only those of an impl or a trait, of its member's.
pub(crate) fn inherited_arguments<'a>(owner: ItemRef<'a>, at: &Arguments<'a>) -> Arguments<'a> {
    let (generics, mut inherited) = (owner.generics(), at.clone());
    inherited.regions.truncate(generics.lifetimes().len());
    inherited.levels.truncate(generics.levels().len());
    inherited.values.truncate(generics.parameters().len());
    inherited
}

impl<'a> Terms<'a> {
    /// The trait's generic method that has this among its own bounds.
    pub(crate) fn method_bounded_by(
        &mut self,
        witness: &Value<'a>,
    ) -> Result<Option<FunctionRef<'a>>, Error> {
        let (item, first) = match self.picked.last() {
            Some(picked) => (picked.member, picked.first_parameter),
            None => {
                let outer = crate::scope::implicit::enclosing_function(self.item)?;
                let item = outer.map_or(self.item, |it| it.item());
                (item, item.generics().inherited() as usize)
            }
        };
        if let types::KindRef::Function(function) = item.kind()
            && let Some(declared) = function.in_its_trait()
            && is_generic_method(declared)
            && let Ok(slot) = self.find_slot(witness, crate::Sort::Witness)
            && matches!(slot.path.first(), Some(root) if *root as usize >= first)
        {
            return Ok(Some(declared));
        }
        Ok(None)
    }

    /// For each bound from `first` on, that all its methods end, or else that one may panic, in `this-call`.
    pub(crate) fn claims_of_bounds(
        &mut self,
        is_termination: bool,
        first: usize,
    ) -> Result<Term, Error> {
        let part = if is_termination {
            "AlwaysEnds"
        } else {
            "MayPanic"
        };
        self.part_of_bounds(part, first)
    }

    /// What each of a generic method's own bounds may do.
    pub(crate) fn effects_of_own_bounds(&mut self, witness: &Value<'a>) -> Result<Term, Error> {
        let first = Scope::new(self.scope.bound_of(witness)?.0.item())?
            .assumed()
            .len();
        self.part_of_bounds("MayDo", first)
    }

    pub(crate) fn part_of_bounds(&mut self, part: &str, first: usize) -> Result<Term, Error> {
        let mut each = Vec::new();
        for witness in self.scope.assumed().into_iter().skip(first) {
            if !self.is_marker(&witness)? {
                let claim = self
                    .cite_trait(&witness, part)?
                    .apply(self.members(&witness)?);
                each.push(claim.apply(Term::Variable(Name::new("this-call"))));
            }
        }
        Ok(list(each))
    }

    /// A markable method's member, and those claims for its own bounds.
    pub(crate) fn member_and_claims(
        &mut self,
        witness: &Value<'a>,
        keyword: &str,
    ) -> Result<(Term, Term), Error> {
        let first = Scope::new(self.scope.bound_of(witness)?.0.item())?
            .assumed()
            .len();
        let member = format!("{}-{keyword}", self.item.name());
        Ok((
            Term::project(self.members(witness)?, &member),
            self.claims_of_bounds(keyword == "total_if", first)?,
        ))
    }

    pub(crate) fn generic_method(
        &mut self,
        summaries: &Summaries,
        witness: &Value<'a>,
        (index, method): (u32, FunctionRef<'a>),
        depth: usize,
    ) -> Result<Term, Error> {
        let (mut current, mut waiting) = (
            self.open_method(witness, index, method, depth)?,
            Vec::new(),
        );
        loop {
            match current.left.pop() {
                // An own bound has a generic method too.
                Some(Constraint::GenericMethod(inner, index, method)) => {
                    if !inner.given().is_empty() {
                        return Err(Error::Unsupported(Feature::NestedRankedBound));
                    }
                    let inside = current.inside;
                    waiting.push(current);
                    current = self.open_method(&inner, index, method, inside)?;
                }
                Some(other) => {
                    let term = self.picked_constraint(summaries, &other, current.inside)?;
                    current.given.push(term);
                }
                None => {
                    let witness = current.witness.clone();
                    let term = self.close_method(summaries, current)?;
                    let Some(outer) = waiting.pop() else {
                        return Ok(term);
                    };
                    current = outer;
                    current.given.push(self.relax(&witness, term)?);
                }
            }
        }
    }

    /// One of a method's own. The lifetimes that it is for all of would hide any such in scope.
    fn picked_constraint(
        &mut self,
        summaries: &Summaries,
        constraint: &Constraint<'a>,
        depth: usize,
    ) -> Result<Term, Error> {
        let taken = match constraint {
            Constraint::Part(..) | Constraint::Constant(..) | Constraint::Method(..) => {
                self.lifetimes_taken(constraint)
            }
            _ => 0,
        };
        if taken == 0 {
            return self.plain_constraint(summaries, constraint, depth);
        }
        if !matches!(self.taken, Taken::Nowhere) {
            return Err(Error::Unsupported(Feature::NestedRankedBound));
        }

        self.taken = Taken::Local(depth);
        let each = self.plain_constraint(summaries, constraint, depth.saturating_add(1));
        self.taken = Taken::Nowhere;
        Ok(
            logic("for_lifetimes")
                .apply(quote_index(taken))
                .apply(Term::lambda("arguments", each?)),
        )
    }

    fn open_method(
        &mut self,
        witness: &Value<'a>,
        index: u32,
        method: FunctionRef<'a>,
        depth: usize,
    ) -> Result<Opened<'a>, Error> {
        let at = self.scope.bound_of(witness)?.1;
        if let Some(subject) = at.values.first()
            && self.bound_outside(subject, 0) > 0
            && binds_around_self(method)
        {
            return Err(Error::Unsupported(Feature::RankedGenericMethod));
        }
        let picked = self.pick(method.item(), at)?;
        for own in self.scope.assumed().into_iter().skip(picked.first_bound) {
            if self.scope.takes_outer_lifetime(witness, &own)? {
                return Err(Error::Unsupported(Feature::RankedGenericMethod));
            }
        }

        let mut left = constraints_from(self, picked.first_slot, picked.first_bound)?;
        left.reverse();
        Ok(Opened {
            witness: witness.clone(),
            index,
            method,
            arguments: picked.arguments.clone(),
            inside: depth.saturating_add(2),
            left,
            given: Vec::new(),
        })
    }

    fn close_method(&mut self, summaries: &Summaries, opened: Opened<'a>) -> Result<Term, Error> {
        let Opened {
            witness,
            index,
            method,
            arguments,
            inside,
            given,
            ..
        } = opened;
        let callable = self.callable(summaries, method, &arguments, inside)?;
        let instance = Named::new()
            .with(
                "generic_args",
                self.generic_args(&own_arguments(method.item(), &arguments))?,
            )
            .with("Ghosts", self.type_of_picked_ghosts()?)
            .with("constraints", self.over_ghosts(list(given)))
            .with("callable", self.over_ghosts(callable));
        let at_picked = self.over_picked(instance.into_record());
        self.end_picking();

        Ok(
            logic("for_any_picked")
                .apply(self.concrete(&witness)?)
                .apply(quote_id(self.scope.bound_of(&witness)?.0.id()))
                .apply(quote_index(index))
                .apply(at_picked),
        )
    }
}

/// Whether one of a method's own bounds has a `for`, which would capture a bound lifetime in `Self`.
fn binds_around_self(method: FunctionRef<'_>) -> bool {
    let inherited = method.item().generics().inherited() as usize;
    for parameter in method.item().parameters().into_iter().skip(inherited) {
        let ParameterRef::Witness(bound) = parameter else {
            continue;
        };
        let mut walk = bound.ty.parts();
        while let Some(part) = walk.next() {
            if bound.binds > 0 && matches!(part.head(), Head::Parameter(0)) {
                return true;
            }
        }
    }
    false
}

/// A generic method whose constraint is being written.
#[derive(Drop)]
struct Opened<'a> {
    witness: Value<'a>,
    index: u32,
    method: FunctionRef<'a>,
    arguments: Arguments<'a>,
    /// How many variables are in scope there.
    inside: usize,
    /// Its own constraints. The next to write is last.
    left: Vec<Constraint<'a>>,
    given: Vec<Term>,
}

impl<'a> Scope<'a> {
    /// Whether one of a method's own bounds is at a lifetime that the bound on its trait binds with `for`.
    fn takes_outer_lifetime(&mut self, outer: &Value<'a>, own: &Value<'a>) -> Result<bool, Error> {
        let (of_outer, of_own) = (self.bound_of(outer)?.1, self.bound_of(own)?.1);
        for region in &of_outer.regions {
            if matches!(region, Region::Bound { .. }) && of_own.regions.contains(region) {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
