// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a witness among the facts in scope about a type.

ghost { from Rattle.resolve.specs.Scopes use IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use Adds, AreFacts, IsBound, IsFact };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::scope::bound::sharing::are_identical;
use crate::scope::projection::{Opened, is_taken, opened_at};
use crate::scope::search::{Found, Frame, Next, Task, Wanted, met_by};
use crate::scope::witness::{fixed_parts, has_lifetimes_of, is_same_bound};
use crate::scope::{Fact, Scope};
use crate::terms::{are_same, out_of_binder};
use base::SmallVec;
use stack::Step;
use traits::Repeats;
use types::proved::Inference;
use types::{Head, Lifetime, Ty};

/// The facts about a type, as far as they are gathered.
#[derive(Drop)]
pub(crate) struct About {
    pub(super) ty: Ty,
    /// The facts to choose from. The supertraits of each chosen fact join them.
    facts: SmallVec<Fact>,
    next_fact: usize,
    pub(super) chosen: SmallVec<Fact>,
    /// An index among the parts of the last chosen fact.
    next_part: u32,
    part_count: u32,
    repeats: Repeats,
    /// Whether the type's inner bounds are still to join the facts.
    awaits_inner_bounds: bool,
}

impl About {
    pub(super) fn new(known: &[Fact], ty: Ty) -> Self
        ensures { (result.ty ≡ ty) × (result.facts ≡ known.now) × (result.chosen ≡ []) }
    {
        About {
            ty,
            facts: SmallVec::from_slice(known),
            next_fact: 0,
            chosen: SmallVec::new(),
            next_part: 0,
            part_count: 0,
            repeats: Repeats::new(),
            awaits_inner_bounds: false,
        }
    }
}

impl<'a> Scope<'a> {
    ghost { from Rattle.resolve.specs.Steps.Search use IsAbout, IsFound, IsNext, IsTask };

    /// Looks among the facts in scope about the bound's subject.
    pub(super) fn find_assumed(
        &self,
        types: &mut Inference,
        wanted: Wanted,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.now) types.new.table) }
    {
        let subject = types.child(wanted.bound.ty, 0);
        let known = self.facts_where(types, self.is_on_returned(types, wanted.bound.ty));
        let about = About::new(known.as_slice(), subject);
        if !matches!(types.head(subject), Head::Part(_)) {
            return self.choose_assumed(types, wanted, about);
        }

        let witness = types.child(subject, 0);
        match types.head(witness) {
            Head::Apply(_) => Ok(Step::Call(
                Task::Bounds(witness),
                Frame::Bounds(wanted, Box::new(about)),
            )),
            _ => self.after_bounds(types, wanted, about, Ok(None)),
        }
    }

    pub(super) fn after_bounds(
        &self,
        types: &mut Inference,
        wanted: Wanted,
        mut about: About,
        bounds: Found,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        requires about { IsAbout (items_of self.now) types.old.table about }
        requires bounds { IsFound (items_of self.now) types.old.table bounds }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.now) types.new.table) }
    {
        self.push_declared_bounds(types, bounds?, &mut about)?;
        about.awaits_inner_bounds = true;
        self.choose_assumed(types, wanted, about)
    }

    pub(super) fn after_supertrait(
        &self,
        types: &mut Inference,
        wanted: Wanted,
        mut about: About,
        supertrait: Fact,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        requires about { IsAbout (items_of self.now) types.old.table about }
        requires supertrait { IsFact (items_of self.now) types.old.table supertrait }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.now) types.new.table) }
    {
        about.facts.push(supertrait);
        self.choose_assumed(types, wanted, about)
    }

    fn choose_assumed(
        &self,
        types: &mut Inference,
        wanted: Wanted,
        mut about: About,
    ) -> Result<Next<'a>, Error>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table wanted.bound }
        requires about { IsAbout (items_of self.now) types.old.table about }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (IsNext (items_of self.now) types.new.table) }
    {
        if let Some((by_impl, part)) = self.gather(types, &mut about, None)? {
            return Ok(Step::Call(by_impl, Frame::Supertrait(wanted, Box::new(about), part)));
        }

        for &fact in about.chosen.as_slice() {
            if is_same_bound(types, fact.shown(), wanted.bound)
                && has_lifetimes_of(types, fact.bound, wanted.bound.ty)
            {
                return Ok(met_by(fact));
            }
        }

        // Trying the impls again would double the work at each depth.
        if self.tries_impl_first(types, wanted) {
            return Ok(Step::Done(Ok(None)));
        }
        Ok(Step::Tail(Task::Impl(wanted)))
    }

    /// The bounds in scope on a type, with their supertraits.
    pub(crate) fn facts_about(
        &self,
        types: &mut Inference,
        known: &[Fact],
        ty: Ty,
    ) -> Result<SmallVec<Fact>, Error>
        requires ready { IsReady self.now types.old }
        requires known { AreFacts (items_of self.now) types.old.table known.now }
        requires has { Has types.old.table ty }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (AreFacts (items_of self.now) types.new.table) }
    {
        self.facts_toward(types, known, ty, None)
    }

    /// The same, but with a name it leaves out the supertraits that lead to no part of that name.
    pub(crate) fn facts_toward(
        &self,
        types: &mut Inference,
        known: &[Fact],
        ty: Ty,
        name: Option<&str>,
    ) -> Result<SmallVec<Fact>, Error>
        requires ready { IsReady self.now types.old }
        requires known { AreFacts (items_of self.now) types.old.table known.now }
        requires has { Has types.old.table ty }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfOk result (AreFacts (items_of self.now) types.new.table) }
    {
        let mut about = About::new(known, ty);
        if matches!(types.head(ty), Head::Part(_)) {
            let bounds = self.search(types, Task::Bounds(types.child(ty, 0)))?;
            self.push_declared_bounds(types, bounds, &mut about)?;
        }

        while let Some((by_impl, part)) = self.gather(types, &mut about, name)? {
            let fact = self.search_or(types, by_impl, part)?;
            about.facts.push(fact);
        }
        Ok(std::mem::replace(&mut about.chosen, SmallVec::new()))
    }

    /// The bounds on an associated type, given the fact that has them if the type is generic.
    fn push_declared_bounds(
        &self,
        types: &mut Inference,
        bounds: Option<Fact>,
        about: &mut About,
    ) -> Result<(), Error>
        requires ready { IsReady self.now types.old }
        requires bounds { IfSome bounds (IsFact (items_of self.now) types.old.table) }
        requires about { IsAbout (items_of self.now) types.old.table about.old }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures about { IsAbout (items_of self.now) types.new.table about.new }
    {
        if let Some(fact) = bounds {
            return self.push_parts(types, fact, &[], &mut about.facts);
        }

        let ty = out_of_bound(types, about.ty);
        match self.owner_of(types, ty) {
            Some(owner) => self.push_parts(
                types,
                owner.fact,
                owner.taken.as_slice(),
                &mut about.facts,
            ),
            None => Ok(()),
        }
    }

    /// Adds the inner bounds of each witness that the type is taken from. They follow all the other
    /// facts, as they do in the trait solver.
    fn push_implied_bounds(&self, types: &mut Inference, about: &mut About)
        requires ready { IsReady self.now types.old }
        requires about { IsAbout (items_of self.now) types.old.table about.old }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures about { IsAbout (items_of self.now) types.new.table about.new }
    {
        if !about.awaits_inner_bounds || about.next_fact < about.facts.len() {
            return;
        }
        about.awaits_inner_bounds = false;

        let mut whole = out_of_bound(types, about.ty);
        while let Some(owner) = self.owner_of(types, whole) {
            self.push_inner_parts(types, owner.fact, owner.taken.as_slice(), &mut about.facts);
            whole = owner.fact.witness;
        }
    }

    /// The fact that a type or a witness is a part of, if any.
    fn owner_of(&self, types: &mut Inference, part: Ty) -> Option<Opened>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table part }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (λ it. IsFact (items_of self.now) types.new.table it.fact) }
    {
        if !matches!(types.head(part), Head::Part(_)) {
            return None;
        }
        let (witness, taken) = (
            types.child(part, 0),
            SmallVec::from_slice(types.lifetimes(part)),
        );
        let closed = self.bound_of(types, witness)?;
        let bound = opened_at(self.items(), types, closed, taken.as_slice());
        Some(Opened {
            fact: Fact::new(bound, witness),
            taken,
        })
    }

    fn push_inner_parts(
        &self,
        types: &mut Inference,
        fact: Fact,
        taken: &[Lifetime],
        facts: &mut SmallVec<Fact>,
    )
        requires ready { IsReady self.now types.old }
        requires fact { IsFact (items_of self.now) types.old.table fact }
        requires facts { AreFacts (items_of self.now) types.old.table facts.old }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures facts { AreFacts (items_of self.now) types.new.table facts.new }
    {
        for &index in self.items().present_trait(fact.trait_id).inner_bounds() {
            if let Some(part) = self.part_fact_at(types, fact, taken, index) {
                facts.push(part);
            }
        }
    }

    pub(super) fn push_parts(
        &self,
        types: &mut Inference,
        fact: Fact,
        taken: &[Lifetime],
        facts: &mut SmallVec<Fact>,
    ) -> Result<(), Error>
        requires ready { IsReady self.now types.old }
        requires fact { IsFact (items_of self.now) types.old.table fact }
        requires facts { AreFacts (items_of self.now) types.old.table facts.old }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures facts { AreFacts (items_of self.now) types.new.table facts.new }
    {
        for index in 0..self.part_count(fact.trait_id)? {
            if let Some(part) = self.part_fact_at(types, fact, taken, index) {
                facts.push(part);
            }
        }
        Ok(())
    }

    /// Chooses the facts about the type. It stops at a supertrait that needs a task.
    pub(super) fn gather(
        &self,
        types: &mut Inference,
        about: &mut About,
        name: Option<&str>,
    ) -> Result<Option<(Task<'a>, Fact)>, Error>
        requires ready { IsReady self.now types.old }
        requires about { IsAbout (items_of self.now) types.old.table about.old }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures about { IsAbout (items_of self.now) types.new.table about.new }
        ensures has {
            IfOk result (λ found. IfSome found (λ it.
              IsTask (items_of self.now) types.new.table it.0
              × IsFact (items_of self.now) types.new.table it.1))
        }
    {
        loop {
            if let Some(supertrait) = self.push_supertraits(types, about, name) {
                return Ok(Some(supertrait));
            }
            self.push_implied_bounds(types, about);
            let facts = about.facts.as_slice();
            if about.next_fact >= facts.len() {
                return Ok(None);
            }
            let fact = facts[about.next_fact];
            about.next_fact += 1;
            if are_same(types, types.child(fact.bound, 0), about.ty) {
                about.chosen.push(fact);
                about.next_part = 0;
                about.part_count = self.part_count(fact.trait_id)?;
            }
        }
    }

    /// Stops at a supertrait whose impl has the values of its associated types. The caller pushes what
    /// the task finds, or else the fact.
    pub(super) fn push_supertraits(
        &self,
        types: &mut Inference,
        about: &mut About,
        name: Option<&str>,
    ) -> Option<(Task<'a>, Fact)>
        requires ready { IsReady self.now types.old }
        requires about { IsAbout (items_of self.now) types.old.table about.old }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures about { IsAbout (items_of self.now) types.new.table about.new }
        ensures has {
            IfSome result (λ it.
              IsTask (items_of self.now) types.new.table it.0
              × IsFact (items_of self.now) types.new.table it.1)
        }
    {
        let &fact = about.chosen.as_slice().last()?;
        let subject = self.first_subject(types, about.chosen.as_slice(), fact);
        while about.next_part < about.part_count {
            let index = about.next_part;
            about.next_part += 1;
            if let Some(id) = self.definitions.supertrait(fact.trait_id, index)
                && self.definitions.may_lead_to(id, name)
                && !(about.repeats.is_repeat(self.items(), id, subject)
                    && fixed_parts(types, fact.bound, index).is_empty())
                && let Some(part) = self.part_fact(types, fact, index)
            {
                match self.part_impl(types, fact, index, part.shown()) {
                    // Under a `for<..>` the impl's types vary with a lifetime that has no name here.
                    Some(_) if !matches!(types.head(part.bound), Head::Bound { binds: 0, .. }) => {}
                    Some(by_impl) => return Some((by_impl, part)),
                    None => about.facts.push(part),
                }
            }
        }
        None
    }

    /// The first copy of a fact's subject, lifetimes included.
    fn first_subject(&self, types: &Inference, chosen: &[Fact], fact: Fact) -> Ty
        requires chosen { AreFacts (items_of self.now) types.now.table chosen.now }
        requires fact { IsFact (items_of self.now) types.now.table fact }
    {
        let subject = types.child(fact.bound, 0);
        for earlier in chosen {
            let copy = types.child(earlier.bound, 0);
            if are_identical(types, &[copy], &[subject]) {
                return copy;
            }
        }
        subject
    }
}

/// A bound's subject is under that bound's binder.
fn out_of_bound(types: &mut Inference, subject: Ty) -> Ty
    requires { Has types.old.table subject }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    if is_taken(types, subject) {
        out_of_binder(types, subject, 0)
    } else {
        subject
    }
}
