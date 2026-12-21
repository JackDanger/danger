// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Under `trait B { type S: L; }`, a bound `T: B<S = N>` takes the `N: L` that is in scope.
//!
//! A type may hold that witness, so otherwise `G<T::S>` and `G<N>` would be two types.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use HasTrait, IsBound, IsFact };
ghost { from Rattle.types.specs.Ranges use Grows };
ghost { from Rattle.types.specs.Table use HasAny };
ghost { from RattleLemmas.Options use IfSome };

use super::{
    Fact, Scope, Supertraits, TraitBound, depends_on_bound, fixed_parts, fixed_witness,
    is_identical_bound, trait_arguments,
};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Head, Ty};

impl<'a> Scope<'a> {
    pub(super) fn may_fix_witness(&self, types: &Inference, bound: TraitBound) -> bool
        requires { IsBound (items_of self.now) types.now.table bound }
    {
        // A trait may also fix a supertrait's type to one of its own arguments.
        if types.children(bound.ty).len() == 1 {
            return false;
        }
        let mut walk = Supertraits::new(self.definitions, bound.trait_id);
        while let Some(implied) = walk.next() {
            if self.has_bounded_type(implied) {
                return true;
            }
        }
        false
    }

    fn has_bounded_type(&self, trait_id: ItemId) -> bool
        requires { HasTrait (items_of self.now) trait_id }
    {
        for index in 0..self.definitions.part_count(trait_id) {
            if self.bounded_type(trait_id, index).is_some() {
                return true;
            }
        }
        false
    }

    /// The associated type that a trait's part bounds, if by a trait with associated types.
    fn bounded_type(&self, trait_id: ItemId, index: u32) -> Option<u32>
        requires { HasTrait (items_of self.now) trait_id }
    {
        let item = self.items().present(trait_id);
        let (id, bound) = self.items().part_bound(item, index as usize)?;
        if self.definitions.has_associated_type(id) == Ok(false) {
            return None;
        }
        let table = item.table();
        let &subject = table.children_at(bound).first()?;
        match (
            table.head_at(subject),
            table.head_at(*table.children_at(subject).first()?),
        ) {
            (Head::Part(own), Head::Parameter(_)) => Some(own),
            _ => None,
        }
    }

    pub(super) fn witness_of_fixed(
        &mut self,
        types: &mut Inference,
        whole: Fact,
        index: u32,
    ) -> Option<Ty>
        requires ready { IsReady self.old types.old }
        requires whole { IsFact (items_of self.old) types.old.table whole }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { HasAny types.new.table result }
    {
        let bound = self.bound_on_fixed(types, whole, index)?;
        let has_no_impl = matches!(
            types.head(types.child(bound.ty, 0)),
            Head::Parameter(_) | Head::Part(_)
        );
        match self.find_fact(types, bound) {
            Ok(found) => Some(found.witness),
            Err(error) => {
                // A later bound may show it, or an impl that isn't resolved yet.
                if self.awaits_witness || !(has_no_impl || self.definitions.is_last_resort()) {
                    self.missing_witness = Some(error);
                    return None;
                }
                self.carried_earlier(types, bound)
            }
        }
    }

    /// With no `N: L` in scope, the first bound that says `S = N` gives its witness to the rest.
    fn carried_earlier(&self, types: &mut Inference, bound: TraitBound) -> Option<Ty>
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { HasAny types.new.table result }
    {
        for &fact in self.facts() {
            if let Some(witness) = self.carried_under(types, fact, bound) {
                return Some(witness);
            }
        }
        None
    }

    fn carried_under(&self, types: &mut Inference, root: Fact, bound: TraitBound) -> Option<Ty>
        requires ready { IsReady self.now types.old }
        requires root { IsFact (items_of self.now) types.old.table root }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { HasAny types.new.table result }
    {
        if !self.may_share(types, root.shown()) {
            return None;
        }
        let subject = types.child(root.bound, 0);
        let all = self.facts_about(types, &[root], subject).ok()?;
        for &fact in all.as_slice() {
            if let Some(witness) = self.carried_by(types, fact, bound) {
                return Some(witness);
            }
        }
        None
    }

    fn carried_by(&self, types: &mut Inference, fact: Fact, bound: TraitBound) -> Option<Ty>
        requires ready { IsReady self.now types.old }
        requires fact { IsFact (items_of self.now) types.old.table fact }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { HasAny types.new.table result }
    {
        for index in 0..self.definitions.part_count(fact.trait_id) {
            if let Some(own) = self.bound_on_fixed(types, fact, index)
                && is_identical_bound(types, own.ty, bound.ty)
            {
                return Some(self.part_fact(types, fact, index)?.witness);
            }
        }
        None
    }

    /// A part's bound, at the value that `whole` gives its subject.
    fn bound_on_fixed(&self, types: &mut Inference, whole: Fact, index: u32) -> Option<TraitBound>
        requires ready { IsReady self.now types.old }
        requires whole { IsFact (items_of self.now) types.old.table whole }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        if fixed_witness(types, whole.bound, index).is_some()
            || self.takes_lifetimes(whole.trait_id, index)
        {
            return None;
        }
        let own = self.bounded_type(whole.trait_id, index)?;
        let &value = fixed_parts(types, whole.bound, own).as_slice().first()?;
        let part = self.part_fact(types, whole, index)?;
        let written = trait_arguments(types, part.bound);
        if written.len() < types.children(part.bound).len()
            || !types.lifetimes(part.bound).is_empty()
        {
            return None;
        }

        let mut arguments = SmallVec::from_slice(&[value]);
        if let [_, others @ ..] = written {
            arguments.extend_from_slice(others);
        }
        let bound = TraitBound::new(self.items(), types, part.trait_id, arguments.as_slice());
        if depends_on_bound(types, bound.ty) {
            None
        } else {
            Some(bound)
        }
    }
}
