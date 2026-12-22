// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gathering what written bounds promise, with one promise for each trait.

ghost { from Rattle.resolve.specs.Scopes use IsReady, items_of };
ghost { from Rattle.resolve.specs.Terms use AreBounds, ArePromises, HasTrait, IsBound };
ghost { from Rattle.types.specs.Ranges use Grows, HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use crate::Error;
use crate::definitions::supertraits::{Parts, Visit, check_routes};
use crate::scope::bound::sharing::are_identical;
use crate::scope::family::has_same;
use crate::scope::returned::{CANNOT_PROMISE, Promise, mentions, position_of};
use crate::scope::{Fact, Scope};
use crate::terms::{Arguments, Rebinding, TraitBound, trait_arguments};
use types::proved::Inference;
use types::{Head, LangItem, Lifetime, Ty};

impl<'a> Scope<'a> {
    /// Those of these bounds that are on `ty`, their supertraits, and any implicit `Drop`.
    pub(crate) fn promises(
        &self,
        types: &mut Inference,
        ty: Ty,
        bounds: &[TraitBound],
    ) -> Result<Vec<Promise>, Error>
        requires ready { IsReady self.now types.old }
        requires has { Has types.old.table ty }
        requires bounds { AreBounds (items_of self.now) types.old.table bounds.now }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has { IfOk result (λ it. ArePromises (items_of self.now) types.new.table it) }
    {
        let mut all = Vec::new();
        for &bound in bounds {
            if is_on(types, bound.ty, ty) {
                let promise = self.without_binder(types, bound, 0);
                self.add_promise(types, promise, &mut all)?;
            }
        }

        // In the library, a `Copy` type has the `Drop` that serves them all.
        if position_of(&all, self.items().lang(LangItem::Copy)).is_some() {
            if let Some(drop) = self.drop_of_copy() {
                let bound = self.plain_bound(types, ty, drop)?;
                self.add_promise(types, Promise::new(bound, 0), &mut all)?;
            } else if let Some(position) = position_of(&all, self.items().lang(LangItem::Drop)) {
                all.remove(position);
            }
            if let Some(clone) = self.implicit_clone() {
                let bound = self.plain_bound(types, ty, clone)?;
                self.add_promise(types, Promise::new(bound, 0), &mut all)?;
            }
        } else if let Some(drop) = self.implicit_drop() {
            let bound = self.plain_bound(types, ty, drop)?;
            self.add_promise(types, Promise::new(bound, 0), &mut all)?;
        }
        Ok(all)
    }

    /// Each supertrait comes before its trait.
    fn add_promise(
        &self,
        types: &mut Inference,
        promise: Promise,
        all: &mut Vec<Promise>,
    ) -> Result<(), Error>
        requires ready { IsReady self.now types.old }
        requires promise {
            Has types.old.table promise.bound × HasTrait (items_of self.now) promise.trait_id
        }
        requires all { ArePromises (items_of self.now) types.old.table all.old }
        ensures keeps { Grows types.old.table types.new.table }
        ensures all { ArePromises (items_of self.now) types.new.table all.new }
    {
        check_routes(self.items(), promise.trait_id)?;
        let mut walk = Parts::new(promise, 0..self.part_count(promise.trait_id)?);
        while let Some(visit) = walk.next() {
            match visit {
                Visit::Part(outer, index) => {
                    let fact = Fact::new(outer.shown(), types.leaf(Head::Error));
                    if self.definitions.supertrait(fact.trait_id, index).is_some()
                        && let Some(part) = self.part_fact(types, fact, index)
                    {
                        let inner = self.without_binder(types, part.shown(), outer.lifetime_count);
                        walk.enter(index, inner, 0..self.part_count(inner.trait_id)?);
                    }
                }
                Visit::End(inner, _) => self.merge_promise(types, inner, all)?,
            }
        }
        self.merge_promise(types, promise, all)
    }

    fn merge_promise(
        &self,
        types: &Inference,
        promise: Promise,
        all: &mut Vec<Promise>,
    ) -> Result<(), Error>
        requires promise {
            Has types.now.table promise.bound × HasTrait (items_of self.now) promise.trait_id
        }
        requires all { ArePromises (items_of self.now) types.now.table all.old }
        ensures { ArePromises (items_of self.now) types.now.table all.new }
    {
        let Some(position) = position_of(all, Some(promise.trait_id)) else {
            all.push(promise);
            return Ok(());
        };

        // One impl stands for both, so it has to promise all that each does, lifetimes included.
        let (earlier, declared) = (all[position], self.lifetimes.len());
        if promises_all_of(types, earlier.bound, promise.bound, declared) {
            return Ok(());
        }
        if !promises_all_of(types, promise.bound, earlier.bound, declared) {
            return Err(CANNOT_PROMISE);
        }
        all[position] = promise;
        Ok(())
    }

    /// An impl is for every choice of its lifetimes, so those of a `for` become its last. It has
    /// `earlier` of them from the bounds that this is a supertrait of.
    pub(super) fn without_binder(
        &self,
        types: &mut Inference,
        bound: TraitBound,
        earlier: u32,
    ) -> Promise
        requires ready { IsReady self.now types.old }
        requires bound { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Grows types.old.table types.new.table }
        ensures has {
            Has types.new.table result.bound × HasTrait (items_of self.now) result.trait_id
        }
    {
        let Head::Bound {
            trait_id,
            binds,
            ..
        } = types.head(bound.ty)
        else {
            return Promise::new(bound, earlier);
        };
        let first = u32::try_from(self.lifetimes.len())
            .unwrap_or(u32::MAX)
            .saturating_add(earlier);
        Promise::new(
            bound.like(declare_bound(types, bound.ty, 0, first).make(
                types,
                Head::Bound {
                    trait_id,
                    binds: 0,
                    has_self: true,
                },
            )),
            earlier.saturating_add(binds),
        )
    }
}

fn is_on(types: &Inference, bound: Ty, hidden: Ty) -> bool
    requires { HasBoth types.now.table bound hidden }
{
    matches!(types.children(bound).first(), Some(&ty) if types.head(ty) == types.head(hidden))
}

/// A type's arguments, with the lifetimes of the binder at `depth` numbered from `first`.
fn declare_bound(types: &mut Inference, ty: Ty, depth: u32, first: u32) -> Arguments
    requires { Has types.old.table ty }
    ensures keeps { Grows types.old.table types.new.table }
    ensures has { HasAll types.new.table result.terms }
{
    let (old, mut new) = (Arguments::of(types, ty), Arguments::new());
    let declare = Rebinding::Declare(first);
    new.lifetimes = declare.apply_to_lifetimes(old.lifetimes.as_slice(), depth);
    new.levels = base::SmallVec::from_slice(old.levels.as_slice());
    for &part in old.terms.as_slice() {
        new.push(declare.apply(types, part, depth));
    }
    new
}

/// Whether a bound has another's arguments, and fixes each part that the other fixes, as it does.
fn promises_all_of(types: &Inference, bound: Ty, other: Ty, declared: usize) -> bool
    requires { HasBoth types.now.table bound other }
{
    let (own, wanted) = (trait_arguments(types, bound), trait_arguments(types, other));
    if !has_lifetimes_of(types, bound, other, declared)
        || types.levels(bound) != types.levels(other)
        || !are_identical(types, own, wanted)
    {
        return false;
    }
    for &part in types.children(other) {
        if !has_same(types, types.children(bound), part) {
            return false;
        }
    }
    true
}

/// Those after the function's own are from a `for`. One that the bound names once may be any other.
pub(super) fn has_lifetimes_of(types: &Inference, bound: Ty, other: Ty, declared: usize) -> bool
    requires { HasBoth types.now.table bound other }
{
    let (own, wanted) = (types.lifetimes(bound), types.lifetimes(other));
    if own.len() != wanted.len() {
        return false;
    }
    for index in 0..own.len() {
        let (from, to) = (own[index], wanted[index]);
        if from != to
            && !(is_after(from, declared)
                && is_after(to, declared)
                && names_once(types, bound, from))
        {
            return false;
        }
    }
    true
}

fn is_after(lifetime: Lifetime, declared: usize) -> bool {
    matches!(lifetime, Lifetime::Declared(index) if index as usize >= declared)
}

fn names_once(types: &Inference, bound: Ty, lifetime: Lifetime) -> bool
    requires { Has types.now.table bound }
{
    for &part in types.children(bound) {
        if mentions(types, part, lifetime, 0, &[]) {
            return false;
        }
    }
    let own = types.lifetimes(bound);
    own.iter().filter(|it| **it == lifetime).count() == 1
}
