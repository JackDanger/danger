// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of the language that a header needs, beside those that a type's head decides.

ghost { from Rattle.resolve.specs.Scopes use items_of };
ghost { from Rattle.resolve.specs.Terms use Adds, IsBound, IsFact };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Options use IfSome };

use crate::scope::projection::binds_of;
use crate::scope::{Fact, Scope};
use crate::terms::{Rebinding, TraitBound, add_bound_lifetimes, are_all_same, under_binder};
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Head, LangItem, Lifetime, Scalar, Sort, Ty};

impl Scope<'_> {
    /// For one of the `Fn` traits, whose argument is the tuple of the parameters.
    pub(crate) fn call_of_pointer(&self, types: &mut Inference, bound: TraitBound) -> Option<Fact>
        requires { IsBound (items_of self.now) types.old.table bound }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsFact (items_of self.now) types.new.table) }
    {
        let (callee, arguments) = (outside(types, bound.ty, 0), outside(types, bound.ty, 1));
        if !takes(types, callee, arguments) {
            return None;
        }
        let witness = types.make(Head::BuiltIn(bound.trait_id), &[], &[callee, arguments]);
        if binds_of(types.head(bound.ty)) > 0 {
            return Some(Fact::new(bound, witness));
        }
        let shown = self.bound_of_call(types, bound.trait_id, witness)?;
        Some(Fact::new(shown.at_levels_of(types, bound.ty), witness))
    }

    /// What a built-in witness shows, if it is for a function pointer's call.
    pub(crate) fn bound_of_call(
        &self,
        types: &mut Inference,
        trait_id: ItemId,
        witness: Ty,
    ) -> Option<TraitBound>
        requires { Has types.old.table witness }
        ensures keeps { Adds (items_of self.now) types.old types.new }
        ensures has { IfSome result (IsBound (items_of self.now) types.new.table) }
    {
        if !self.items().has(trait_id, Sort::Trait)
            || !is_call(self.items().present(trait_id).lang())
        {
            return None;
        }
        let output = self.definitions.part_named(trait_id, "Output")?;
        let (callee, arguments) = (types.child(witness, 0), types.child(witness, 1));
        let returned = result_of(types, callee, arguments)?;
        let value = under_binder(types, returned);
        let parts = [
            under_binder(types, callee),
            under_binder(types, arguments),
            types.make(Head::Binding(output), &[], &[value]),
        ];
        Some(TraitBound::new(self.items(), types, trait_id, &parts))
    }

    /// Whether the subject is a `dyn` that lists the marker, or is assumed to have it.
    pub(crate) fn has_marker_outright(&self, types: &Inference, bound: TraitBound) -> bool
        requires { IsBound (items_of self.now) types.now.table bound }
    {
        let (subject, lang) = (
            types.child(bound.ty, 0),
            self.items().present(bound.trait_id).lang(),
        );
        let is_marker = matches!(
            lang,
            Some(LangItem::Send | LangItem::Sync | LangItem::Unpin)
        );
        match types.head(subject) {
            Head::Dyn if is_marker => lists(types, subject, Some(bound.trait_id)),
            Head::Dyn if lang == Some(LangItem::DynDrop) => {
                lists(types, subject, self.items().lang(LangItem::Drop))
            }
            Head::Named(id) if is_marker => self.definitions.assumes_marker(id, bound.trait_id),
            _ => false,
        }
    }
}

pub(crate) fn is_call(lang: Option<LangItem>) -> bool {
    matches!(
        lang,
        Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce)
    )
}

fn lists(types: &Inference, object: Ty, wanted: Option<ItemId>) -> bool
    requires { Has types.now.table object }
{
    for &bound in types.children(object) {
        if matches!(types.head(bound), Head::Bound { trait_id, .. } if Some(trait_id) == wanted) {
            return true;
        }
    }
    false
}

/// One of a bound's arguments, with `'static` for the lifetimes of its `for<..>`.
fn outside(types: &mut Inference, bound: Ty, position: usize) -> Ty
    requires { Has types.old.table bound }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { Has types.new.table result }
{
    let lifetimes = vec![Lifetime::Static; binds_of(types.head(bound)) as usize];
    let argument = types.child(bound, position);
    Rebinding::Remove(lifetimes.as_slice()).apply(types, argument, 0)
}

fn takes(types: &Inference, callee: Ty, arguments: Ty) -> bool
    requires { HasBoth types.now.table callee arguments }
{
    let Some(parameters) = types.children(callee).get(1..) else {
        return false;
    };
    matches!(
        types.head(callee),
        Head::Function {
            is_unsafe: false,
            ..
        }
    ) && matches!(
        types.head(arguments),
        Head::Tuple | Head::Scalar(Scalar::Unit)
    ) && are_all_same(types, parameters, types.children(arguments))
}

/// It is `None` if the result needs a lifetime that the arguments don't show directly.
fn result_of(types: &mut Inference, callee: Ty, arguments: Ty) -> Option<Ty>
    requires { HasBoth types.old.table callee arguments }
    ensures keeps { AddsNothing types.old.table types.new.table }
    ensures has { HasAny types.new.table result }
{
    let given = given_lifetimes(types, callee, arguments)?;
    let returned = types.child(callee, 0);
    Some(Rebinding::Remove(given.as_slice()).apply(types, returned, 0))
}

fn given_lifetimes(types: &Inference, callee: Ty, arguments: Ty) -> Option<Vec<Lifetime>>
    requires { HasBoth types.now.table callee arguments }
{
    let Head::Function { binds, .. } = types.head(callee) else {
        return None;
    };
    let (mut needed, mut given) = (SmallVec::new(), Vec::new());
    add_bound_lifetimes(types, types.child(callee, 0), 0, true, &mut needed);
    for index in 0..binds {
        let own = Lifetime::HigherRanked { depth: 0, index };
        if needed.as_slice().contains(&own) {
            given.push(given_lifetime(types, callee, arguments, own)?);
        } else {
            given.push(Lifetime::Static);
        }
    }
    Some(given)
}

fn given_lifetime(types: &Inference, callee: Ty, arguments: Ty, own: Lifetime) -> Option<Lifetime>
    requires { HasBoth types.now.table callee arguments }
{
    for position in 0..types.children(arguments).len() {
        let parameter = types.child(callee, position.saturating_add(1));
        if !types.head(parameter).binds_lifetimes()
            && types.lifetimes(parameter).first() == Some(&own)
        {
            return types
                .lifetimes(types.child(arguments, position))
                .first()
                .copied();
        }
    }
    None
}
