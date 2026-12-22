// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A future's rule is the weakest under which all that it holds at an `await` can change threads.
//!
//! It asks things of the future's type slots. Nothing can be reached through a shared future, so
//! `Sync` asks the same as `Send`.

ghost { from Rattle.statements.types use scope-Sort as Sort };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use super::impls::marked_in;
use super::{Asks, MarkerRule, NO_MARKER, asked_within};
use crate::names::{list, logic};
use crate::scope::{Region, Scope, Shape, Slot, Sort, Value};
use crate::terms::Terms;
use crate::{Error, Summaries};
use antt::Term;
use base::ItemId;
use std::collections::BTreeSet;
use types::{DataRef, TypeRef};

#[derive(Drop)]
pub struct Holding<'a> {
    pub opaque: DataRef<'a>,
    /// At that type's generics, each with whether it has to be `Sync` rather than `Send`.
    pub types: Vec<(TypeRef<'a>, bool)>,
}

pub(super) fn rule_asking(asks: Option<Asks>) -> MarkerRule {
    MarkerRule {
        for_send: asks.clone(),
        for_sync: asks,
    }
}

pub(super) fn asked_by<'a>(holding: &Holding<'a>, summaries: &Summaries) -> Result<Asks, Error> {
    let mut scope = Scope::new(holding.opaque.item())?;
    let (own, mut asks, mut pending) = (scope.own(), BTreeSet::new(), Vec::new());
    for &(ty, is_sync) in &holding.types {
        pending.push((scope.evaluate(ty, &own)?, is_sync));
    }

    while let Some((ty, is_sync)) = pending.pop() {
        if let Shape::Variable(slot) = ty.shape() {
            if !is_marked_at_all_lifetimes(holding.opaque, &ty, is_sync)? {
                asks.insert((position_of(&mut scope, slot, &ty)?, is_sync));
            }
        } else {
            pending.append(&mut asked_within(&mut scope, &ty, is_sync, summaries)?);
        }
    }
    Ok(asks.into_iter().collect())
}

/// A rule can't ask about an associated type that takes lifetimes, but needn't if a bound has that marked.
fn is_marked_at_all_lifetimes(
    future: DataRef<'_>,
    ty: &Value<'_>,
    is_sync: bool,
) -> Result<bool, Error> {
    if ty.regions().is_empty() {
        return Ok(false);
    }
    for (marked, is_marked_sync) in &marked_in(&mut Terms::new(future.item())?)? {
        if marked.is_same_type(ty) && (*is_marked_sync || !is_sync) && is_at_any_lifetimes(marked) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `for<'a> T::Item<'a, 'a>` isn't.
fn is_at_any_lifetimes(ty: &Value<'_>) -> bool {
    for (index, region) in ty.regions().iter().enumerate() {
        if !matches!(*region, Region::Argument(own) if own as usize == index) {
            return false;
        }
    }
    true
}

/// Among the type slots, if a caller finds its own argument by the slot's path.
fn position_of<'a>(scope: &mut Scope<'a>, index: usize, ty: &Value<'a>) -> Result<usize, Error> {
    let slots = scope.slots_of(Sort::Type);
    for position in 0..slots.len() {
        let slot = &slots[position];
        if slot.index == index && along(scope, &slot.path)?.is_same_type(ty) {
            return Ok(position);
        }
    }
    Err(NO_MARKER)
}

fn along<'a>(scope: &mut Scope<'a>, path: &[u32]) -> Result<Value<'a>, Error>
    requires { 0 < length path.now }
{
    let mut found = scope.own().value(path[0] as usize)?;
    for &part in &path[1..] {
        found = scope.part(&found, part)?;
    }
    Ok(found)
}

/// Each type that a future's rule may ask about. Its path has a parameter, and then each part on the way from it.
pub fn type_slots(future: DataRef<'_>) -> Result<Vec<Slot>, Error>
    ensures { IfOk result λ all. All (λ slot. slot.sort ≡ Sort.«Type») all }
{
    Ok(Scope::new(future.item())?.slots_of(Sort::Type))
}

/// The logic's list of `Need`s, if the future has a rule.
pub fn future_needs(summaries: &Summaries, future: ItemId) -> Option<Term> {
    let mut needs = Vec::new();
    for &(position, is_sync) in summaries.marker_rule(future)?.asks(false)? {
        let need = logic(if is_sync { "needs_sync" } else { "needs_send" });
        needs.push(need.apply(Term::Number(position as u64)));
    }
    Some(list(needs))
}
