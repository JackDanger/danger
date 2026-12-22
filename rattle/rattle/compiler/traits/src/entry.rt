// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Entry points that test what the solver needs: that the items are closed and have the item.

ghost { from Rattle.traits.specs.Solving use IsReady };
ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Known use IsIn, IsItem, Keeps };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::proved::{self, Solver};
use crate::{Error, Impls, Pretense, Trust};
use base::ItemId;
use types::{Edits, Inference, Item, Items, Ty};

#[derive(Drop)]
pub struct CheckedSolver<'a> {
    inner: Solver<'a>,
}

impl<'a> CheckedSolver<'a> {
    /// It is `None` unless the items are closed and have this one.
    #[inline]
    pub fn new(
        items: &'a Items,
        impls: &'a Impls,
        inference: &mut Inference,
        item: ItemId,
    ) -> Option<Self>
        requires knows { Knows items.now inference.old.inner.table }
        ensures items { IfSome result (λ it. it.inner.items.now ≡ items.now) }
        ensures keeps { Keeps items.now inference.old.inner inference.new.inner }
        ensures ready { IfSome result (λ it. IsReady it.inner inference.new.inner) }
    {
        if find(items, item).is_err() {
            return None;
        }
        Some(CheckedSolver::of_known(items, impls, inference, item))
    }

    /// The same, for a caller that has the proof.
    #[inline]
    pub fn of_known(
        items: &'a Items,
        impls: &'a Impls,
        inference: &mut Inference,
        item: ItemId,
    ) -> Self
        requires item { IsItem items.now item }
        requires knows { Knows items.now inference.old.inner.table }
        ensures items { result.inner.items.now ≡ items.now }
        ensures keeps { Keeps items.now inference.old.inner inference.new.inner }
        ensures ready { IsReady result.inner inference.new.inner }
    {
        CheckedSolver {
            inner: Solver::new(items, impls, &mut inference.inner, item),
        }
    }

    /// A solver for which the parameter `hidden` meets each of a `dyn`'s bounds, by the parameters after
    /// it. It is `None` unless the inference has that type.
    pub fn opening(&self, inference: &mut Inference, object: Ty, hidden: u32) -> Option<Self>
        requires { IsReady self.now.inner inference.old.inner }
        ensures items { IfSome result (λ it. it.inner.items.now ≡ self.now.inner.items.now) }
        ensures keeps { Keeps self.now.inner.items.now inference.old.inner inference.new.inner }
        ensures ready { IfSome result (λ it. IsReady it.inner inference.new.inner) }
    {
        if !inference.inner.table().has(object) {
            return None;
        }
        Some(CheckedSolver {
            inner: self.inner.opening(&mut inference.inner, object, hidden),
        })
    }

    pub fn set_trust(&mut self, trust: Trust)
        ensures items { self.new.inner.items.now ≡ self.old.inner.items.now }
        ensures assumed { self.new.inner.assumed ≡ self.old.inner.assumed }
    {
        self.inner.set_trust(trust);
    }

    #[inline(always)]
    pub fn proved(&self) -> &Solver<'a>
        ensures { result.now ≡ self.now.inner }
    {
        &self.inner
    }
}

pub fn check_binders(items: &Items, item: &Item) -> Result<(), Error> {
    proved::check_binders(items, find(items, item.id())?)
}

pub fn check_families(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
) -> Result<(), Error> {
    let (item, inference) = (find(items, item.id())?, inference.proved_mut());
    let outcome = proved::check_families(items, impls, inference, item);
    check_flawless(inference)?;
    outcome
}

pub fn check_shadowing(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
) -> Result<(), Error> {
    let (item, inference) = (find(items, item.id())?, inference.proved_mut());
    let outcome = proved::check_shadowing(items, impls, inference, item);
    check_flawless(inference)?;
    outcome
}

pub fn check_type_bounds(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    pretense: Pretense,
) -> Result<(), Error> {
    let (item, inference) = (find(items, item.id())?, inference.proved_mut());
    let outcome = proved::check_type_bounds(items, impls, inference, item, pretense);
    check_flawless(inference)?;
    outcome
}

pub fn check_item(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> Result<(), (ItemId, Error)> {
    if find(items, id).is_ok() {
        let inference = inference.proved_mut();
        let outcome = proved::check_item(items, impls, inference, id);
        if !inference.take_flaw() {
            return outcome;
        }
    }
    Err((id, Error::Internal))
}

/// Whether each field has the trait of a derived impl, and its type has the supertraits. For most traits
/// only the impl's methods need the first, so [`check_item`] doesn't ask.
pub fn check_derived(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> Result<(), Error> {
    crate::check::check_derived(items, impls, inference.proved_mut(), find(items, id)?)
}

pub fn with_field_witnesses(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> Result<Option<Item>, Error> {
    find(items, id)?;
    let inference = inference.proved_mut();
    let extended = proved::with_field_witnesses(items, impls, inference, id);
    check_flawless(inference)?;
    Ok(extended)
}

pub fn with_sync_witness(items: &Items, impls: &Impls, item: &Item) -> Result<Option<Item>, Error> {
    proved::with_sync_witness(items, impls, find(items, item.id())?)
}

/// If it is false, [`check_item`] says why, given the same `inference`, or else the solver gave up.
pub fn find_witnesses(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
    edits: &mut Edits<Item>,
) -> bool {
    if find(items, id).is_err() {
        return false;
    }
    let inference = inference.proved_mut();
    proved::find_witnesses(items, impls, inference, id, edits) && !has_flaw(inference)
}

/// Likewise. It is also false if the items can't be closed.
pub fn add_witnesses(
    items: &mut Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> bool {
    if items.close().is_err() || find(items, id).is_err() {
        return false;
    }
    let inference = inference.proved_mut();
    proved::add_witnesses(items, impls, inference, id) && !has_flaw(inference)
}

pub(crate) fn find<'a>(items: &'a Items, id: ItemId) -> Result<&'a Item, Error>
    ensures item { IfOk result (λ it. IsIn items.now it.now) }
    ensures id { OnOk result (IsItem items.now id) }
{
    if items.is_closed()
        && let Some(item) = items.find_known(id)
    {
        return Ok(item);
    }
    Err(Error::Internal)
}

pub(crate) fn check_flawless(inference: &types::proved::Inference) -> Result<(), Error> {
    if inference.take_flaw() {
        Err(Error::Internal)
    } else {
        Ok(())
    }
}

/// This leaves the flaw noted.
fn has_flaw(inference: &types::proved::Inference) -> bool {
    let is_flawed = inference.take_flaw();
    if is_flawed {
        inference.note_flaw();
    }
    is_flawed
}
