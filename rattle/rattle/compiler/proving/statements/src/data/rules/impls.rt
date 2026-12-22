// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whenever the type checker finds a type `Send` or `Sync`, the logic's rules have to as well.
//!
//! Otherwise unproved code could race on a proved crate's type, and a bound that holds in source would make
//! a contract empty. So an impl's conditions have to meet its type's rule. That is a goal in antt,
//! `IsGranted`, and this file is trusted for its premises. An automatic impl has a trusted test instead.

use super::{Asks, NO_MARKER, asked_of_parts, asked_within, is_foreign, marker_asks, quote_asks};
use crate::callable::{Constraint, constraints_of};
use crate::data::marked_type;
use crate::data::markers::{implies, is_its_fields, is_written};
use crate::error::{if_stated, if_supported};
use crate::names::{Library, Named, logic, name_of};
use crate::scope::implicit::bounds_of;
use crate::scope::{Scope, Shape, Value};
use crate::stating::{Law, LawKind, Stated, Written};
use crate::terms::Terms;
use crate::{Error, Summaries};
use base::{ItemId, Name};
use std::collections::BTreeSet;
use types::{DataRef, Head, ImplRef, ItemRef, KindRef, LangItem, Origin, OwnerRef};

/// A type, and whether it is `Sync` rather than `Send`.
type Marked<'a> = (Value<'a>, bool);

/// Call this once every type is stated.
pub(crate) fn check_impls(written: &Written<'_>, stated: &mut Stated) {
    let id = written.item.id();
    let mut failed = match meets_rule(written, stated) {
        Ok(true) => None,
        Ok(false) => Some(Error::FieldStaysOnThread),
        Err(error) => Some(error),
    };
    match has_unmet_bound(written.item, written.summaries) {
        Ok(true) => stated
            .errors
            .push((id, written.location(), Error::MarkerNeverMet)),
        Ok(false) => {}
        Err(error) => failed = Some(error),
    }

    if let Some(error) = failed
        && !stated.errors.iter().any(|error| error.0 == id)
    {
        stated.errors.push((id, written.location(), error));
    }
    if lacks_rule(written.item, written.summaries)
        && !stated.errors.iter().any(|error| error.0 == id)
    {
        stated
            .errors
            .push((id, written.location(), Error::MarkerWithoutRule));
    }
    if may_be_pinned_and_unpin(written.item) && !stated.errors.iter().any(|error| error.0 == id) {
        stated
            .errors
            .push((id, written.location(), Error::PinnedButUnpin));
    }
}

fn meets_rule(written: &Written<'_>, stated: &mut Stated) -> Result<bool, Error> {
    let summaries = written.summaries;
    Ok(match &written.item.kind() {
        KindRef::Type(it) if is_foreign(*it) && is_only_sync(*it) => {
            return Err(Error::ForeignSyncWithoutSend);
        }
        _ if goes_by_fields(written.item) => true,
        // No bound can name an opaque type, so a stricter rule only refuses its callers' proofs.
        _ if crate::opaque::opaque_type_of(written.item).is_some() => true,
        KindRef::Impl(it) => if_supported(state_impl(written, *it, stated))?.is_some(),
        KindRef::Type(it) if summaries.marker_rule(it.id()).is_some() => {
            automatic_meets_rule(*it, false, summaries)
                && automatic_meets_rule(*it, true, summaries)
        }
        _ => true,
    })
}

/// The logic lets a proof send whatever is `Sync`, and nothing shows that foreign code allows that.
fn is_only_sync(ty: DataRef<'_>) -> bool {
    has_derived_impl(ty, true) && !has_derived_impl(ty, false)
}

/// Whether a struct's or an enum's fields give it a marker in source that its rule never does.
fn lacks_rule(item: ItemRef<'_>, summaries: &Summaries) -> bool {
    if let KindRef::Type(ty) = &item.kind()
        && ty.get().origin() == Origin::Written
        && let Some(rule) = summaries.marker_rule(ty.id())
    {
        return rule.asks(false).is_none() && has_by_fields(*ty, false)
            || rule.asks(true).is_none() && has_by_fields(*ty, true);
    }
    false
}

/// A `pin` field lets an `impl Owns` give a pinned state, and then the logic never finds the type `Unpin`.
fn may_be_pinned_and_unpin(item: ItemRef<'_>) -> bool {
    let KindRef::Type(ty) = &item.kind() else {
        return false;
    };
    let Some(unpin) = item.items().get().lang(LangItem::Unpin) else {
        return false;
    };
    if is_its_fields(*ty) || ty.get().pin_fields().is_empty() {
        return false;
    }

    for other in item.items().all() {
        if let KindRef::Impl(it) = &other.kind()
            && it.trait_of().is_some_and(|of| of.item().id() == unpin)
            && it.self_ty().head() == Head::Named(ty.id())
        {
            return true;
        }
    }
    ty.get().marker_conditions(unpin).is_some()
}

/// Whether a function assumes a marker that some type's rule never gives, which would empty its contract.
///
/// A trait's `where Self: Sync` binds every impl, so an impl's method may have a bound that source can't
/// meet either. Nothing can call it.
fn has_unmet_bound<'a>(item: ItemRef<'a>, summaries: &Summaries) -> Result<bool, Error> {
    if !matches!(item.kind(), KindRef::Function(_)) || bounds_of(item).is_empty() {
        return Ok(false);
    }
    let Some(mut terms) = if_stated(Terms::new(item))? else {
        return Ok(false);
    };

    let mut pending = if_stated(marked_in(&mut terms))?.unwrap_or_default();
    let (mut is_unmet, mut is_excused) = (false, is_of_trait_impl(item));
    let mut seen = Vec::new();
    while let Some((ty, is_sync)) = pending.pop() {
        if is_among(&ty, is_sync, &seen) {
            continue;
        }

        let parts = if_supported(asked_within(&mut terms.scope, &ty, is_sync, summaries))?;
        if parts.is_none() {
            if matches!(ty.shape(), Shape::Built(Head::Dyn)) {
                is_unmet = true;
                is_excused &= !has_by_traits(&ty, is_sync);
            }
            if let Some(it) = with_stated_rule(&ty, summaries) {
                is_unmet = true;
                is_excused &= !has_by_fields(it, is_sync);
            }
            is_unmet |= ty.as_data().is_some_and(|it| it.item().get().is_linked());
        }
        pending.append(&mut parts.unwrap_or_default());
        seen.push((ty, is_sync));
    }
    Ok(is_unmet && !is_excused)
}

/// Whether its fields give it the marker in source, at some arguments. A written impl has its own goal.
fn has_by_fields(ty: DataRef<'_>, is_sync: bool) -> bool {
    // A condition on an associated type takes a derived impl.
    has_derived_impl(ty, is_sync) || given_by_fields(ty, is_sync).is_some()
}

/// It compares paths, since another item may have the id of an impl that doesn't exist.
pub(super) fn has_derived_impl(ty: DataRef<'_>, is_sync: bool) -> bool {
    let name = if is_sync { "impl-Sync" } else { "impl-Send" };
    let path = ty.item().path().child(name);
    matches!(ty.item().items().find(path.id()), Some(it) if *it.path() == path)
}

/// The same for a `dyn`, whose traits may imply it.
fn has_by_traits(object: &Value<'_>, is_sync: bool) -> bool {
    let marker = if is_sync {
        LangItem::Sync
    } else {
        LangItem::Send
    };
    let bounds = object.arguments();
    for bound in &bounds.values {
        if let Some((of, _)) = bound.as_bound()
            && implies(of, marker)
        {
            return true;
        }
    }
    false
}

fn is_of_trait_impl(item: ItemRef<'_>) -> bool {
    if let KindRef::Function(function) = &item.kind()
        && let OwnerRef::Impl(owner) = &function.owner()
    {
        return owner.trait_of().is_some();
    }
    false
}

/// A plain type with no written impl has a marker only if its fields do, so it owes nothing.
fn goes_by_fields(item: ItemRef<'_>) -> bool {
    match &item.kind() {
        KindRef::Type(ty) => is_its_fields(*ty),
        KindRef::Impl(_) if !is_written(item) => {
            marked_type(item).is_some_and(|ty| is_its_fields(ty))
        }
        _ => false,
    }
}

fn automatic_meets_rule(ty: DataRef<'_>, is_sync: bool, summaries: &Summaries) -> bool {
    let Some(given) = given_by_fields(ty, is_sync) else {
        return true;
    };
    match marker_asks(summaries, ty, is_sync) {
        Some(asks) => asks.iter().all(|it| given.contains(it)),
        None => false,
    }
}

fn state_impl<'a>(
    written: &Written<'_>,
    it: ImplRef<'a>,
    stated: &mut Stated,
) -> Result<(), Error> {
    let is_sync = match it.trait_of().and_then(|of| of.item().lang()) {
        Some(LangItem::Send) => false,
        Some(LangItem::Sync) => true,
        _ => return Ok(()),
    };
    define_goal(written, it, is_sync, stated)
}

/// The goal assumes markers only of the type's arguments, so never of the type itself.
fn define_goal<'a>(
    written: &Written<'_>,
    it: ImplRef<'a>,
    is_sync: bool,
    stated: &mut Stated,
) -> Result<(), Error> {
    let (summaries, mut terms) = (written.summaries, Terms::new(it.item())?);
    let own = terms.scope.own();
    let whole = terms.scope.evaluate(it.self_ty(), &own)?;
    let given = premises_of(&mut terms, &whole, summaries)?;

    // A built-in type has no stated rule.
    let Some(ty) = with_stated_rule(&whole, summaries) else {
        let asks = asked_of_parts(&whole, is_sync, summaries).ok_or(NO_MARKER)?;
        let is_met = asks.iter().all(|it| given.contains(it));
        return is_met.then_some(()).ok_or(NO_MARKER);
    };

    // Nor does one that was refused.
    if stated.errors.iter().any(|error| error.0 == ty.id()) {
        return Ok(());
    }

    let rule = Library::Contracts.cite(ty.item().path(), "threads-rule");
    let law = logic(if is_sync { "sync_impl" } else { "send_impl" })
        .apply(rule)
        .apply(quote_asks(Some(given.as_slice()), ty)?);
    written.define(
        stated,
        Library::Contracts,
        "granted-law",
        Named::new(),
        logic("StatedImpl"),
        law,
    );
    stated.laws.push(Law {
        subject: ty.id(),
        name: Name::new(&format!("{}-granted", name_of(written.item.path()))),
        kind: LawKind::Granted,
        location: written.location(),
    });
    Ok(())
}

fn with_stated_rule<'a>(ty: &Value<'a>, summaries: &Summaries) -> Option<DataRef<'a>> {
    let ty = ty.as_data()?;
    summaries.marker_rule(ty.id())?;
    Some(ty)
}

/// The markers that an impl's bounds give the arguments of its type, each of which may be compound.
fn premises_of<'a>(
    terms: &mut Terms<'a>,
    whole: &Value<'a>,
    summaries: &Summaries,
) -> Result<Asks, Error> {
    let assumed = assumed_by(terms, summaries)?;
    let parts = match whole.as_data() {
        Some(it) => terms.scope.with_inner_parts(it, whole.arguments())?,
        None => whole.arguments(),
    };

    let mut given = Vec::new();
    for (index, part) in parts.values.iter().enumerate() {
        for is_sync in [false, true] {
            let wanted = (part.clone(), is_sync);
            let shown = shows(&mut terms.scope, wanted, whole, &assumed, summaries);
            if if_supported(shown)?.is_some() {
                given.push((index, is_sync));
            }
        }
    }
    Ok(given)
}

/// Only a parameter or an associated type has a marker by assumption. A bound on any other type may hold
/// because of this very impl, as `where Self: Sub` does for a subtrait of `Sync`.
fn shows<'a>(
    scope: &mut Scope<'a>,
    wanted: Marked<'a>,
    whole: &Value<'a>,
    assumed: &[Marked<'a>],
    summaries: &Summaries,
) -> Result<(), Error> {
    let mut pending = vec![wanted];
    while let Some((ty, is_sync)) = pending.pop() {
        // An associated type can be fixed to be the whole.
        if ty.is_same_type(whole) {
            return Err(NO_MARKER);
        }
        if matches!(ty.shape(), Shape::Built(_)) || !is_among(&ty, is_sync, assumed) {
            pending.append(&mut asked_within(scope, &ty, is_sync, summaries)?);
        }
    }
    Ok(())
}

/// What an item's bounds say, as a contract would assume it. `Vec<T>: Send` also gives `T: Send`, but a bound
/// on a type of this crate gives nothing of its parts, since that type's impls may rest on this one.
fn assumed_by<'a>(terms: &mut Terms<'a>, summaries: &Summaries) -> Result<Vec<Marked<'a>>, Error> {
    let mut assumed = Vec::new();
    let mut pending = if_supported(shared_for_all_lifetimes(terms))?.unwrap_or_default();
    pending.append(&mut if_supported(marked_in(terms))?.unwrap_or_default());
    while let Some((ty, is_sync)) = pending.pop() {
        if is_among(&ty, is_sync, &assumed) {
            continue;
        }
        if !is_declared_with(&ty, terms.item) {
            let parts = if_supported(asked_within(&mut terms.scope, &ty, is_sync, summaries))?;
            pending.append(&mut parts.unwrap_or_default());
        }
        assumed.push((ty, is_sync));
    }
    Ok(assumed)
}

pub(super) fn marked_in<'a>(terms: &mut Terms<'a>) -> Result<Vec<Marked<'a>>, Error> {
    let mut all = Vec::new();
    for constraint in &constraints_of(terms)? {
        if let Constraint::IsMarked(is_sync, ty, _) = constraint {
            all.push((ty.clone(), *is_sync));
        }
    }
    Ok(all)
}

/// No contract assumes `for<'a> &'a T: Sync`, but an impl's premises have what it gives of `T`.
fn shared_for_all_lifetimes<'a>(terms: &mut Terms<'a>) -> Result<Vec<Marked<'a>>, Error> {
    let mut all = Vec::new();
    for witness in &terms.scope.assumed() {
        let (of, at) = terms.scope.bound_of(witness)?;
        if of.item().lang() == Some(LangItem::Sync) && terms.bound_outside(&at.values[0], 0) > 0 {
            all.push((at.values[0].clone(), true));
        }
    }
    Ok(all)
}

fn is_declared_with(ty: &Value<'_>, item: ItemRef<'_>) -> bool {
    match ty.as_data() {
        Some(it) => it.item().krate() == item.krate(),
        None => false,
    }
}

fn is_among(ty: &Value<'_>, is_sync: bool, assumed: &[Marked<'_>]) -> bool {
    for (other, is_other_sync) in assumed {
        if *is_other_sync == is_sync && other.is_same_type(ty) {
            return true;
        }
    }
    false
}

/// The markers that an impl's bounds give its type's arguments.
pub(super) fn given_by_impl<'a>(
    it: ImplRef<'a>,
    ty: DataRef<'a>,
    summaries: &Summaries,
) -> Result<Asks, Error> {
    let mut terms = Terms::new(it.item())?;
    let (assumed, own) = (assumed_by(&mut terms, summaries)?, terms.scope.own());
    let whole = terms.scope.evaluate(it.self_ty(), &own)?;
    let parts = terms.scope.with_inner_parts(ty, whole.arguments())?;

    let mut given = Vec::new();
    for (index, part) in parts.values.iter().enumerate() {
        for is_sync in [false, true] {
            if is_among(part, is_sync, &assumed) {
                given.push((index, is_sync));
            }
        }
    }
    Ok(given)
}

/// The same for the impl that a type's fields give it, if they do. A condition may be any trait.
pub(super) fn given_by_fields(ty: DataRef<'_>, is_sync: bool) -> Option<Asks> {
    let (items, mut given) = (ty.item().items(), BTreeSet::new());
    for &(index, needed) in ty.get().marker_conditions(marker_id(ty, is_sync)?)? {
        if let Some(needed) = items.find(needed)
            && let KindRef::Trait(of) = &needed.kind()
        {
            if implies(*of, LangItem::Send) {
                given.insert((index as usize, false));
            }
            if implies(*of, LangItem::Sync) {
                given.insert((index as usize, true));
            }
        }
    }
    Some(given.into_iter().collect())
}

pub(super) fn marker_id(ty: DataRef<'_>, is_sync: bool) -> Option<ItemId> {
    let marker = if is_sync {
        LangItem::Sync
    } else {
        LangItem::Send
    };
    ty.item().items().get().lang(marker)
}
