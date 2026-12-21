// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code takes a trait's fallback wherever its bounds hold, so no other impl may apply there.
//! Contracts rely on that, since they give a type one default impl of each of these traits.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use IsIn, IsTrait };
ghost { from Rattle.types.specs.Table use Has };

use crate::Error;
use crate::impls::candidate;
use crate::knowable::looks_through;
use crate::proved::Solver;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Head, Item, LangItem, Ty};

pub(crate) fn check_not_fallback(
    solver: &Solver<'_>,
    inference: &mut Inference,
    item: &Item,
    trait_id: ItemId,
    header: Ty,
) -> Result<(), Error>
    requires ready { IsReady solver.now inference.old }
    requires item { IsIn solver.now.items.now item.now }
    requires is_trait { IsTrait solver.now.items.now trait_id }
    requires has { Has item.now.table header }
    ensures { Continues solver.now inference.old inference.new }
{
    let items = solver.items();
    let Some(fallback) = fallback_of(solver, trait_id) else {
        return Ok(());
    };
    match items.known(trait_id).lang() {
        Some(LangItem::Into) => return check_not_from(solver, inference, item, header, fallback),
        // A box has each kind of call that its contents have.
        Some(LangItem::FnMut | LangItem::FnOnce) if item.is_in_library() => return Ok(()),
        Some(LangItem::FnMut | LangItem::FnOnce | LangItem::From | LangItem::Pattern) => {}
        _ => return Ok(()),
    }

    if let Some(rival) = candidate(items, fallback, trait_id)
        && solver.may_both_hold(inference, trait_id, (item, header), rival)
    {
        return Err(Error::Overlap(fallback));
    }
    Ok(())
}

/// A screening can't tell that `Option<T>: From<Wrapper<T>>` fails, so this compares each impl of `From`.
fn check_not_from(
    solver: &Solver<'_>,
    inference: &mut Inference,
    item: &Item,
    header: Ty,
    fallback: ItemId,
) -> Result<(), Error>
    requires ready { IsReady solver.now inference.old }
    requires item { IsIn solver.now.items.now item.now }
    requires has { Has item.now.table header }
    ensures { Continues solver.now inference.old inference.new }
{
    let Some(from) = solver.items().lang(LangItem::From) else {
        return Ok(());
    };
    let (arguments, mut goals) = (inference.fresh_arguments(item), inference.take_goals());
    let bound = inference.instantiate(item.table(), header, arguments.as_slice(), &mut goals);
    solver.solve_fully(inference, goals);

    let (source, target) = (inference.child(bound, 0), inference.child(bound, 1));
    if may_be_later_type(solver, inference, from, source)
        || may_be_later_type(solver, inference, from, target)
    {
        return Err(Error::Overlap(fallback));
    }

    let rivals = conversions_to(solver, from, inference.head(target));
    for &id in rivals.as_slice() {
        if let Some(rival) = candidate(solver.items(), id, from)
            && solver.may_both_hold(inference, from, (item, header), rival)
        {
            return Err(Error::Overlap(id));
        }
    }
    Ok(())
}

/// Whether a crate that depends on this one could count the type as its own, and so implement `From`.
fn may_be_later_type(solver: &Solver<'_>, inference: &Inference, from: ItemId, argument: Ty) -> bool
    requires { Has inference.now.table argument }
{
    let mut ty = argument;
    while let Some(&pointee) = inference.children(ty).first() {
        if !looks_through(solver.items(), solver.item(), from, inference.head(ty)) {
            break;
        }
        ty = pointee;
    }
    inference.unknown_kind(ty).is_some()
}

/// The impls of `From` that could be for a type with this head.
fn conversions_to(solver: &Solver<'_>, from: ItemId, head: Head) -> SmallVec<ItemId> {
    let mut ids = SmallVec::from_slice(solver.impls().for_head(from, head));
    ids.extend_from_slice(solver.impls().blanket(from));
    if let Some(id) = fallback_of(solver, from) {
        ids.push(id);
    }
    ids
}

fn fallback_of(solver: &Solver<'_>, trait_id: ItemId) -> Option<ItemId> {
    solver.impls().fallback(trait_id)?.id(solver.items())
}
