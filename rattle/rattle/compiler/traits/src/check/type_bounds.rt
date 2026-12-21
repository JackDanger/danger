// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A header that names a struct or an enum has to meet that type's bounds, as a body does. A bound
//! has to meet those on its trait's parameters.
//!
//! A header's search for witnesses doesn't check bindings such as `Item = u8`, so this does that too.

ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes };
ghost { from Rattle.types.specs.Known use AddsNothing, AreEnough, IsIn, IsTrait, MentionsWith };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasAll };
ghost { from Rattle.types.specs.Table use Has, node_at };

use crate::assumed::{bounds_on, bounds_without_witness, is_condition, is_on_other_type};
use crate::bounds::{own_parameters, trait_arguments, trait_in};
use crate::check::unmixed::check_unmixed;
use crate::families::solver_for_header;
use crate::{Error, Impls, Pretense};
use base::checked::to_u32;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{
    Goal, Head, Item, ItemKind, Items, LangItem, Origin, Owner, Parameter, Part, Table, Ty,
    UnknownKind,
};

/// It checks bounds, but not bindings, under the pretense. `inference` is only scratch space.
pub fn check_type_bounds(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    pretense: Pretense,
) -> Result<(), Error>
    requires { IsIn items.now item.now }
{
    let outcome = check_header(items, impls, inference, item, pretense);
    if outcome.is_ok() {
        return Ok(());
    }
    if inference.has_given_up() {
        return crate::families::unless_at_limit(inference, outcome);
    }
    if is_excused_by_impl(items, impls, inference, item) {
        return Ok(());
    }
    outcome
}

/// A method repeats its impl's header, which isn't written or gets the error itself.
fn is_excused_by_impl(items: &Items, impls: &Impls, inference: &mut Inference, item: &Item) -> bool
    requires { IsIn items.now item.now }
{
    if let ItemKind::Function(signature) = item.kind()
        && let Owner::Impl(id) = signature.owner()
        && let Some(owner) = items.find_known(id)
    {
        return matches!(owner.kind(), ItemKind::Impl(it) if it.origin() != Origin::Written)
            || check_header(items, impls, inference, owner, Pretense::Nothing).is_err();
    }
    false
}

fn check_header(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    pretense: Pretense,
) -> Result<(), Error>
    requires { IsIn items.now item.now }
{
    for index in 0..item.table().len() {
        let written = Ty::from_index(index);
        if let Head::Named(id) = known_head(item, written)
            && !item.table().children_at(written).is_empty()
            && let Some(named) = items.find_known(id)
            && let ItemKind::Type(definition) = named.kind()
            && !definition.bounds().is_empty()
            && !meets(
                items,
                impls,
                inference,
                item,
                pretense,
                written,
                named,
                definition.bounds(),
            )
        {
            let bounds = definition.bounds();
            let unmet = first_unmet(
                items, impls, inference, item, pretense, written, named, bounds,
            );
            return Err(Error::UnmetTypeBound(id, unmet));
        }
        if !meets_bindings(items, impls, inference, item, written) {
            return Err(Error::UnmetBinding);
        }
    }

    for &bound in own_bounds(item).as_slice() {
        if !meets_conditions(items, impls, inference, item, pretense, bound) {
            return Err(Error::UnmetTraitBound);
        }
    }
    check_unmixed(items, impls, inference, item)
}

/// The trait of the first bound that fails by itself.
fn first_unmet(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    pretense: Pretense,
    written: Ty,
    named: &Item,
    bounds: &[Ty],
) -> Option<ItemId>
    requires item { IsIn items.now item.now }
    requires written { Has item.now.table written }
    requires named { IsIn items.now named.now }
    requires count { AreEnough named.now (node_at item.now.table written).children }
    requires bounds { HasAll named.now.table bounds.now }
{
    for &bound in bounds {
        if !meets(
            items,
            impls,
            inference,
            item,
            pretense,
            written,
            named,
            &[bound],
        ) {
            return trait_in(named.table().head_at(bound));
        }
    }
    None
}

/// A member's don't include those of its trait or its impl.
fn own_bounds(item: &Item) -> SmallVec<Ty>
    requires { HasItsTypes item.now }
    ensures { HasAll item.now.table result }
{
    let (mut bounds, generics) = (bounds_without_witness(item), item.generics());
    for index in generics.inherited() as usize..generics.parameters().len() {
        if let Parameter::Witness(bound) = &generics.parameters()[index]
            && !generics.is_unwritten(index)
        {
            bounds.push(*bound);
        }
    }
    bounds
}

/// A bound under `for<..>` isn't checked.
fn meets_conditions(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    pretense: Pretense,
    written: Ty,
) -> bool
    requires item { IsIn items.now item.now }
    requires written { Has item.now.table written }
{
    let Head::Bound {
        trait_id,
        binds: 0,
        ..
    } = item.table().head_at(written)
    else {
        return true;
    };
    let (named, parts) = (items.known(trait_id), items.known_trait(trait_id).parts());
    for index in 0..parts.len() {
        // A trait can be named even at arguments that can't be dropped.
        if let Part::Witness(condition) = &parts[index]
            && is_condition(items, trait_id, to_u32(index))
            && trait_in(named.table().head_at(*condition)) != items.lang(LangItem::Drop)
            && !is_on_own_type(items, trait_id, *condition)
            && !is_implied(items, trait_id, to_u32(index), item.table(), written)
            && !meets_condition(
                items, impls, inference, item, pretense, written, named, *condition,
            )
        {
            return false;
        }
    }
    true
}

/// Whether a bound gives one of its trait's conditions. With a binding, that may be about another type.
fn is_implied(items: &Items, trait_id: ItemId, index: u32, table: &Table, bound: Ty) -> bool
    requires { IsTrait items.now trait_id × Has table.now bound }
{
    items.known_trait(trait_id).inner_bounds().contains(&index) && !has_binding(table, bound)
}

/// Whether a condition's subject comes from one of the trait's own associated types. Only its impls have
/// to meet that.
pub(crate) fn is_on_own_type(items: &Items, trait_id: ItemId, condition: Ty) -> bool
    requires is_trait { IsTrait items.now trait_id }
{
    let (table, mut ty, mut first) = (items.known(trait_id).table(), condition, None);
    while table.has(ty)
        && let Some(&inner) = table.children_at(ty).first()
        && let Head::Part(index) | Head::Apply(index) = table.head_at(inner)
    {
        (ty, first) = (inner, Some(index));
    }

    let Some(index) = first else {
        return false;
    };
    !is_condition(items, trait_id, index)
        && bounds_on(items, trait_id, 0)
            .as_slice()
            .iter()
            .all(|it| it.0 != index)
}

fn meets_condition(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    pretense: Pretense,
    written: Ty,
    named: &Item,
    condition: Ty,
) -> bool
    requires item { IsIn items.now item.now }
    requires written { Has item.now.table written }
    requires named { IsIn items.now named.now }
    requires condition { Has named.now.table condition }
{
    // An unwritten impl only repeats the bounds of what it came from.
    if is_unwritten_impl(item) {
        return true;
    }
    let table = named.table();
    if table.any_part(condition, |part| {
        is_incomparable(item, written, named, part)
    }) {
        return true;
    }
    let Some(solver) = solver_for_header(items, impls, inference, item) else {
        return true;
    };
    let parameters = own_parameters(inference, item);

    let mut goals = inference.take_goals();
    let declared = inference.instantiate(item.table(), written, parameters.as_slice(), &mut goals);
    let witness = require(inference, declared, &mut goals);

    let arguments = trait_arguments(inference, named, declared, witness);
    let bound = inference.instantiate(table, condition, arguments.as_slice(), &mut goals);
    require(inference, bound, &mut goals);
    let lenient = solver.pretending(pretense, inference);
    lenient.solve_fully(inference, goals)
}

/// Whether a part of a condition may differ from what the header has for it, though it means the same.
fn is_incomparable(item: &Item, written: Ty, named: &Item, part: Ty) -> bool {
    let table = named.table();
    if !table.has(part) {
        return false;
    }
    match (table.head_at(part), item.kind()) {
        // It comes from the bound's witness, which a type may not take.
        (Head::Part(_), ItemKind::Type(_)) => true,
        // The bound has its own witness of another condition, unless it fixes that to the one in scope.
        (Head::Part(index), _) => {
            takes_condition(named, part, index) == Some(true) && !fixes(item, written, index)
        }
        // A trait's own bounds stand in for their witnesses here, so they lack its associated types.
        (Head::Binding(_), ItemKind::Trait(_)) => true,
        _ => false,
    }
}

/// Whether a `Part` with this index is the witness of one of the trait's own conditions.
fn takes_condition(named: &Item, part: Ty, index: u32) -> Option<bool> {
    let table = named.table();
    if table.has(part)
        && let Some(&owner) = table.children_at(part).first()
        && table.has(owner)
        && matches!(table.head_at(owner), Head::Parameter(_))
        && let ItemKind::Trait(it) = named.kind()
        && let Some(Part::Witness(bound)) = it.parts().get(index as usize)
        && table.has(*bound)
    {
        return is_on_other_type(table, *bound);
    }
    None
}

fn fixes(item: &Item, bound: Ty, index: u32) -> bool {
    let table = item.table();
    if table.has(bound) {
        for &child in table.children_at(bound) {
            if table.has(child) && table.head_at(child) == Head::Binding(index) {
                return true;
            }
        }
    }
    false
}

fn is_unwritten_impl(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Impl(it) if it.origin() != Origin::Written)
}

/// Adds the goal that a bound holds, and gives its witness.
fn require(inference: &mut Inference, bound: Ty, goals: &mut Vec<Goal>) -> Ty
    requires { Has inference.old.table bound }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures goals { AddsGoals inference.new.table goals.old goals.new }
    ensures has { Has inference.new.table result }
{
    let witness = inference.fresh(UnknownKind::Any);
    goals.push(Goal::Holds { bound, witness });
    witness
}

fn meets(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    pretense: Pretense,
    written: Ty,
    named: &Item,
    bounds: &[Ty],
) -> bool
    requires item { IsIn items.now item.now }
    requires written { Has item.now.table written }
    requires named { IsIn items.now named.now }
    requires count { AreEnough named.now (node_at item.now.table written).children }
    requires bounds { HasAll named.now.table bounds.now }
{
    let Some(solver) = solver_for_header(items, impls, inference, item) else {
        return true;
    };
    let parameters = own_parameters(inference, item);

    let mut goals = inference.take_goals();
    let (_, arguments) = inference.instantiate_node(
        item.table(),
        written,
        parameters.as_slice(),
        &mut goals,
    );
    for &declared in bounds {
        let bound = inference.instantiate(
            named.table(),
            declared,
            arguments.as_slice(),
            &mut goals,
        );
        let witness = inference.fresh(UnknownKind::Any);
        goals.push(Goal::Holds { bound, witness });
    }
    let lenient = solver.pretending(pretense, inference);
    lenient.solve_fully(inference, goals)
}

/// For the witnesses that a type or an impl takes.
fn meets_bindings(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    written: Ty,
) -> bool
    requires item { IsIn items.now item.now }
    requires written { Has item.now.table written }
{
    let (Head::Named(id) | Head::Impl(id)) = known_head(item, written) else {
        return true;
    };
    if item.table().children_at(written).is_empty() {
        return true;
    }
    let Some(named) = items.find_known(id) else {
        return false;
    };
    for index in 0..named.generics().parameters().len() {
        // Of two bounds in scope, the header may have taken the one that lacks the binding.
        if !meets_binding(items, impls, inference, item, written, named, index, true)
            && !meets_binding(items, impls, inference, item, written, named, index, false)
        {
            return false;
        }
    }
    true
}

fn meets_binding(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
    written: Ty,
    named: &Item,
    index: usize,
    keeps_witness: bool,
) -> bool
    requires item { IsIn items.now item.now }
    requires written { Has item.now.table written }
    requires named { IsIn items.now named.now }
    requires count { AreEnough named.now (node_at item.now.table written).children }
    requires index { index < length named.now.generics.parameters }
{
    let Some((_, declared)) = items.parameter_bound(named, index) else {
        return true;
    };
    if !has_binding(named.table(), declared) {
        return true;
    }
    let Some(solver) = solver_for_header(items, impls, inference, item) else {
        return true;
    };
    let parameters = own_parameters(inference, item);

    let mut goals = inference.take_goals();
    let (_, arguments) = inference.instantiate_node(
        item.table(),
        written,
        parameters.as_slice(),
        &mut goals,
    );
    let bound = inference.instantiate(named.table(), declared, arguments.as_slice(), &mut goals);
    let witness = if keeps_witness {
        arguments.as_slice()[index]
    } else {
        inference.fresh(UnknownKind::Any)
    };
    goals.push(Goal::Holds { bound, witness });
    solver.solve_fully(inference, goals)
}

/// Whether a bound fixes any of its parts.
pub fn has_binding(table: &Table, bound: Ty) -> bool
    requires { Has table.now bound }
{
    matches!(table.children_at(bound).last(), Some(&last) if matches!(table.head_at(last), Head::Binding(_)))
}

/// What it names has no more parameters than the type has children.
#[inline]
fn known_head(item: &Item, ty: Ty) -> Head
    requires { Has item.now.table ty }
    ensures { MentionsWith item.now.table result (length (node_at item.now.table ty).children) }
{
    item.table().head_for(ty, item.table().children_at(ty))
}
