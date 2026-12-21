// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where an impl also fits an assumption, an associated type could come from either one. The assumption
//! comes first if a parameter is among its arguments. Otherwise a header takes the impl and a body the
//! assumption, so this refuses it unless they agree.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use IsIn, IsTrait };
ghost { from Rattle.types.specs.Ranges use HasBoth };
ghost { from Rattle.types.specs.Table use Has };

use crate::bounds::arguments_of;
use crate::probing::has_parameter;
use crate::proved::Solver;
use crate::unclosed::has_types;
use crate::{Error, Impls};
use types::proved::Inference;
use types::{Goal, Head, Item, ItemKind, Items, Owner, Parameter, Part, Table, Ty, UnknownKind};

/// `inference` is only scratch space.
pub fn check_shadowing(
    items: &Items,
    impls: &Impls,
    inference: &mut Inference,
    item: &Item,
) -> Result<(), Error>
    requires { IsIn items.now item.now }
{
    // An alias has no code, and each use chooses its witnesses.
    if matches!(item.kind(), ItemKind::Alias(_)) || !may_shadow(items, item) {
        return Ok(());
    }

    inference.clear();
    let solver = Solver::new(items, impls, inference, item.id());
    let outcome = check_assumed(&solver, inference);
    crate::families::unless_at_limit(inference, outcome)
}

fn check_assumed(solver: &Solver<'_>, inference: &mut Inference) -> Result<(), Error>
    requires { IsReady solver.now inference.old }
{
    for it in solver.assumed() {
        if !is_generic(inference, it.bound())
            && shapes_types(solver.items(), it.trait_id())
            && solver.may_fit_impl(inference, it.trait_id(), it.bound())
            && let Some(other) = solver.other_witness(inference, it.bound())
            && !agree(solver, inference, it.trait_id(), it.witness(), other)
        {
            return Err(Error::ShadowedImpl);
        }
    }
    Ok(())
}

/// Whether a parameter is among a bound's arguments.
fn is_generic(inference: &Inference, bound: Ty) -> bool
    requires { Has inference.now.table bound }
{
    for &argument in arguments_of(inference, bound) {
        if has_parameter(inference, argument) {
            return true;
        }
    }
    false
}

/// Whether two witnesses have the same associated types. Each supertrait is an assumption of its own.
fn agree(
    solver: &Solver<'_>,
    inference: &mut Inference,
    trait_id: base::ItemId,
    a: Ty,
    b: Ty,
) -> bool
    requires ready { IsReady solver.now inference.old }
    requires is_trait { IsTrait solver.now.items.now trait_id }
    requires has { HasBoth inference.old.table a b }
    ensures { Continues solver.now inference.old inference.new }
{
    let declared = solver.items().known_trait(trait_id);
    let parts = declared.parts();
    for index in 1..parts.len() {
        if matches!(parts[index], Part::Type(_))
            && !agree_on(solver, inference, base::checked::to_u32(index), a, b)
        {
            return false;
        }
    }
    !declared.is_unsafe() && !declared.has_family()
}

fn agree_on(solver: &Solver<'_>, inference: &mut Inference, index: u32, a: Ty, b: Ty) -> bool
    requires ready { IsReady solver.now inference.old }
    requires has { HasBoth inference.old.table a b }
    ensures { Continues solver.now inference.old inference.new }
{
    let (ty, mut goals) = (inference.fresh(UnknownKind::Any), Vec::new());
    goals.push(Goal::Part {
        witness: a,
        index,
        ty,
    });
    goals.push(Goal::Part {
        witness: b,
        index,
        ty,
    });
    solver.solve_fully(inference, goals)
}

/// Whether a witness of the trait can be part of a type.
fn shapes_types(items: &Items, trait_id: base::ItemId) -> bool
    requires { IsTrait items.now trait_id }
{
    let declared = items.known_trait(trait_id);
    (declared.is_unsafe()
        && !declared.is_marker()
        && declared.ghosts() != types::GhostMembers::Absent)
        || has_types(items, trait_id)
}

/// Whether it has a bound on anything but a parameter. A projection may turn out to be any type.
fn may_shadow(items: &Items, item: &Item) -> bool
    requires { IsIn items.now item.now }
{
    for parameter in item.generics().parameters() {
        if matches!(parameter, Parameter::Witness(bound) if !is_on_parameter(item.table(), *bound))
        {
            return true;
        }
    }

    if let ItemKind::Function(signature) = item.kind()
        && let Owner::Trait(owner, _) = signature.owner()
    {
        for part in items.known_trait(owner).parts() {
            if matches!(part, Part::Witness(bound) if !is_on_parameter(items.known(owner).table(), *bound))
            {
                return true;
            }
        }
    }
    false
}

fn is_on_parameter(table: &Table, bound: Ty) -> bool
    requires { Has table.now bound }
{
    matches!(table.children_at(bound).first(), Some(&subject) if matches!(table.head_at(subject), Head::Parameter(_)))
}
