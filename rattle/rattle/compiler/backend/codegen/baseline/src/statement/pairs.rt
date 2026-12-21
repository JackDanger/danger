// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the locals whose values can be built where they go, or read where the caller has them.
//! The code checks each use again.

use crate::frame::Repr;
use crate::generic::is_empty;
use crate::vector::spares::{name_vectors, shows_lanes};
use layout::Layouts;
use limits::{MAX_FIXED_VALUE_BYTES, MAX_UNROLLED_COPY_BYTES};
use mir::{
    BodyList, Function, FunctionRef, Intrinsic, List, Local, Operand, Place, Rvalue, Statement, Ty,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// It is too small, or something else uses it.
    Kept,
    Unseen,
    Paired,
    /// A parameter that is only read, as far as this has seen.
    Lent,
}

/// Whether a few moves copy each local and the result, as in most functions.
pub fn are_all_small(function: &Function<'_>, layouts: &Layouts<'_>) -> bool {
    is_small(function.result, layouts)
        && function.parameters.clone().all(|ty| is_small(ty, layouts))
        && function.variables.clone().all(|ty| is_small(ty, layouts))
}

fn is_small(ty: Ty, layouts: &Layouts<'_>) -> bool {
    match ty {
        Ty::Term(_) =>
            matches!(layouts.size(ty), Some(size) if size <= MAX_UNROLLED_COPY_BYTES as u64),
        _ => true,
    }
}

/// A mark for each local, or none at all. Most functions have no large variable, and aren't read.
pub fn placed_in(function: &Function<'_>, layouts: &Layouts<'_>) -> Vec<bool> {
    let lends = !is_large(function.result, layouts)
        && has_far(function.parameters.clone(), layouts);
    if !(lends || has_large(function.variables.clone(), layouts))
        || has_vectors(function, layouts)
    {
        return Vec::new();
    }
    let mut uses = Vec::new();
    for ty in function.parameters.clone() {
        uses.push(if lends {
            first_use(ty, layouts)
        } else {
            Use::Kept
        });
    }
    for ty in function.variables.clone() {
        uses.push(if is_large(ty, layouts) {
            Use::Unseen
        } else {
            Use::Kept
        });
    }
    if !follow(function, layouts, &mut uses) {
        return Vec::new();
    }
    marks(&uses)
}

fn marks(uses: &[Use]) -> Vec<bool> {
    let mut placed = Vec::new();
    let mut has_some = false;
    for each in uses {
        placed.push(*each != Use::Kept);
        has_some = has_some || *each != Use::Kept;
    }
    if has_some { placed } else { Vec::new() }
}

fn has_large(types: List<'_, Ty>, layouts: &Layouts<'_>) -> bool {
    for ty in types {
        if is_large(ty, layouts) {
            return true;
        }
    }
    false
}

fn has_far(types: List<'_, Ty>, layouts: &Layouts<'_>) -> bool {
    for ty in types {
        if first_use(ty, layouts) != Use::Kept {
            return true;
        }
    }
    false
}

fn first_use(parameter: Ty, layouts: &Layouts<'_>) -> Use {
    let Ty::Term(_) = parameter else {
        return Use::Kept;
    };
    match Repr::of(parameter, layouts) {
        Repr::Fixed(size, _) if size > MAX_UNROLLED_COPY_BYTES => Use::Lent,
        Repr::Open(_) => Use::Lent,
        _ => Use::Kept,
    }
}

/// A frame with spares for lanes holds every local.
fn has_vectors(function: &Function<'_>, layouts: &Layouts<'_>) -> bool {
    name_vectors(function.generics.terms.clone())
        || show_lanes(function.parameters.clone(), layouts)
        || show_lanes(function.variables.clone(), layouts)
}

fn show_lanes(types: List<'_, Ty>, layouts: &Layouts<'_>) -> bool {
    for ty in types {
        if shows_lanes(Repr::of(ty, layouts), layouts) {
            return true;
        }
    }
    false
}

/// A smaller value is copied by a few moves.
fn is_large(ty: Ty, layouts: &Layouts<'_>) -> bool {
    let Ty::Term(_) = ty else {
        return false;
    };
    let Some(size) = layouts.size(ty) else {
        return false;
    };
    size > MAX_UNROLLED_COPY_BYTES as u64 && size <= MAX_FIXED_VALUE_BYTES
}

/// Gives up on a function with a scope.
fn follow(function: &Function<'_>, layouts: &Layouts<'_>, uses: &mut Vec<Use>) -> bool {
    let returns_large = is_large(function.result, layouts);
    let result = result_variable(function, layouts);
    let is_generic = function.generics.parameter_count > 0;
    let mut bodies = BodyList::new();
    bodies.push(function.body.clone(), ());
    while let Some((mut body, ())) = bodies.pop() {
        let mut built = None;
        let mut only_returns = false;
        while let Some(statement) = body.next() {
            bodies.enter(&statement, ());
            let before = built;
            built = None;
            let taken = match &statement {
                Statement::Return(Operand::Copy(local)) if returns_large => Some(*local),
                _ if only_returns => None,
                other => stored_whole(other, layouts),
            };
            if before.is_some() && before == taken {
                pair(uses, before);
                continue;
            }
            keep(uses, before);
            match statement {
                Statement::WithWitness(..) => return false,
                Statement::Assign(local, rvalue) => {
                    only_returns = matches!(rvalue, Rvalue::Load(_));
                    bring_in(uses, local);
                    let may_be_away = is_away(uses, local);
                    if !can_build(&rvalue, is_generic) {
                        keep(uses, Some(local));
                    } else if Some(local) != result {
                        built = Some(local);
                    }
                    keep_read(uses, rvalue, may_be_away);
                }
                Statement::Call(local, callee, operands) => {
                    only_returns = false;
                    bring_in(uses, local);
                    if !is_direct(&callee) {
                        keep(uses, Some(local));
                    } else if Some(local) != result {
                        built = Some(local);
                    }
                    keep_all_unless_lent(uses, operands);
                }
                Statement::Bulk(local, _, operands) => {
                    keep(uses, Some(local));
                    keep_all(uses, operands);
                }
                Statement::Return(Operand::Copy(local)) if Some(local) == result => {}
                Statement::ReadConstant(local, ..) => keep(uses, Some(local)),
                Statement::Store(_, value) => keep_unless_lent(uses, value),
                Statement::Return(value) => keep_operand(uses, value),
                _ => {}
            }
        }
        keep(uses, built);
    }
    true
}

/// The first variable stays in the caller's place for the result, if it is as large.
fn result_variable(function: &Function<'_>, layouts: &Layouts<'_>) -> Option<Local> {
    let first = function.variables.clone().next()?;
    match (Repr::of(first, layouts), Repr::of(function.result, layouts)) {
        (Repr::Fixed(a, _), Repr::Fixed(b, _)) if a == b => u32::try_from(
            function.parameters.len(),
        ).ok(),
        _ => None,
    }
}

fn is_direct(callee: &FunctionRef<'_>) -> bool {
    matches!(callee, FunctionRef::Function(_, generic_args) if is_empty(generic_args))
}

/// A load may overlap a store after it, so it is only for a return. A field has to come from a value
/// of a fixed size.
fn can_build(rvalue: &Rvalue<'_>, is_generic: bool) -> bool {
    match rvalue {
        Rvalue::Construct(..) | Rvalue::Intrinsic(Intrinsic::Repeat(_), _) | Rvalue::Load(_) => {
            true
        }
        Rvalue::Extract(..) => !is_generic,
        _ => false,
    }
}

/// The local that this statement stores right behind a pointer.
fn stored_whole(statement: &Statement<'_>, layouts: &Layouts<'_>) -> Option<Local> {
    match statement {
        Statement::Store(place, Operand::Copy(local)) if is_whole(place, layouts) => Some(*local),
        _ => None,
    }
}

fn is_whole(place: &Place<'_>, layouts: &Layouts<'_>) -> bool {
    matches!(place.pointer, Operand::Copy(_))
        && place.projections.len() == 0
        && layouts.size(place.ty).is_some()
}

/// Only these read a value that isn't a scalar.
fn keep_read(uses: &mut Vec<Use>, rvalue: Rvalue<'_>, may_be_away: bool) {
    match rvalue {
        Rvalue::Operand(value) | Rvalue::Extract(value, ..) | Rvalue::VariantOf(value) => {
            keep_unless_lent(uses, value)
        }
        Rvalue::Construct(_, _, operands) if !may_be_away => keep_all_unless_lent(uses, operands),
        Rvalue::Construct(_, _, operands) | Rvalue::Intrinsic(_, operands) => {
            keep_all(uses, operands)
        }
        _ => {}
    }
}

fn keep_all_unless_lent(uses: &mut Vec<Use>, operands: List<'_, Operand>) {
    for operand in operands {
        keep_unless_lent(uses, operand);
    }
}

fn keep_unless_lent(uses: &mut Vec<Use>, operand: Operand) {
    if let Operand::Copy(local) = operand
        && !is_lent(uses, local)
    {
        keep(uses, Some(local));
    }
}

/// A parameter that is assigned needs a place of its own.
fn bring_in(uses: &mut Vec<Use>, local: Local) {
    if is_lent(uses, local) {
        keep(uses, Some(local));
    }
}

fn is_lent(uses: &[Use], local: Local) -> bool {
    matches!(uses.get(local as usize), Some(Use::Lent))
}

fn is_away(uses: &[Use], local: Local) -> bool {
    matches!(uses.get(local as usize), Some(Use::Unseen | Use::Paired))
}

fn keep_all(uses: &mut Vec<Use>, operands: List<'_, Operand>) {
    for operand in operands {
        keep_operand(uses, operand);
    }
}

fn keep_operand(uses: &mut Vec<Use>, operand: Operand) {
    if let Operand::Copy(local) = operand {
        keep(uses, Some(local));
    }
}

fn keep(uses: &mut Vec<Use>, local: Option<Local>) {
    if let Some(local) = local
        && let Some(it) = uses.get_mut(local as usize)
    {
        *it = Use::Kept;
    }
}

fn pair(uses: &mut Vec<Use>, local: Option<Local>) {
    if let Some(local) = local
        && let Some(it) = uses.get_mut(local as usize)
        && *it == Use::Unseen
    {
        *it = Use::Paired;
    }
}
