// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether inlining a function frees what its caller lends to it.

use crate::reads::add_mentions;
use crate::table::Table;
use mir::{Body, Function, List, Local, Operand, Preorder, Rvalue, Statement, Ty};
use std::collections::HashSet;

/// Whether an address that it is given goes on to a call, or into memory.
pub fn hands_on(function: &Function<'_>) -> bool {
    let mut lent = addresses(function.parameters.clone());
    let mut walk = Preorder::new(function.body.clone(), ());
    while let Some(statement) = &walk.next_untagged() {
        match statement {
            Statement::Assign(target, value) if keeps(value, &lent) => {
                lent.insert(*target);
            }
            Statement::Store(_, value) if is_lent(*value, &lent) => return true,
            Statement::Call(_, _, operands) if has_lent(operands.clone(), &lent) => return true,
            _ => walk.enter(statement, ()),
        }
    }
    false
}

fn addresses(parameters: List<'_, Ty>) -> HashSet<Local> {
    let (mut lent, mut local) = (HashSet::new(), 0u32);
    for ty in parameters {
        if matches!(ty, Ty::RawPointer | Ty::NonNull | Ty::Term(_)) {
            lent.insert(local);
        }
        local = local.wrapping_add(1);
    }
    lent
}

fn keeps(value: &Rvalue<'_>, lent: &HashSet<Local>) -> bool {
    match value {
        Rvalue::Operand(it) | Rvalue::Cast(_, _, it) | Rvalue::Extract(it, _, _) => {
            is_lent(*it, lent)
        }
        Rvalue::AddressOf(place) => is_lent(place.pointer, lent),
        Rvalue::Construct(_, _, fields) | Rvalue::Intrinsic(_, fields) => {
            has_lent(fields.clone(), lent)
        }
        _ => false,
    }
}

fn has_lent(operands: List<'_, Operand>, lent: &HashSet<Local>) -> bool {
    for operand in operands {
        if is_lent(operand, lent) {
            return true;
        }
    }
    false
}

fn is_lent(operand: Operand, lent: &HashSet<Local>) -> bool {
    matches!(operand, Operand::Copy(local) if lent.contains(&local))
}

/// Whether the body never names the first local, as a method that has no use for its receiver.
pub fn ignores_first(body: Body<'_>) -> bool {
    let (mut walk, mut named) = (Preorder::new(body, ()), Table::new());
    while let Some(statement) = &walk.next_untagged() {
        add_mentions(statement, &mut named);
        walk.enter(statement, ());
    }
    !named.as_slice().contains(&0)
}
