// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls, pointers to functions, and returns.

use super::Context;
use crate::call::handing::suits;
use base::ItemId;
use limits::MAX_TERMS;
use mir::{FunctionRef, GenericArg, List, Operand};

/// Whether a recipe can list the generic arguments.
fn is_site(context: &Context<'_>, arguments: &List<'_, GenericArg>) -> bool {
    let parameters = context.generics.parameter_count;
    let terms = context.generics.terms.len();
    if terms > MAX_TERMS as usize || terms + parameters as usize > MAX_TERMS as usize {
        return false;
    }
    let scope = terms + parameters as usize;

    for argument in arguments.clone() {
        let GenericArg::Known(term) = argument else {
            return false;
        };
        if term as usize >= scope {
            return false;
        }
    }
    true
}

pub(super) fn has_descriptor(context: &Context<'_>, function: &FunctionRef<'_>) -> bool {
    match function {
        FunctionRef::Function(_, arguments) => arguments.len() == 0 || is_site(context, arguments),
        FunctionRef::Method(_, _, index, arguments) => arguments.len() > 0 || *index < MAX_TERMS,
        FunctionRef::Indirect(_) => true,
        FunctionRef::IndirectC(_) => false,
    }
}

/// An operand that is too large for its registers would be loaded before it is declined.
fn meets_signature(context: &Context<'_>, id: ItemId, mut operands: List<'_, Operand>) -> bool {
    let Some(signature) = context.signatures.get(id) else {
        return false;
    };
    for &passing in signature.parameters() {
        let Some(operand) = operands.next() else {
            return false;
        };
        if let Some(size) = context.size_of(operand) {
            if !suits(passing, size) {
                return false;
            }
        }
    }
    true
}

pub(super) fn call(
    context: &Context<'_>,
    callee: &FunctionRef<'_>,
    operands: &List<'_, Operand>,
) -> bool {
    match callee {
        FunctionRef::Function(id, arguments) if arguments.len() > 0 => {
            is_site(context, arguments) && meets_signature(context, *id, operands.clone())
        }
        FunctionRef::IndirectC(_) => true,
        other => has_descriptor(context, other),
    }
}

/// A value of more than seven words needs the result's address.
pub(super) fn return_value(context: &Context<'_>, value: Operand) -> bool {
    let Some(shape) = context.layouts.shape(context.returns) else {
        return true;
    };
    match context.size_of(value) {
        Some(size) => size <= 56 || context.layouts.layout(shape).size() > 56,
        None => false,
    }
}
