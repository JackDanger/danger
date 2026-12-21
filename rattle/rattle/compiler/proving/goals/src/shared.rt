// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's methods that are its trait's default bodies. MIR names the default, where a proof uses the
//! contract of the impl's method.

use crate::mentions::in_impl;
use base::ItemId;
use mir::{
    AllStatements, Function, FunctionRef, GenericArg, Generics, Impl, Rvalue, Statement, Term,
};
use types::{ItemKind, Items, Owner};

/// What such a method names, in place of any MIR: the default and its own impl.
pub fn in_shared_method(items: &Items, method: ItemId, found: &mut Vec<ItemId>) {
    if let Some(default) = items.shared_default(method)
        && let Some(item) = items.find(method)
        && let ItemKind::Function(signature) = item.kind()
        && let Owner::Impl(owner) = signature.owner()
    {
        found.push(owner);
        found.push(default);
    }
}

/// The impl's method that this function stands for.
fn method_for(items: &Items, implementation: ItemId, default: ItemId) -> Option<ItemId> {
    let method = implementation.child(items.find(default)?.name());
    if items.shared_default(method)? == default {
        Some(method)
    } else {
        None
    }
}

/// Like [`in_impl`], with the impl's own methods.
pub fn cited_by_impl(items: &Items, id: ItemId, implementation: Impl<'_>, found: &mut Vec<ItemId>) {
    let mut named = Vec::new();
    in_impl(implementation, &mut named);
    for it in named {
        found.push(method_for(items, id, it).unwrap_or(it));
    }
}

/// The impl and its method, if a function with these generics calls such a method of a known impl.
pub(crate) fn shared_call(
    items: &Items,
    generics: &Generics<'_>,
    callee: &FunctionRef<'_>,
) -> Option<(ItemId, ItemId)> {
    let FunctionRef::Method(GenericArg::Known(witness), trait_id, index, _) = callee else {
        return None;
    };
    let position = witness.checked_sub(generics.parameter_count)?;
    let Term::Impl(owner, _) = generics.terms.clone().nth(position as usize)? else {
        return None;
    };
    let ItemKind::Trait(of) = items.find(*trait_id)?.kind() else {
        return None;
    };

    let declared = *of.methods().get(*index as usize)?;
    Some((owner, method_for(items, owner, declared)?))
}

/// Adds each such method that a function calls or points to, and returns their impls.
pub(crate) fn add_shared_calls(
    items: &Items,
    function: Function<'_>,
    found: &mut Vec<ItemId>,
) -> Vec<ItemId> {
    let Function { generics, body, .. } = function;
    let mut impls = Vec::new();
    for statement in AllStatements::new(body) {
        if let Statement::Call(_, callee, _)
        | Statement::Assign(_, Rvalue::FunctionPointer(callee)) = &statement
            && let Some((owner, method)) = shared_call(items, &generics, callee)
        {
            found.push(method);
            impls.push(owner);
        }
    }
    impls
}
