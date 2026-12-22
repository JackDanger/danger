// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a crate asks of its host for each system call that it makes.

use crate::linking;
use antt::Term;
use mir::SystemCall;
use quote::quote_system_call;
use types::{Implementation, Item, ItemKind, Items};

pub(crate) fn find_declarations(items: &Items) -> Vec<&Item> {
    let mut declarations = Vec::new();
    for item in items.all() {
        if declared_call(item).is_some() {
            declarations.push(item);
        }
    }
    declarations
}

/// The logic's list of uses for the call with this name, if the item declares it.
pub(crate) fn uses_for(declaration: &Item, name: &[u8]) -> Option<Term> {
    if declared_call(declaration)? != name {
        return None;
    }
    Some(linking("system_call_uses").apply(quote_system_call(SystemCall::new(name))))
}

fn declared_call(item: &Item) -> Option<&[u8]> {
    if let ItemKind::Function(signature) = item.kind()
        && let Implementation::SystemCall(name) = signature.implementation()
    {
        Some(name.as_str().as_bytes())
    } else {
        None
    }
}
