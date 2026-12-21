// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds to antt's errors about a name or an import what only Rattle knows of it.

use crate::Error;
use base::ItemId;
use types::{ItemKind, Items};

#[never_panics]
pub fn explain(mut errors: Vec<Error>, items: &Items) -> Vec<Error> {
    for error in &mut errors {
        if let Error::Antt(antt::Error::Rejected { message, .. }) = error {
            if let Some((name, module)) = missing_import(message) {
                let advice =
                    format!("\nimport it by `from {module} use {name}`, which source puts in `ghost {{ .. }};`");
                message.push_str(&advice);
            } else if let Some(name) = hidden_type(message, items) {
                message.push_str(&format!("\n`{name}` is a variant, so the type is `{name}-Type`"));
            } else if message.contains("the value of `LetBind::Arguments` does not apply") {
                // In `M N + 1`, the operator took the module for an operand.
                *message = String::from(
                    "put an import's argument in parentheses if it has an operator",
                );
            }
        }
    }
    errors
}

/// A name that goals and the library's contracts have, but the prelude lacks, with its module.
#[never_panics]
fn missing_import(message: &str) -> Option<(&str, &'static str)> {
    let (before, _) = message.split_once("` is not in scope")?;
    let name = before.strip_prefix("`")?;
    let module = match name {
        "get_elem?" | "replicate" | "set" => "native.List",
        "map" => "std.List",
        "none" | "some" => "std.Option",
        "suc" => "Prim.Native.Nat",
        _ => return None,
    };
    Some((name, module))
}

/// A name that a crate has for a type and for a variant, if antt found the variant where it may have wanted a type.
#[never_panics]
fn hidden_type<'a>(message: &str, items: &'a Items) -> Option<&'a str> {
    if !message.contains("expected a type")
        && !message.contains("is checked against `Type")
        && !message.contains("needs its type here")
    {
        return None;
    }

    for item in items.all() {
        let ItemKind::Type(it) = item.kind() else {
            continue;
        };
        for variant in it.variants() {
            let name = variant.name();
            if it.is_enum()
                && message
                    .split(|it: char| "`. ".contains(it))
                    .any(|it| it == name)
                && let Some(other) = items.find(ItemId::root(item.path().first()).child(name))
                && matches!(other.kind(), ItemKind::Type(_))
            {
                return Some(name);
            }
        }
    }
    None
}
