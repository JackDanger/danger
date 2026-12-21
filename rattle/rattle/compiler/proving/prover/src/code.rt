// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Defines a crate's MIR in antt.

pub mod clashes;
mod written;

use crate::Contracts;
use antt::{Module, Term};
use base::Name;
use codegen::Named;
use goals::{Declared, Library};
use mir::{Declaration, PackedDeclaration, PackedFunction};
use quote::constructor;
pub use written::{declaration_label, function_label, write_code};

/// `core::mem::replace` becomes `mem-replace`.
///
/// A function may have a module's name, and every function has a `NAME-uses`. So `m::uses` becomes
/// `m-uses-item-1`, which no path gives. An impl's or a block's name has a dash, so no function has it.
///
/// `low::extern-f` keeps its crate, since the crate that defines it may define another's `f` too.
#[never_panics]
pub fn antt_name(name: &Name) -> String {
    let path = name.as_str();
    let below = path.split_once("::").map_or(path, |(_, below)| below);
    if path.contains("::extern-") {
        path.replace("::", "-")
    } else if below == "_" {
        String::from("const-_")
    } else if let Some(parent) = below.strip_suffix("::uses")
        && !parent
            .rsplit_once("::")
            .map_or(parent, |(_, last)| last)
            .contains('-')
    {
        format!("{}-item-1", below.replace("::", "-"))
    } else {
        below.replace("::", "-")
    }
}

#[never_panics]
pub fn define_function(generated: &mut Module, function: &Named<PackedFunction>) {
    generated.define(
        &antt_name(function.name()),
        constructor("Function"),
        quote::quote_function(function.item()),
        None,
    );
}

#[never_panics]
pub fn define_declaration(generated: &mut Module, declaration: &Named<PackedDeclaration>) {
    let (ty, term) = quote_declaration(declaration.item());
    generated.define(&antt_name(declaration.name()), constructor(ty), term, None);
}

/// The name under which the crate's contracts define one of its declarations, if they do.
#[never_panics]
pub fn name_in_contracts(
    krate: &str,
    contracts: &[Contracts],
    declaration: &Named<PackedDeclaration>,
) -> Option<String> {
    let own = contracts.iter().find(|it| it.krate() == krate)?;
    let public = own.declarations().declaration(declaration.id())?;

    // Contracts that are older than the source may have another declaration under the same id.
    if !public.item().is_same(declaration.item()) {
        return None;
    }
    Some(antt_name(public.name()))
}

/// One of the crate's own declarations. Its theorem defines those that its contracts don't.
#[never_panics]
pub fn own_declaration(
    krate: &str,
    contracts: &[Contracts],
    declaration: &Named<PackedDeclaration>,
) -> Declared {
    let id = declaration.id();
    match name_in_contracts(krate, contracts, declaration) {
        Some(name) => Declared::new(id, krate, Library::Mir, name),
        None => Declared::new(id, krate, Library::Src, antt_name(declaration.name())),
    }
}

/// The name of its type in `Syntax`, and its term.
#[never_panics]
pub fn quote_declaration(declaration: &PackedDeclaration) -> (&'static str, Term) {
    match declaration.get() {
        Declaration::Type(it) => ("TypeDefinition", quote::quote_type_definition(it)),
        Declaration::Impl(it) => ("Impl", quote::quote_impl(it)),
        Declaration::ThreadLocal(it) => ("ThreadLocal", quote::quote_thread_local(it)),
        Declaration::Static(it) => ("Static", quote::quote_static(it)),
    }
}
