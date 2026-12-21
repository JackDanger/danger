// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whole programs as MIR, for tests of what comes after the front end.

mod generated;
mod written;

use base::ItemId;
use codegen::{Named, Unit};
pub use generated::generated;
use mir_library::Bodies;
pub use written::{
    cold, deep, exposed, fetches, fixed, larger, pointing, uncalled, with_kernel,
    with_large_copies, with_many_parts, with_scopes, with_thread_locals, without_core, written,
};

/// How the names of the standard library's functions begin.
pub const STANDARD: [&str; 7] = [
    "core::", "os::", "access::", "heap::", "global::", "alloc::", "std::",
];

/// The same for `fixed`'s programs.
pub const CORE: [&str; 1] = ["core::"];

/// The crate that has `main` is called `app` and comes first. Each crate comes before those below it.
#[derive(Drop)]
pub struct Program {
    pub name: String,
    pub main: ItemId,
    pub crates: Vec<ItemId>,
    pub bodies: Vec<Bodies>,
    pub units: Vec<Unit>,
}

impl Program {
    fn new(name: &str, main: ItemId) -> Program {
        Program {
            name: String::from(name),
            main,
            crates: Vec::new(),
            bodies: Vec::new(),
            units: Vec::new(),
        }
    }

    fn add_below(&mut self, name: &str, bodies: Bodies) -> Option<()> {
        self.crates.push(ItemId::root(name));
        self.units.push(unit_of(&bodies)?);
        self.bodies.push(bodies);
        Some(())
    }
}

fn unit_of(bodies: &Bodies) -> Option<Unit> {
    let (mut functions, mut declarations) = (Vec::new(), Vec::new());
    for it in bodies.functions() {
        let source = it.source.as_ref()?;
        functions.push(Named::new(it.id, it.name.clone(), source.function.clone()));
    }
    for it in bodies.declarations() {
        declarations.push(Named::new(it.id, it.name.clone(), it.declaration.clone()));
    }
    Some(Unit::new(functions, declarations))
}
