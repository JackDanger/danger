// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs the specializer on each function that isn't generic, and on the instances that turn up.

use crate::harness::Tested;
use base::{ItemId, Name};
use flat::Backend;
use limits::CompilationConfig;
use mir::PackedFunction;
use object::Code;
use specializer::{
    DEFAULT_FUEL, Declared, Defined, Hint, Library, Policy, Session, Shelf, Written,
};
use std::collections::HashMap;
use test_programs::Program;

/// A function whose machine code is added to `done` keeps only its header.
pub fn program(
    original: &Program,
    tested: Tested,
    done: &mut HashMap<ItemId, Code>,
) -> Option<Program> {
    let (name, mut shelf) = (Name::new("item"), Shelf::new());
    for (id, declaration) in &original.declarations {
        shelf.declare(
            *id,
            Declared {
                name: &name,
                declaration,
            },
        );
    }
    for (id, function) in &original.functions {
        shelf.define(
            *id,
            Defined {
                name: &name,
                header: None,
                body: Some(function),
                hint: if tested.is_inlined(*id) {
                    Hint::Inline
                } else {
                    Hint::Never
                },
                is_generic: function.get().generics.parameter_count > 0,
            },
        );
    }

    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let (root, policy) = (ItemId::root("vectors"), Policy::new(DEFAULT_FUEL));
    let mut session = Session::new(root, &library, policy);
    let (mut backend, mut functions) = (Backend::new(), Vec::new());
    for (id, function) in &original.functions {
        let is_generic = function.get().generics.parameter_count > 0;
        let written = if tested.has(*id) && !is_generic {
            session.function(*id).ok()
        } else {
            None
        };
        let new = match written {
            Some(mut written) => compile(*id, &mut written, &mut backend, done),
            None => function.clone(),
        };
        functions.push((*id, new));

        while let Some(instance) = session.next_instance() {
            let mut written = session.write().ok()?;
            let new = compile(instance.id, &mut written, &mut backend, done);
            functions.push((instance.id, new));
        }
    }
    Some(Program {
        functions,
        declarations: original.declarations.clone(),
    })
}

fn compile(
    id: ItemId,
    written: &mut Written<'_, '_>,
    backend: &mut Backend,
    done: &mut HashMap<ItemId, Code>,
) -> PackedFunction {
    if let Some(machine) = backend.compile_code(written) {
        done.insert(id, machine);
        return written.header();
    }
    written.pack()
}
