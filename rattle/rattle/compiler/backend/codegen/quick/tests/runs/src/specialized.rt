// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs the specializer on each function that isn't generic, and on the instances that turn up.

use base::{ItemId, Name};
use flat::Backend;
use limits::CompilationConfig;
use mir::PackedFunction;
use object::Code;
use specializer::{
    DEFAULT_FUEL, Declared, Defined, Hint, Library, Policy, Session, Shelf, Written,
};
use std::collections::HashMap;
use test_programs::{Program, is_tested};

/// A function whose machine code is added to `done` keeps only its header.
pub fn program(original: &Program, seed: u64, done: &mut HashMap<ItemId, Code>) -> Option<Program> {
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
                hint: hint_for(*id, seed),
                is_generic: function.get().generics.parameter_count > 0,
            },
        );
    }

    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let (root, policy) = (ItemId::root("runs"), Policy::new(DEFAULT_FUEL));
    let mut session = Session::new(root, &library, policy);
    let (mut backend, mut functions) = (Backend::new(), Vec::new());
    for (id, function) in &original.functions {
        let written = if is_tested(*id) && function.get().generics.parameter_count == 0 {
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

fn hint_for(id: ItemId, seed: u64) -> Hint {
    if !is_tested(id) {
        return Hint::Never;
    }
    [Hint::Inline, Hint::Never, Hint::Unmarked][((seed / 7 + id.to_bits()) % 3) as usize]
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
