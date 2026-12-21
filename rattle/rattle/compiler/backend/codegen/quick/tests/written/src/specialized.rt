// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles a program's functions from the specializer's code.

use base::{ItemId, Name};
use flat::Backend;
use limits::CompilationConfig;
use object::Code;
use specializer::{DEFAULT_FUEL, Defined, Hint, Library, Policy, Session, Shelf};
use std::collections::HashMap;
use test_programs::{Program, is_tested};

/// The program has no declarations and no generic functions. A function whose machine code is
/// added to `done` keeps only its header.
pub fn program(original: &Program, done: &mut HashMap<ItemId, Code>) -> Program {
    let (name, mut shelf) = (Name::new("item"), Shelf::new());
    for (id, function) in &original.functions {
        shelf.define(
            *id,
            Defined {
                name: &name,
                header: None,
                body: Some(function),
                hint: Hint::Never,
                is_generic: false,
            },
        );
    }

    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let (root, policy) = (ItemId::root("written"), Policy::new(DEFAULT_FUEL));
    let mut session = Session::new(root, &library, policy);
    let (mut backend, mut functions) = (Backend::new(), Vec::new());
    for (id, function) in &original.functions {
        let mut new = function.clone();
        if is_tested(*id)
            && let Ok(mut written) = session.function(*id)
            && let Some(machine) = backend.compile_code(&mut written)
        {
            done.insert(*id, machine);
            new = written.header();
        }
        functions.push((*id, new));
    }
    Program {
        functions,
        declarations: Vec::new(),
    }
}
