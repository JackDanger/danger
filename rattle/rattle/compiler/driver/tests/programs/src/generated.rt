// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fuzzer's programs. Each prints `y` and returns 0 if it agrees with the interpreter.

use crate::Program;
use base::{ItemId, Name};
use mir_library::{Bodies, Declared, Defined, Hint, Source};
use test_programs::{Fixed, samples};

/// The first programs from this seed on that return.
pub fn generated(first_seed: u64, count: usize) -> Vec<Program> {
    let mut programs = Vec::new();
    for sample in samples(first_seed, count, 0) {
        let mut program = Program::new(&sample.name, Fixed::Main.id());
        if program
            .add_below("app", bodies_of(&sample.program))
            .is_some()
        {
            programs.push(program);
        }
    }
    programs
}

fn bodies_of(program: &test_programs::Program) -> Bodies {
    let (mut functions, mut declarations) = (Vec::new(), Vec::new());
    for (id, function) in &program.functions {
        functions.push(Defined {
            id: *id,
            name: name_of(*id),
            header: None,
            source: Some(Source::new(function.clone(), hint_for(*id))),
        });
    }
    for (id, declaration) in &program.declarations {
        declarations.push(Declared {
            id: *id,
            name: name_of(*id),
            declaration: declaration.clone(),
        });
    }
    Bodies::new(functions, declarations, vec![Fixed::Main.id()])
}

fn name_of(id: ItemId) -> Name {
    if id == Fixed::Main.id() {
        return Name::new("app::main");
    }
    Name::new(&format!("app::item{}", id.to_bits()))
}

/// Every third function is `inline`.
fn hint_for(id: ItemId) -> Hint {
    if id.to_bits() % 3 == 0 {
        Hint::INLINE
    } else {
        Hint::UNMARKED
    }
}
