// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fuzzer's programs.

use crate::Program;
use base::{ItemId, Name};
use codegen::{Named, Unit};
use specializer::Hint;
use test_programs::{FIRST_DENSE_SEED, FIRST_O3_SEED, Fixed, generate};

/// From each of two seeds on.
const PROGRAMS: u64 = 8;

pub fn generated() -> Vec<Program> {
    let mut programs = Vec::new();
    for first in [FIRST_O3_SEED, 2 * FIRST_DENSE_SEED] {
        for seed in first..first + PROGRAMS {
            programs.push(program_of(seed));
        }
    }
    programs
}

fn program_of(seed: u64) -> Program {
    let (program, name) = (generate(seed), Name::new("item"));
    let (mut functions, mut declarations, mut hints) = (Vec::new(), Vec::new(), Vec::new());
    for (id, function) in &program.functions {
        functions.push(Named::new(*id, name.clone(), function.clone()));
        hints.push((*id, hint_for(*id, seed)));
    }
    for (id, declaration) in &program.declarations {
        declarations.push(Named::new(*id, name.clone(), declaration.clone()));
    }
    Program {
        name: format!("generated-{}", seed),
        units: vec![Unit::new(functions, declarations)],
        hints,
        main: Fixed::Main.id(),
    }
}

fn hint_for(id: ItemId, seed: u64) -> Hint {
    [Hint::Inline, Hint::Never, Hint::Unmarked][((seed / 7 + id.to_bits()) % 3) as usize]
}
