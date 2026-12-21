// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generated programs, cut into crates. Each prints whether it agrees with the interpreter.

use base::{ItemId, Name};
use codegen::{BuildError, Named, Refusal, Unit};
use limits::CompilationConfig;
use pool::Pool;
use specializer::{Hint, Policy};
use specializer_programs::Program;
use test_programs::{Descent, FIRST_DENSE_SEED, Fixed, descent, is_tested, samples};

const RETURNING: usize = 4;

/// More than the recursion needs.
const FRAME_BYTES: u64 = 4096;

const CRATES: usize = 4;

/// Leaves out those that have MIR which no proof covers.
pub fn random(pool: &Pool) -> Vec<Program> {
    let (mut all, config) = (Vec::new(), codegen::runtime_config());
    for sample in samples(FIRST_DENSE_SEED, RETURNING, 0) {
        let it = in_crates(&sample.name, &sample.program, sample.seed);
        let whole = specializing::build(
            &it.units,
            &it.hints,
            &[],
            it.main,
            Policy::with_exposed(0),
            CompilationConfig::default(),
            config,
            pool,
        );
        let is_left_out = matches!(
            whole,
            Err(BuildError::Unproved(_) | BuildError::Refused(_, Refusal::Unsupported))
        );
        if !is_left_out {
            all.push(it);
        }
    }
    all
}

pub fn recursion() -> Option<Program> {
    let program = descent(Descent::Generic, FRAME_BYTES)?;
    Some(in_crates("recursion", &program, 0))
}

/// A function calls those that were generated before it, and `main` is alone.
fn in_crates(name: &str, program: &test_programs::Program, seed: u64) -> Program {
    let (mut crates, mut hints) = (Vec::new(), Vec::new());
    crates.resize_with(CRATES, Vec::new);
    for (index, (id, function)) in program.functions.iter().enumerate() {
        if *id == Fixed::Print.id() {
            crates[0].push(Named::new(*id, name_of(*id), function.clone()));
        } else {
            let share = index * (CRATES - 1) / program.functions.len();
            let height = if *id == Fixed::Main.id() {
                CRATES - 1
            } else {
                share
            };
            crates[height].push(Named::new(*id, name_of(*id), function.clone()));
        }
        hints.push((*id, hint_for(*id, seed)));
    }

    let mut declarations = Vec::new();
    for (id, declaration) in &program.declarations {
        declarations.push(Named::new(*id, name_of(*id), declaration.clone()));
    }
    let mut units = Vec::new();
    for functions in crates {
        units.push(Unit::new(functions, std::mem::take(&mut declarations)));
    }
    units.reverse();
    Program {
        name: String::from(name),
        units,
        hints,
        main: Fixed::Main.id(),
    }
}

fn name_of(id: ItemId) -> Name {
    Name::new(&format!("item{}", id.to_bits()))
}

fn hint_for(id: ItemId, seed: u64) -> Hint {
    if !is_tested(id) {
        return Hint::Never;
    }
    [Hint::Inline, Hint::Never, Hint::Unmarked][((seed / 7 + id.to_bits()) % 3) as usize]
}
