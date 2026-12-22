// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles test programs by the flat backend, from MIR and from the specializer's code, into the
//! folder that the argument names. `runs` says that each has to agree with the interpreter.

mod specialized;

use base::ItemId;
use layout::Layouts;
use mir::Function;
use object::Code;
use std::collections::HashMap;
use tables::Slots;
use test_programs::{
    Backend, Descent, FIRST_DENSE_SEED, Program, descent, executable, is_tested, samples, save,
};
use x64_backend::{Compiled, Signatures};

const FIRST_SPECIALIZED_SEED: u64 = 2 * FIRST_DENSE_SEED;

/// The other programs that trap overflow.
const PANICKING_SEED: u64 = FIRST_DENSE_SEED + 59;

/// For each of the two ways.
const RETURNING: usize = 6;

const TRAPPING: usize = 2;

const LEAST_FROM_MIR: u64 = 270;

const LEAST_FROM_CODE: u64 = 255;

/// The most bytes in each recursion's frame, which is about half as much again as it has.
const FRAMES_FROM_MIR: [(Descent, u64); 4] = [
    (Descent::Words, 168),
    (Descent::Promoted, 72),
    (Descent::Lent, 144),
    (Descent::ByValue, 456),
];

const FRAMES_FROM_CODE: [(Descent, u64); 6] = [
    (Descent::Words, 168),
    (Descent::Promoted, 72),
    (Descent::Lent, 144),
    (Descent::ByValue, 360),
    (Descent::Chained, 552),
    (Descent::Generic, 336),
];

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    /// What has been compiled from the specializer's code.
    done: HashMap<ItemId, Code>,
    from_mir: u64,
    from_code: u64,
    /// Generic functions don't count.
    declined: u64,
}

impl Backend for Flat {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        if let Some(code) = self.done.remove(&id) {
            self.from_code += 1;
            return Some(Compiled {
                code,
                slots: Slots::new(),
            });
        }
        if !is_tested(id) || function.generics.parameter_count > 0 {
            return None;
        }
        let compiled = self.backend.compile(id, function, layouts, signatures);
        self.from_mir += compiled.is_some() as u64;
        self.declined += compiled.is_none() as u64;
        compiled
    }
}

impl Flat {
    fn new() -> Flat {
        Flat {
            backend: flat::Backend::new(),
            done: HashMap::new(),
            from_mir: 0,
            from_code: 0,
            declined: 0,
        }
    }

    fn save_from_mir(&mut self, name: &str, program: &Program) {
        save(&format!("mir-{}", name), executable(program, true, self));
    }

    fn save_from_code(&mut self, name: &str, program: &Program, seed: u64) {
        if let Some(program) = specialized::program(program, seed, &mut self.done) {
            save(&format!("code-{}", name), executable(&program, true, self));
        }
    }
}

fn main() {
    let mut deep = Flat::new();
    for (shape, most_frame_bytes) in FRAMES_FROM_MIR {
        if let Some(program) = descent(shape, most_frame_bytes) {
            deep.save_from_mir(shape.name(), &program);
        }
    }
    deep.from_mir = 0;
    for (shape, most_frame_bytes) in FRAMES_FROM_CODE {
        if let Some(program) = descent(shape, most_frame_bytes) {
            deep.save_from_code(shape.name(), &program, 0);
        }
    }
    println!("declined in recursions: {}", deep.declined + deep.from_mir);

    let mut plain = Flat::new();
    for sample in samples(FIRST_DENSE_SEED, RETURNING, TRAPPING) {
        plain.save_from_mir(&sample.name, &sample.program);
    }
    at_least("from MIR", plain.from_mir, LEAST_FROM_MIR);

    let mut direct = Flat::new();
    for sample in samples(FIRST_SPECIALIZED_SEED, RETURNING, TRAPPING) {
        direct.save_from_code(&sample.name, &sample.program, sample.seed);
    }
    at_least("from code", direct.from_code, LEAST_FROM_CODE);

    let mut panicking = Flat::new();
    for sample in samples(PANICKING_SEED, 0, 1) {
        panicking.save_from_mir("panics", &sample.program);
    }
    println!("declined in panics: {}", panicking.declined);
}

fn at_least(name: &str, found: u64, bound: u64) {
    eprintln!("compiled {} {}", name, found);
    println!(
        "compiled {} is at least {}: {}",
        name,
        bound,
        found >= bound
    );
}
