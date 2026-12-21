// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles test programs by O3, into the folder that the argument names. `runs` says that each has to
//! agree with the interpreter.

use base::ItemId;
use layout::Layouts;
use mir::Function;
use o3::{Options, Tables};
use test_programs::{
    Backend, Descent, FIRST_O3_SEED, descent, executable, is_tested, samples, save,
};
use x64_backend::{Compiled, Signatures};

const RETURNING: usize = 12;

const TRAPPING: usize = 3;

const LEAST_COMPILED: u64 = 1740;

/// The most bytes in each recursion's frame, which is about half as much again as it has.
const FRAMES: [(Descent, u64); 5] = [
    (Descent::Words, 168),
    (Descent::Promoted, 168),
    (Descent::Lent, 120),
    (Descent::ByValue, 336),
    (Descent::Generic, 336),
];

#[derive(Drop)]
struct O3 {
    tables: &'static mut Tables,
    compiled: u64,
    declined: u64,
}

impl Backend for O3 {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        if !is_tested(id) {
            return None;
        }
        let compiled = o3::compile(
            id,
            function,
            layouts,
            signatures,
            Options::usual(),
            self.tables,
        )
        .ok();
        self.compiled += compiled.is_some() as u64;
        self.declined += compiled.is_none() as u64;
        compiled
    }
}

fn main() {
    let mut backend = O3 {
        tables: zeroed(),
        compiled: 0,
        declined: 0,
    };
    for (shape, most_frame_bytes) in FRAMES {
        if let Some(program) = descent(shape, most_frame_bytes) {
            save(shape.name(), executable(&program, true, &mut backend));
        }
    }
    println!("declined in recursions: {}", backend.declined);

    backend.compiled = 0;
    for sample in samples(FIRST_O3_SEED, RETURNING, TRAPPING) {
        save(
            &sample.name,
            executable(&sample.program, true, &mut backend),
        );
    }
    eprintln!(
        "compiled {} declined {}",
        backend.compiled, backend.declined
    );
    let is_enough = backend.compiled >= LEAST_COMPILED;
    println!("compiled is at least {}: {}", LEAST_COMPILED, is_enough);
}

fn zeroed() -> &'static mut Tables {
    Box::leak(Box::new(
        o3_worker::zeroed::tables().expect("room for the tables"),
    ))
}
