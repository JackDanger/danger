// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles test programs with every operator on floats by the flat backend, into the folder that
//! the argument names. `runs` says that each has to agree with the interpreter.

use base::ItemId;
use layout::Layouts;
use mir::Function;
use test_programs::{Backend, FIRST_O3_SEED, executable, is_tested, samples, save};
use x64_backend::{Compiled, Signatures};

const RETURNING: usize = 12;

const LEAST_COMPILED: u64 = 870;

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    compiled: u64,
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
        if !is_tested(id) || function.generics.parameter_count > 0 {
            return None;
        }
        let compiled = self.backend.compile(id, function, layouts, signatures);
        self.compiled += compiled.is_some() as u64;
        self.declined += compiled.is_none() as u64;
        compiled
    }
}

fn main() {
    let mut flat = Flat {
        backend: flat::Backend::new(),
        compiled: 0,
        declined: 0,
    };
    for sample in samples(FIRST_O3_SEED, RETURNING, 0) {
        save(&sample.name, executable(&sample.program, true, &mut flat));
    }
    eprintln!("compiled {} declined {}", flat.compiled, flat.declined);
    println!(
        "compiled is at least {}: {}",
        LEAST_COMPILED,
        flat.compiled >= LEAST_COMPILED
    );
}
