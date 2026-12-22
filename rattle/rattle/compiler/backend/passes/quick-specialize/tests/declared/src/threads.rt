// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is laid out first depends on the threads, and the code mustn't.

use limits::CompilationConfig;
use pool::Pool;
use specializer::{DEFAULT_FUEL, Policy};

pub fn report_all(pool: &Pool) {
    let proved = specializer_programs::with_large_copies();
    let unproved = whole_programs::with_large_copies(pool);
    for (program, same) in proved.iter().zip(&unproved) {
        println!(
            "{}: the same on any number of threads {}, and with no verdict {}",
            program.name,
            is_same(
                |pool| crate::build(program, DEFAULT_FUEL, true, pool).map(|it| it.bytes.to_vec())
            ),
            is_same(|pool| object_of(same, pool))
        );
    }
}

fn is_same(build: impl Drop + Fn(&Pool) -> Option<Vec<u8>>) -> bool {
    let first = build(&Pool::new(1));
    first.is_some()
        && [2, 8]
            .iter()
            .all(|threads| build(&Pool::new(*threads)) == first)
}

fn object_of(program: &whole_programs::Program, pool: &Pool) -> Option<Vec<u8>> {
    let (policy, limits) = (
        Policy::with_exposed(DEFAULT_FUEL),
        CompilationConfig::default(),
    );
    let compiled = objects::specialize_program(
        "app",
        &program.bodies,
        &[],
        policy,
        limits,
        pool,
    ).ok()?;
    Some(compiled.object.to_chunks(pool).ok()?.concat())
}
