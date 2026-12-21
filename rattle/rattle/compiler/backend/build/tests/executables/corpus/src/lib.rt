// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whole programs, and the ways to build them.

use limits::CompilationConfig;
use mir_optimizer::Budget;
use o3_worker::Worker;
use backend::{Config, DEFAULT_FUEL, Scope, compile_crate, executable_from, rewrite_crate};
use pool::Pool;
use test_programs::FIRST_O3_SEED;
use whole_programs::generated;
pub use whole_programs::{
    CORE, Program, STANDARD, exposed, fixed, larger, pointing, uncalled, with_many_parts,
    without_core, written,
};

const GENERATED: usize = 8;

/// The fuzzer's programs for a build at O3.
pub fn fuzzed() -> Vec<Program> {
    generated(FIRST_O3_SEED, GENERATED)
}

#[derive(Clone, Copy)]
pub enum Way {
    Unoptimized,
    AtOnce(Scope),
    /// Each crate is optimized before it is known what the others use.
    Separately,
    /// A verdict's dev build.
    OverOptimizedLibrary,
}

pub fn input_of(program: &Program) -> backend::Program<'_> {
    backend::Program {
        crates: &program.units,
        hints: &program.bodies,
        assembly: &[],
        main: program.main,
        limits: CompilationConfig::default(),
        runtime: codegen::runtime_config(),
    }
}

pub fn build(
    program: &Program,
    way: Way,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> Option<Vec<u8>> {
    let config = match way {
        Way::Unoptimized => Config::baseline(),
        Way::AtOnce(scope) => Config::o3(scope),
        Way::OverOptimizedLibrary => Config::dev_over_optimized_library(DEFAULT_FUEL),
        Way::Separately => return separately(program, workers, pool),
    };
    let built = backend::build(input_of(program), config, workers, pool);
    if let Err(reason) = &built {
        eprintln!("{}: {:?}", program.name, reason);
    }
    Some(built.ok()?.bytes.to_vec())
}

fn separately(program: &Program, workers: &mut Vec<Worker>, pool: &Pool) -> Option<Vec<u8>> {
    let (mut rewrites, mut pieces) = (Vec::new(), Vec::new());
    for (index, id) in program.crates.iter().enumerate() {
        let crates = program.bodies.get(index..)?;
        let rewrite = rewrite_crate(*id, crates, CompilationConfig::default(), budget(), pool)?;
        let own = compile_crate(crates, &rewrite, workers, pool).ok()?;
        pieces.append(&mut own.into_vec());
        rewrites.push(rewrite);
    }

    let linked = codegen::link_pieces(
        pieces,
        program.main,
        CompilationConfig::default(),
        codegen::runtime_config(),
        pool,
    )
    .ok()?;
    Some(
        executable_from(
            &program.units,
            program.main,
            &rewrites,
            CompilationConfig::default(),
            &linked,
        )
        .ok()?
        .to_vec(),
    )
}

pub fn budget() -> Budget {
    Budget::large()
}

pub fn worker() -> Worker {
    Worker::fresh().expect("room for the tables")
}
