// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A copy that can't be made, and never runs, costs neither the build nor its fuel.

use crate::save;
use codegen::BuildError;
use limits::CompilationConfig;
use pool::Pool;
use specializer::{DEFAULT_FUEL, Library, Policy};
use specializer_programs::{Program, with_large_copies};
use specializing::{Built, compile_rest, executable_for, link_parts, shelf_of};

pub fn report_all(pool: &Pool) {
    for program in &with_large_copies() {
        if let Err(error) = report(program, pool) {
            println!("{}: {:?}", program.name, error);
        }
    }
}

fn report(program: &Program, pool: &Pool) -> Result<(), BuildError> {
    let built = whole(program, pool)?;
    let bytes = built.bytes.to_vec();
    println!(
        "{}: saved {}, with its fuel {}, declared {}, the same in steps {}",
        program.name,
        save(&program.name, &bytes),
        built.versions > 0,
        built.declared,
        in_steps(program, pool)? == bytes
    );
    Ok(())
}

fn whole(program: &Program, pool: &Pool) -> Result<Built, BuildError> {
    let limits = CompilationConfig::default();
    specializing::build(
        &program.units,
        &program.hints,
        &[],
        program.main,
        Policy::with_exposed(DEFAULT_FUEL),
        limits,
        codegen::runtime_config(),
        pool,
    )
}

fn in_steps(program: &Program, pool: &Pool) -> Result<Vec<u8>, BuildError> {
    let (limits, main) = (CompilationConfig::default(), program.main);
    let shelf = shelf_of(&program.units, &program.hints);
    let library = Library::new(&shelf, Vec::new(), limits);
    let part = compile_rest(main, &library, &[], DEFAULT_FUEL, pool)?;
    let config = codegen::runtime_config();
    let linked = link_parts(vec![part], main, limits, config, pool)?;
    Ok(executable_for(&program.units, main, limits, &linked)?.to_vec())
}
