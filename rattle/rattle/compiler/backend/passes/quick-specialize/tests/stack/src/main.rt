// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds programs that need much of the stack, into the folder that the argument names. Each has
//! to fit, with fuel and without.

use limits::CompilationConfig;
use pool::Pool;
use specializer::{DEFAULT_FUEL, Policy};
use specializer_programs::{Program, deep};

fn main() {
    let pool = Pool::new(2);
    for program in &deep() {
        for (name, fuel) in [("usual", DEFAULT_FUEL), ("shared", 0)] {
            let file = format!("{}-{}", program.name, name);
            println!("{}: {}", file, save(&file, program, fuel, &pool));
        }
    }
}

/// With no second try.
fn save(file: &str, program: &Program, fuel: u32, pool: &Pool) -> bool {
    let (units, hints, config) = (&program.units, &program.hints, codegen::runtime_config());
    let Some(folder) = std::env::args().nth(1) else {
        return false;
    };
    match specializing::build(
        units,
        hints,
        &[],
        program.main,
        Policy::with_exposed(fuel),
        CompilationConfig::default(),
        config,
        pool,
    ) {
        Ok(built) => std::fs::write(&format!("{}/{}", folder, file), &built.bytes.to_vec()).is_ok(),
        Err(error) => {
            eprintln!("{}: {:?}", file, error);
            false
        }
    }
}
