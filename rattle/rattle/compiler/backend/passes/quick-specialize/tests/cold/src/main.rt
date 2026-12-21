// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a program with more instances than memory holds, into the folder that the argument names.
//! Few of them run, and the search for what to buy has to end.

use limits::CompilationConfig;
use pool::Pool;
use specializer::{DEFAULT_FUEL, Policy};

fn main() {
    let (Some(program), Some(folder)) = (specializer_programs::cold(), std::env::args().nth(1))
    else {
        return;
    };
    let outcome = specializing::build(
        &program.units,
        &program.hints,
        &[],
        program.main,
        Policy::with_exposed(DEFAULT_FUEL),
        CompilationConfig::default(),
        codegen::runtime_config(),
        &Pool::new(2),
    );
    match outcome {
        Ok(built) => println!(
            "saved {}, with its fuel {}",
            std::fs::write(&format!("{}/cold", folder), &built.bytes.to_vec()).is_ok(),
            built.versions > 0
        ),
        Err(error) => println!("{:?}", error),
    }
}
