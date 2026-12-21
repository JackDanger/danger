// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds the programs that the floors measure, into the folder that the argument names. `runs` says
//! what each has to print.

use backend::Scope;
use pool::Pool;
use program_corpus::{Way, build, fixed, worker};

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let (pool, mut workers) = (Pool::new(1), vec![worker()]);
    for program in &fixed(&pool) {
        let way = Way::AtOnce(Scope::WholeProgram);
        let is_written = match build(program, way, &mut workers, &pool) {
            Some(bytes) => std::fs::write(&format!("{}/{}", folder, program.name), &bytes).is_ok(),
            None => false,
        };
        println!("{}: {}", program.name, is_written);
    }
}
