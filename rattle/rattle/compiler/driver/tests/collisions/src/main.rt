// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Renames a program's items so that their ids collide. `run.sh` runs it, and reads what it prints.


mod build;
mod cases;
mod invert;
mod paths;
mod program;

use cases::Cases;
use pool::Pool;
use program::Program;
use std::process::ExitCode;

const SEEDS: usize = 2000;

fn main() -> ExitCode {
    let words: Vec<String> = std::env::args().collect();
    let [_, library, folder, top, mode, first, step] = words.as_slice() else {
        eprintln!("usage: collisions LIBRARY_FOLDER FOLDER PROGRAM pairs|seeds|outputs FIRST STEP");
        return ExitCode::FAILURE;
    };

    let (mode, first, step) = (mode.as_str(), number(first), number(step).max(1));
    let pool = Pool::new(if mode == "outputs" { 4 } else { 1 });
    let mut cases = Cases::new(library, Program::read(folder, top), &pool);

    if mode == "pairs" {
        for (case, (one, other)) in cases.pairs().iter().enumerate().skip(first).step_by(step) {
            cases.collide(case, one, other, &pool);
        }
    } else if mode == "seeds" {
        for case in (first..SEEDS).step_by(step) {
            cases.scatter(case, &pool);
        }
    } else {
        assert!(cli::disk::write(top, &cases.outputs().concat()).is_ok());
    }
    println!("end");
    ExitCode::SUCCESS
}

fn number(word: &str) -> usize {
    word.parse::<usize>().expect("FIRST and STEP are numbers")
}
