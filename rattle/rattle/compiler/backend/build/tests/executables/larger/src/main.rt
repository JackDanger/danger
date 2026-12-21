// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds the programs of `samples` and some of the fuzzer's, into the folder that the argument
//! names. `runs` says what each has to print.

use backend::{Config, Scope};
use pool::Pool;
use program_corpus::{Program, Way, build, fuzzed, input_of, larger, without_core, worker};

const WHOLE: Way = Way::AtOnce(Scope::WholeProgram);

const APART: Way = Way::AtOnce(Scope::EachCrate);

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let (pool, mut workers) = (Pool::new(1), vec![worker()]);
    let mut save = |program: &Program, name: &str, way: Way| {
        let file = format!("{}-{}", program.name, name);
        let built = build(program, way, &mut workers, &pool);
        let is_written = match built {
            Some(bytes) => std::fs::write(&format!("{}/{}", folder, file), &bytes).is_ok(),
            None => false,
        };
        println!("{}: {}", file, is_written);
    };

    for program in &larger(&pool) {
        save(program, "whole", WHOLE);
        save(program, "apart", APART);
    }
    for program in &fuzzed() {
        save(program, "whole", WHOLE);
    }
    if let Some(program) = &without_core(&pool) {
        save(program, "whole", WHOLE);
        save(program, "apart", APART);
        save(program, "separate", Way::Separately);
        println!("blank falls back: {}", falls_back(program, &pool));
    }
}

/// Whether O3 declines one of its functions.
fn falls_back(program: &Program, pool: &Pool) -> bool {
    let config = Config::o3(Scope::WholeProgram);
    let built = backend::build(input_of(program), config, &mut vec![worker()], pool);
    built.is_ok_and(|it| it.optimized < it.offered)
}
