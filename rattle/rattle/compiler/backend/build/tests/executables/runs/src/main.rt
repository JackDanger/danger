// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds whole programs, into the folder that the argument names. `runs` says what each has to print.

use codegen::Unit;
use o3_worker::Worker;
use backend::{Config, Scope};
use pool::Pool;
use program_corpus::{Program, Way, build, input_of, worker, written};

const WHOLE: (&str, Way) = ("whole-o3", Way::AtOnce(Scope::WholeProgram));

const APART: (&str, Way) = ("apart-o3", Way::AtOnce(Scope::EachCrate));

const SEPARATE: (&str, Way) = ("separate-o3", Way::Separately);

const UNOPTIMIZED: (&str, Way) = ("baseline", Way::Unoptimized);

const ALSO_APART: [&str; 3] = ["queue", "separate", "vec"];

const UNPROVED: &str = "std::sync::mutex::condvar::impl-Condvar::";

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let (pool, mut workers) = (Pool::new(1), vec![worker()]);

    for program in &written(&pool) {
        let name = program.name.as_str();
        for (way_name, way) in builds(name) {
            let file = format!("{}-{}", name, way_name);
            let is_written = match build(program, way, &mut workers, &pool) {
                Some(bytes) => std::fs::write(&format!("{}/{}", folder, file), &bytes).is_ok(),
                None => false,
            };
            println!("{}: {}", file, is_written);
        }
        if name == "queue" {
            let is_rewritten = is_rewritten_without(UNPROVED, program, &mut workers, &pool);
            println!(
                "queue, with only what is proved: rewritten {}",
                is_rewritten
            );
        }
    }
}

/// A verdict has the bodies of all functions, and the theorems of some.
fn is_rewritten_without(
    module: &str,
    program: &Program,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> bool {
    let mut proved = Vec::new();
    for unit in &program.units {
        let mut functions = unit.functions().to_vec();
        functions.retain(|it| !it.name().as_str().starts_with(module));
        proved.push(Unit::new(functions, unit.declarations().to_vec()));
    }
    let input = backend::Program {
        crates: &proved,
        ..input_of(program)
    };
    let built = backend::build(input, Config::o3(Scope::EachCrate), workers, pool);
    built.is_ok_and(|it| it.rewrites > 0)
}

fn builds(name: &str) -> Vec<(&'static str, Way)> {
    let mut all = vec![WHOLE];
    if ALSO_APART.contains(&name) {
        all.push(APART);
    }
    match name {
        // `cat` never reaches the thread local that `os` has.
        "cat" | "queue" => all.push(SEPARATE),
        "separate" | "vec" => all.push(UNOPTIMIZED),
        _ => {}
    }
    all
}
