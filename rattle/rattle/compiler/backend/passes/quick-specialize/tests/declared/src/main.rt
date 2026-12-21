// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds programs that call through `dyn`s and pointers, with copies behind the descriptors, into the
//! folder that the argument names. `runs` says how each has to end, which is as it does without them.

mod large;
mod threads;

use limits::CompilationConfig;
use pool::Pool;
use specializer::{DEFAULT_FUEL, Policy};
use specializer_programs::{Program, larger, with_scopes, with_thread_locals, written};
use specializing::Built;

const NAMES: [&str; 6] = [
    "queue",
    "writers",
    "calculator",
    "ledger",
    "pipeline",
    "routes",
];

fn main() {
    let pool = Pool::new(2);
    let mut programs = written();
    programs.append(&mut with_thread_locals());
    programs.append(&mut larger());
    for program in programs
        .iter()
        .filter(|it| NAMES.contains(&it.name.as_str()))
    {
        for (name, fuel) in [("usual", DEFAULT_FUEL), ("low", 6)] {
            report(&format!("{}-{}", program.name, name), program, fuel, &pool);
        }
        let shared = build(program, 0, true, &pool).map(|it| it.declared);
        println!("{}: declared with no fuel {:?}", program.name, shared);
    }
    large::report_all(&pool);
    threads::report_all(&pool);
    for program in &with_scopes() {
        let built = build(program, DEFAULT_FUEL, true, &pool);
        let is_saved = built.is_some_and(|it| save(&program.name, &it.bytes.to_vec()));
        println!("{}: saved {}", program.name, is_saved);
    }
}

fn report(file: &str, program: &Program, fuel: u32, pool: &Pool) {
    let (Some(plain), Some(buying)) = (
        build(program, fuel, false, pool),
        build(program, fuel, true, pool),
    ) else {
        return println!("{}: not built", file);
    };
    eprintln!(
        "{}: declared {}, started {}, bytes {} against {}",
        file,
        buying.declared,
        started(&buying),
        buying.bytes.len(),
        plain.bytes.len()
    );
    println!(
        "{}: saved {}, starts some {}, and none unless it buys {}",
        file,
        save(file, &buying.bytes.to_vec()),
        buying.declared > 0 && started(&buying) > 0,
        plain.declared == 0 && started(&plain) == 0
    );
}

/// How many symbols belong to the slots of the recipes that `main`'s thunk follows.
fn started(built: &Built) -> usize {
    let bytes = built.bytes.to_vec();
    let names = bytes.split(|byte| *byte == 0);
    names.filter(|it| it.starts_with(b"_declare_copy")).count()
}

fn build(program: &Program, fuel: u32, buys_exposed: bool, pool: &Pool) -> Option<Built> {
    let policy = Policy {
        buys_exposed,
        ..Policy::new(fuel)
    };
    let outcome = specializing::build(
        &program.units,
        &program.hints,
        &[],
        program.main,
        policy,
        CompilationConfig::default(),
        codegen::runtime_config(),
        pool,
    );
    if let Err(error) = &outcome {
        eprintln!("{}: {:?}", program.name, error);
    }
    outcome.ok()
}

fn save(file: &str, bytes: &[u8]) -> bool {
    let Some(folder) = std::env::args().nth(1) else {
        return false;
    };
    std::fs::write(&format!("{}/{}", folder, file), bytes).is_ok()
}
