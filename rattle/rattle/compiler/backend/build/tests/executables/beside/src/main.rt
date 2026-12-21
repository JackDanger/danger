// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each proved build still optimizes a program that calls code with no MIR. The executables go in the
//! folder that the argument names.

use base::ItemId;
use codegen::Unit;
use limits::CompilationConfig;
use object::{Definition, Symbol};
use backend::{Config, Scope, compile_crate, rewrite_crate};
use pool::Pool;
use program_corpus::{budget, input_of, worker};
use specializer::{DEFAULT_FUEL, Policy};
use whole_programs::{Program, with_kernel};

/// The value of the sample's `UNREAD`.
const UNREAD: u64 = 0x5eed_0f0f_abcd_1234;

fn main() {
    let pool = Pool::new(1);
    let mut program = with_kernel(&pool).expect("it compiles");
    let kernel = ItemId::root("app").child("kernel");

    let more = code_of(&program, kernel, &pool);

    let (mut units, mut clashes) = (Vec::new(), 0);
    for unit in &program.units {
        clashes += beside::check_ids(&more, unit.functions()).is_err() as usize;
        let mut functions = unit.functions().to_vec();
        functions.retain(|it| it.id() != kernel);
        units.push(Unit::new(functions, unit.declarations().to_vec()));
    }
    program.units = units;
    println!("crates that had its id: {clashes}");

    let input = backend::Program {
        assembly: &more,
        ..input_of(&program)
    };
    let mut workers = vec![worker()];
    for (name, config) in [
        ("one-pass", Config::baseline()),
        ("whole", Config::o3(Scope::WholeProgram)),
        ("crates", Config::o3(Scope::EachCrate)),
    ] {
        let built = backend::build(input, config, &mut workers, &pool).expect("it builds");
        let all = built.optimized > 0 && built.optimized == built.offered;
        report(name, built.rewrites > 0, all, &built.bytes.to_vec());
    }

    // Only a dev build's own stage counts what it changes.
    let built = specializing::build(
        input.crates,
        &[],
        input.assembly,
        input.main,
        Policy::with_exposed(DEFAULT_FUEL),
        input.limits,
        input.runtime,
        &pool,
    )
    .expect("it builds");
    let unhinted = backend::Program {
        hints: &[],
        ..input
    };
    let same = backend::build(unhinted, Config::dev(DEFAULT_FUEL), &mut Vec::new(), &pool);
    assert!(same.expect("it builds").bytes.to_vec() == built.bytes.to_vec());

    let (changed, all) = (built.versions > 0, built.one_pass.is_empty());
    report("fuel", changed, all, &built.bytes.to_vec());
}

fn code_of(program: &Program, function: ItemId, pool: &Pool) -> Vec<Definition> {
    let (crates, limits) = (&program.bodies, CompilationConfig::default());
    let rewrite = rewrite_crate(program.crates[0], crates, limits, budget(), pool).expect(
        "a crate",
    );
    let pieces = compile_crate(crates, &rewrite, &mut Vec::new(), pool);

    let mut found = Vec::new();
    for piece in pieces.expect("it compiles").into_vec() {
        for it in piece.definitions() {
            if it.symbol().key() == Symbol::Function(function).key() {
                found.push(it.clone());
            }
        }
    }
    found
}

fn report(name: &str, changed: bool, all: bool, bytes: &[u8]) {
    let folder = std::env::args().nth(1).expect("it is given");
    std::fs::write(&format!("{folder}/{name}"), bytes).expect("it is written");
    let unread = bytes.windows(8).any(|it| it == UNREAD.to_le_bytes());
    println!("{name}: MIR changed {changed}, all code optimized {all}, unread static kept {unread}");
}
