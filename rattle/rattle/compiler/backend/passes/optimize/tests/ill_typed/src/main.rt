// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reaches each place where a pass tests that the types of its input fit.
//!
//! Each program takes a byte. An ill-typed statement would run only for zero, which none is given.

mod cases;
mod items;

use base::ItemId;
use interpreter::{Options, Outcome, Program};
use limits::CompilationConfig;
use mir::Intrinsic;
use mir_library::{Bodies, Library};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::{count_refused, optimize};

const ARGUMENT: u128 = 7;

fn main() {
    let cases = vec![
        ("copy between two types", cases::copies_another_type()),
        ("construct of no variant", cases::builds_no_variant()),
        ("construct of too few fields", cases::builds_too_few()),
        (
            "extract past the type's fields",
            cases::extracts_past_type()
        ),
        (
            "extract past the known fields",
            cases::extracts_past_known()
        ),
        ("call with too many arguments", cases::passes_too_many()),
        ("addr of nothing", cases::miscounts(Intrinsic::Addr)),
        (
            "with_addr of nothing",
            cases::miscounts(Intrinsic::WithAddr)
        ),
        ("call of a refused function", cases::calls_refused()),
        ("place past the fields", cases::steps_past_fields()),
        (
            "valid: copy after a collision",
            cases::copies_after_collision()
        ),
        ("valid: marker of 16 lanes", cases::steps_into_marker(16)),
        (
            "valid: marker of 2^32 lanes",
            cases::steps_into_marker(1 << 32)
        ),
    ];
    let pool = Pool::new(2);
    for (name, program) in cases {
        report(name, program, &pool);
    }
}

fn report(name: &str, program: Bodies, pool: &Pool) {
    let (main, crates) = (ItemId::from_bits(items::MAIN), vec![program]);
    let library = Library::new(&crates, CompilationConfig::default());
    let refused = count_refused(main, &crates[0], &library, Budget::large(), pool);
    let optimized = optimize(main, &crates[0], &library, Budget::large(), pool);
    let (before, after) = (run(&crates[0]), run(&optimized));
    let is_same = before == after;
    println!("{name}: {refused} refused, {before}, same after: {is_same}");
}

fn run(bodies: &Bodies) -> Outcome {
    let mut program = Program::new(CompilationConfig::default());
    for it in bodies.declarations() {
        program.add_declaration(it.id, it.declaration.clone());
    }
    for it in bodies.functions() {
        let source = it.source.as_ref().expect("each function has a body");
        program.add_function(it.id, it.name.as_str(), source.function.clone());
    }
    program
        .run(ItemId::from_bits(items::MAIN), &[ARGUMENT], &Options::new())
        .outcome()
}
