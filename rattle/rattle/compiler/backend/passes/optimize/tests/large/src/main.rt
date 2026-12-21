// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Large functions and long coroutines are still optimized.
//!
//! Each program calls a generic function that returns its argument. No such call may be left in
//! a function that is changed. `short` is `None` for one that stays as it is. Only a large one has to
//! be `lean`, with about as many locals as before.

mod programs;

use base::ItemId;
use interpreter::{Options, Outcome, Program};
use limits::{CompilationConfig, MAX_OPTIMIZED_LABELS};
use mir::{AllStatements, Statement};
use mir_library::{Bodies, Library};
use mir_optimizer::{Budget, rewrite};
use pool::Pool;
use rewritten::count_refused;
use programs::{LARGE, MAIN};

fn main() {
    let cases = vec![
        ("25,000 calls", programs::straight(25_000), 0),
        ("300 labels, from the first", programs::coroutine(300, 0), 0),
        (
            "300 labels, from the 100th",
            programs::coroutine(300, 0),
            100
        ),
        ("100 labels in two loops", programs::coroutine(100, 2), 40),
        (
            "too many labels",
            programs::coroutine(MAX_OPTIMIZED_LABELS + 1, 0),
            0
        ),
        ("too many copies", programs::coroutine(1000, 200), 0),
        ("a split value passed whole", programs::passes_whole(40), 7),
        ("a large recursive function", programs::recursive(30_000), 3),
        ("calls in 100 blocks", programs::nested(12_000, 100), 0),
        ("calls in 1,000 blocks", programs::nested(12_000, 1000), 0),
    ];
    let pool = Pool::new(1);
    for (name, program, argument) in cases {
        report(name, program, argument, &pool);
    }
}

fn report(name: &str, program: Bodies, argument: u128, pool: &Pool) {
    let (main, crates) = (ItemId::from_bits(MAIN), vec![program]);
    let library = Library::new(&crates, CompilationConfig::default());
    let (own, budget) = (&crates[0], Budget::large());
    let refused = count_refused(main, own, &library, budget, pool);
    let result = rewrite(main, own, library.lend(), library.lend(), budget, pool);

    let (mut before, mut after) = (load(own), load(own));
    let (mut size, mut calls, mut locals) = (None, 0, 0);
    for it in result.changed() {
        after.add_function(it.id(), it.name().as_str(), it.item().clone());
        if it.id() == ItemId::from_bits(LARGE) {
            let statements: Vec<_> = AllStatements::new(it.item().get().body).collect();
            size = Some(statements.len());
            locals = it.item().get().variables.len();
            calls = statements.iter().filter(|it| is_call(it)).count();
        }
    }
    let (old, new) = (run(&mut before, argument), run(&mut after, argument));
    let is_short = size.map(|it| it <= programs::written_size(own) * 4 + 100);
    let is_same = old == new;
    let is_lean = locals <= programs::written_locals(own) * 2 + 100;
    println!(
        "{name}: {refused} refused, short: {is_short:?}, lean: {is_lean}, {calls} calls, {old}, same: {is_same}"
    );
}

fn is_call(statement: &Statement<'_>) -> bool {
    matches!(statement, Statement::Call(..))
}

fn load(bodies: &Bodies) -> Program {
    let mut program = Program::new(CompilationConfig::default());
    for it in bodies.declarations() {
        program.add_declaration(it.id, it.declaration.clone());
    }
    for it in bodies.functions() {
        let source = it.source.as_ref().expect("each function has a body");
        program.add_function(it.id, it.name.as_str(), source.function.clone());
    }
    program
}

fn run(program: &mut Program, argument: u128) -> Outcome {
    program
        .run(ItemId::from_bits(MAIN), &[argument], &Options::new())
        .outcome()
}
