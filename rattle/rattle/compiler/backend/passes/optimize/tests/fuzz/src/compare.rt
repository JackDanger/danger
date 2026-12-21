// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs a program before and after each pass.

use crate::simd;
use base::ItemId;
use interpreter::{Options, Outcome, Program, Run};
use limits::CompilationConfig;
use mir::{AllStatements, FunctionRef, Statement};
use mir_library::{Bodies, Defined, Library};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::{count_refused, optimize};

/// Gives `false` if the program has undefined behavior, and so says nothing.
pub fn check(
    program: Bodies,
    main: ItemId,
    arguments: &[u128],
    pool: &Pool,
) -> Result<bool, String> {
    let crates = vec![program];
    let (own, library) = (
        &crates[0],
        Library::new(&crates, CompilationConfig::default()),
    );

    let expected = run(own, main, arguments);
    if !matches!(
        expected.outcome(),
        Outcome::Returned(_) | Outcome::Aborted(_)
    ) {
        return Ok(false);
    }

    let large = Budget {
        tiny_size: 60,
        ..Budget::large()
    };
    let finished = optimize(main, own, &library, large, pool);
    let mut previous = Bodies::new(Vec::new(), Vec::new(), Vec::new());

    for passes in 0..=large.passes {
        let optimized = optimize(main, own, &library, Budget { passes, ..large }, pool);
        if !are_same(&optimized, &previous) {
            let actual = run(&optimized, main, arguments);
            if actual.outcome() != expected.outcome() || actual.stdout() != expected.stdout() {
                return Err(format!(
                    "it should have {expected}, but after {passes} passes it {actual}"
                ));
            }
        }
        if are_same(&optimized, &finished) {
            break;
        }
        previous = optimized;
    }
    Ok(true)
}

/// How many functions the passes refuse, and how many calls of `simd`'s functions there are before and after.
pub fn count_left(program: Bodies, main: ItemId, budget: Budget, pool: &Pool) -> [u32; 3] {
    let crates = vec![program];
    let library = Library::new(&crates, CompilationConfig::default());
    let refused = count_refused(main, &crates[0], &library, budget, pool);
    let optimized = optimize(main, &crates[0], &library, budget, pool);
    [refused, count_calls(&crates[0]), count_calls(&optimized)]
}

fn count_calls(bodies: &Bodies) -> u32 {
    let mut calls = 0;
    for it in bodies.functions() {
        let function = body(it).get();
        if function.generics.parameter_count > 0 || it.name.as_str() != "function" {
            continue;
        }
        for statement in AllStatements::new(function.body) {
            match statement {
                Statement::Call(_, FunctionRef::Function(id, _), _)
                    if (100..200).contains(&id.to_bits()) => {}
                Statement::Call(..) => calls += 1,
                _ => {}
            }
        }
    }
    calls
}

/// Prints what two functions on 16 bytes become.
pub fn show_probe(budget: Budget, pool: &Pool) {
    let (id, mut functions) = (ItemId::from_bits(99), simd::functions());
    functions.push(simd::probe_of(99, 16));
    functions.push(simd::sample(98, 16));
    let crates = vec![Bodies::new(functions, simd::declarations(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    for it in optimize(id, &crates[0], &library, budget, pool).functions() {
        if it.name.as_str() != "simd" {
            println!(" {}", it.name.as_str());
            for statement in AllStatements::new(body(it).get().body) {
                println!("  {statement:?}");
            }
        }
    }
}

fn run(bodies: &Bodies, main: ItemId, arguments: &[u128]) -> Run {
    let mut program = Program::new(CompilationConfig::default());
    for it in bodies.declarations() {
        program.add_declaration(it.id, it.declaration.clone());
    }
    for it in bodies.functions() {
        program.add_function(it.id, it.name.as_str(), body(it).clone());
    }
    program.run(main, arguments, &Options::new())
}

fn are_same(left: &Bodies, right: &Bodies) -> bool {
    let (left, right) = (left.functions(), right.functions());
    left.len() == right.len()
        && left
            .iter()
            .zip(right.iter())
            .all(|(a, b)| body(a).is_same(body(b)))
}

fn body(function: &Defined) -> &mir::PackedFunction {
    &function
        .source
        .as_ref()
        .expect("each function has a body")
        .function
}
