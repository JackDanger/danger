// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of what `build`'s contract leaves open: when it succeeds, and what it specializes.
//! It runs none of the executables.

#![targets("x86_64-linux")]
#![total(derives)]

mod programs;

use codegen::Unit;
use limits::{CompilationConfig, MAX_SPECIALIZED_LABELS};
use pool::Pool;
use programs::{Shape, TOO_MANY_VALUES};
use specializer::{DEFAULT_FUEL, Policy};

#[derive(Clone, Copy)]
struct Case {
    name: &'static str,
    shape: Shape,
    fuel: u32,
}

#[unconfined]
fn main() {
    let most = MAX_SPECIALIZED_LABELS;
    let cases = [
        case("one value", Shape::Values(1), DEFAULT_FUEL),
        case("one value, no fuel", Shape::Values(1), 0),
        case(
            "too many values",
            Shape::Values(TOO_MANY_VALUES),
            DEFAULT_FUEL,
        ),
        case("no main", Shape::NoMain, DEFAULT_FUEL),
        case("the most labels", Shape::Labels(most, 8), DEFAULT_FUEL),
        case("too many labels", Shape::Labels(most + 1, 1), DEFAULT_FUEL),
        case("too many loops", Shape::Loops, DEFAULT_FUEL),
        case(
            "the most labels, in many loops",
            Shape::Labels(most, 500),
            DEFAULT_FUEL,
        ),
    ];

    // One of these builds exceeds the interpreter's steps. It stops where `map` starts a thread,
    // so only the native runs decide.
    let pool = Pool::new(2);
    for (it, crates) in pool.map_aside(&cases, |it| (*it, programs::of(it.shape))) {
        report(it.name, &crates, it.fuel, &pool);
    }
}

fn case(name: &'static str, shape: Shape, fuel: u32) -> Case {
    Case { name, shape, fuel }
}

#[unconfined]
fn report(case: &str, crates: &[Unit], fuel: u32, pool: &Pool) {
    let config = codegen::runtime_config();
    match specializing::build(
        crates,
        &[],
        &[],
        programs::main_id(),
        Policy::with_exposed(fuel),
        CompilationConfig::default(),
        config,
        pool,
    ) {
        Ok(built) => println!(
            "{}: instances {}, in one pass {}",
            case,
            built.instances,
            built.one_pass.len()
        ),
        Err(_) => println!("{}: not built", case),
    }
}
