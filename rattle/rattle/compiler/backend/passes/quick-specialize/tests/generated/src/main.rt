// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specializes generated programs. They have to run in the interpreter as they did before, and a
//! function's new code can't depend on what its specializer made before.

mod versions;

use interpreter::Options;
use specializer::{DEFAULT_FUEL, Policy};
use test_programs::{FIRST_DENSE_SEED, FIRST_O3_SEED, Program, generate, interpret};
use versions::{Made, Order};

/// From each of the two first seeds.
const PROGRAMS: u64 = 24;

const LEAST_MADE: usize = 2700;

fn main() {
    for fuel in [DEFAULT_FUEL, 4, 1] {
        let (mut count, mut agree, mut run_alike) = (0, true, true);
        for first in [FIRST_O3_SEED, FIRST_DENSE_SEED] {
            for seed in first..first + PROGRAMS {
                let (program, policy) = (generate(seed), Policy::new(fuel));
                let made = versions::of(&program, seed, policy, Order::Forward);
                let again = versions::of(&program, seed, policy, Order::BackwardInHalves);
                count += made.len();
                agree &= versions::are_same(&made, &again);
                run_alike &= runs_alike(&program, made);
            }
        }
        eprintln!("fuel {}: made {}", fuel, count);
        let is_enough = count >= LEAST_MADE;
        println!("fuel {}: made at least {}: {}", fuel, LEAST_MADE, is_enough);
        println!("fuel {}: the same code in any order: {}", fuel, agree);
        println!("fuel {}: the same runs: {}", fuel, run_alike);
    }
}

fn runs_alike(original: &Program, mut made: Made) -> bool {
    let mut functions = Vec::new();
    for (id, function) in &original.functions {
        functions.push((*id, made.remove(id).unwrap_or_else(|| function.clone())));
    }
    functions.extend(made.iter().map(|(id, it)| (*id, it.clone())));
    let specialized = Program {
        functions,
        declarations: original.declarations.clone(),
    };

    let options = Options::new();
    let (old, new) = (
        interpret(original, &options),
        interpret(&specialized, &options),
    );
    !old.stdout().is_empty() && old.outcome() == new.outcome() && old.stdout() == new.stdout()
}
