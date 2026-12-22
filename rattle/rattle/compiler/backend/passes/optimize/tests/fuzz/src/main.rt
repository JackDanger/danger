// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests each pass against the interpreter, on random programs.
//!
//! A program is optimized with fuel for no pass, then for one, and so on. So the first budget that gives
//! another result names the pass at fault.

mod compare;
mod generator;
mod simd;

use mir_optimizer::Budget;
use pool::Pool;
use std::process::ExitCode;

const USAGE: &str = "usage: optimizer_fuzz FIRST_SEED LAST_SEED";

fn small() -> Budget {
    Budget {
        specializing_fuel: 20_000,
        specializing_percent: 100,
        free_copies: 0,
        free_statements: 0,
        specializes_pointers: false,
        inlining_fuel: 500,
        hot_size: 24,
        rounds: 3,
        ..Budget::large()
    }
}

fn main() -> ExitCode {
    let words: Vec<String> = std::env::args().collect();
    let first = words.get(1).expect(USAGE).parse::<u64>().expect(USAGE);
    let last = words.get(2).expect(USAGE).parse::<u64>().expect(USAGE);

    let pool = Pool::new(1);
    let (mut passed, mut undefined, mut failed) = (0u64, 0u64, 0u64);
    let (budgets, mut counts) = ([small(), Budget::large()], [[0u64; 3]; 2]);
    for budget in budgets {
        println!("the probe:");
        compare::show_probe(budget, &pool);
    }
    for seed in first..=last {
        for index in 0..2 {
            let (again, entry) = generator::generate(seed);
            let left = compare::count_left(again, entry, budgets[index], &pool);
            for kind in 0..3 {
                counts[index][kind] += left[kind] as u64;
            }
        }

        let (program, main) = generator::generate(seed);
        match compare::check(program, main, &[(seed & 0xff) as u128], &pool) {
            Ok(true) => passed += 1,
            Ok(false) => undefined += 1,
            Err(report) => {
                println!("seed {seed}: {report}");
                failed += 1;
            }
        }
    }

    println!(
        "{passed} passed, {failed} failed, and {undefined} faulted before they were optimized"
    );
    for [refused, before, after] in counts {
        println!(
            "{refused} functions were refused, and {after} of {before} calls on vectors are left"
        );
    }
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
