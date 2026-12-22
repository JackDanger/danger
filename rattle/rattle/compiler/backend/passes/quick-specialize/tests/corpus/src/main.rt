// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the specializer really specializes, since changing nothing would meet its contracts.
//! It measures the MIR that is packed, and the executables of the proved build. Those go into the
//! folder that the argument names, and `runs` says how each has to end. The bounds are on programs
//! that don't use `std`, so a miss means the compiler. The library's figures are shown, and
//! bounded loosely.

mod builds;
mod counts;
mod cycles;
mod elf;
mod jumps;
mod orders;
mod versions;

use specializer::{DEFAULT_FUEL, Policy, Savings};
use specializer_programs::{CORE, Program, STANDARD, fixed, generated, written};
use versions::Totals;

const LOW_FUEL: u32 = 6;

const LOWER_FUEL: u32 = 1;

fn main() {
    let (fixed, written, generated) = (fixed(), written(), generated());
    measure_fixed(&fixed);
    measure_generated(&generated);
    measure_builds(&fixed);
    show_with_std(&written);

    for (name, fuel) in [("usual", DEFAULT_FUEL), ("low", LOW_FUEL)] {
        let agree = written
            .iter()
            .chain(&generated)
            .all(|it| orders::agree(it, Policy::new(fuel)));
        println!("{}: the same code in any order: {}", name, agree);
        builds::compare(&written, name, fuel);
        builds::save(&written, name, fuel);
    }
}

fn measure_fixed(programs: &[Program]) {
    let usual = totals(programs, Policy::new(DEFAULT_FUEL));
    at_least("usual: changed", usual.changed, 285);
    at_least("usual: instances", usual.instances, 68);
    at_most("usual: shared calls", usual.counts.shared_calls, 11);
    at_most("usual: generic calls", usual.counts.generic_calls, 1);
    // Inlining and the forwarding of stores keep these down.
    at_most("usual: calls", usual.counts.calls, 790);
    at_most("usual: loads", usual.counts.loads, 2460);

    let low = totals(programs, inlining_less(LOW_FUEL));
    at_least("low fuel: instances", low.instances, 98);
    at_least("low fuel: partial instances", low.partial, 8);
    let cyclic = totals(&[cycles::program()], Policy::new(LOW_FUEL));
    at_least("cycles: private instances", cyclic.private, 2);

    let lower = totals(programs, inlining_less(LOWER_FUEL));
    at_least("lower fuel: copied and shared", lower.copied_and_shared, 12);
    at_least(
        "lower fuel: calls through shared code",
        lower.through_shared,
        16,
    );
}

/// More calls are left, so more of them have to be bought or shared.
fn inlining_less(fuel: u32) -> Policy {
    Policy {
        candidate_size: 40,
        marked_candidate_size: 64,
        plain_candidate_size: 16,
        tiny_size: 8,
        loop_size: 12,
        helper_size: 0,
        savings: Savings {
            argument: 0,
            choice: 0,
        },
        ..Policy::new(fuel)
    }
}

fn measure_generated(programs: &[Program]) {
    let usual = totals(programs, Policy::new(DEFAULT_FUEL));
    at_least("generated: changed", usual.changed, 880);
    at_least("generated: instances", usual.instances, 60);
    at_most("generated: calls", usual.counts.calls, 1245);
    at_most("generated: branches", usual.counts.branches, 3000);
    at_most("generated: loads", usual.counts.loads, 9580);

    let threaded = totals(&[jumps::program()], Policy::new(DEFAULT_FUEL));
    at_least("jumps: changed", threaded.changed, 4);
    at_most("jumps: branches", threaded.counts.branches, 2);
    let joined = totals(&[jumps::joined()], Policy::new(DEFAULT_FUEL));
    at_most("joined jumps: branches", joined.counts.branches, 2);
}

/// All but the functions compiled directly are counted outside `core`.
fn measure_builds(programs: &[Program]) {
    let (usual, direct) = builds::measure(programs, &CORE, DEFAULT_FUEL);
    at_least("usual build: direct", direct, 140);
    at_least("usual build: bytes", usual.own.bytes, 20000);
    at_most("usual build: bytes", usual.own.bytes, 48200);
    at_most("usual build: framed", usual.own.framed, 18);
    at_most("usual build: calls", usual.own.calls, 640);
    at_most("usual build: table calls", usual.own.table_calls, 9);

    let (low, direct) = builds::measure(programs, &CORE, LOW_FUEL);
    at_least("low fuel build: direct", direct, 130);
    at_most("low fuel build: table calls", low.own.table_calls, 80);
}

/// The one bound is about half of what is usual, so that it only fails if much of the library falls
/// back to the one-pass backend.
fn show_with_std(programs: &[Program]) {
    let mut all = Totals::NONE;
    for program in programs {
        versions::add(program, Policy::new(DEFAULT_FUEL), &[], &mut all);
    }
    eprintln!("\nwith std: {:?}", all);
    for fuel in [DEFAULT_FUEL, LOW_FUEL] {
        let (found, direct) = builds::measure(programs, &STANDARD, fuel);
        let (own, library) = (found.own, found.library);
        eprintln!("with std: own {own:?}; library {library:?}");
        let share = (1000 * direct).checked_div(own.functions + library.functions);
        at_least("with std: direct a thousand", share.unwrap_or(0), 400);
    }
}

/// `core`'s functions only count as instances.
fn totals(programs: &[Program], policy: Policy) -> Totals {
    let mut totals = Totals::NONE;
    for program in programs {
        versions::add(program, policy, &CORE, &mut totals);
    }
    totals
}

fn at_least(what: &str, found: u64, bound: u64) {
    eprint!("{} {}; ", what, found);
    println!("{} at least {}: {}", what, bound, found >= bound);
}

fn at_most(what: &str, found: u64, bound: u64) {
    eprint!("{} {}; ", what, found);
    println!("{} at most {}: {}", what, bound, found <= bound);
}
