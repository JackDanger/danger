// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the flat backend compiles most of some generated programs, from MIR and from the
//! specializer's code, and that its code stays small.

mod compile;

use compile::Totals;
use test_programs::{FIRST_DENSE_SEED, generate};

const PROGRAMS: u64 = 40;

const FIRST_SPECIALIZED_SEED: u64 = 2 * FIRST_DENSE_SEED;

/// The fewest functions compiled and objects kept out of frames, and the most bytes.
#[derive(Clone, Copy)]
struct Bounds {
    compiled: u64,
    hidden: u64,
    bytes: u64,
}

const FROM_MIR: Bounds = Bounds {
    compiled: 1420,
    hidden: 6350,
    bytes: 3260000,
};

const FROM_CODE: Bounds = Bounds {
    compiled: 1422,
    hidden: 3736,
    bytes: 2896000,
};

fn main() {
    let (mut from_mir, mut from_code) = (Totals::NONE, Totals::NONE);
    for index in 0..PROGRAMS {
        compile::from_mir(&generate(FIRST_DENSE_SEED + index), &mut from_mir);
        let seed = FIRST_SPECIALIZED_SEED + index;
        compile::from_code(&generate(seed), seed, &mut from_code);
    }
    report("from MIR", from_mir, FROM_MIR);
    report("from code", from_code, FROM_CODE);
}

fn report(name: &str, found: Totals, bounds: Bounds) {
    eprintln!(
        "{}: tried {} compiled {} hidden {} bytes {} checksum {:x}",
        name, found.tried, found.compiled, found.hidden, found.bytes, found.checksum
    );
    at_least(name, "compiled", found.compiled, bounds.compiled);
    at_least(name, "hidden", found.hidden, bounds.hidden);
    at_most(name, "bytes", found.bytes, bounds.bytes);
}

fn at_least(name: &str, what: &str, found: u64, bound: u64) {
    println!(
        "{}: {} is at least {}: {}",
        name,
        what,
        bound,
        found >= bound
    );
}

fn at_most(name: &str, what: &str, found: u64, bound: u64) {
    println!(
        "{}: {} is at most {}: {}",
        name,
        what,
        bound,
        found <= bound
    );
}
