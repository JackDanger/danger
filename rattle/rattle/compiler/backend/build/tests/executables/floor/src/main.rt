// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a proved build really optimizes whole programs. It measures the executables, and the
//! MIR that the optimizer gives, since what `build` counts has no contract. The bounds are on
//! programs that don't use `std`, so a miss means the compiler. The library's are shown, and
//! bounded loosely.

mod calls;
mod elf;

use base::ItemId;
use calls::Calls;
use elf::Split;
use limits::CompilationConfig;
use mir_library::{Bodies, Library};
use o3_worker::Worker;
use backend::{Config, Scope, build, compile_crate, executable_from, rewrite_crate};
use pool::Pool;
use program_corpus::{
    CORE, Program, STANDARD, budget, fixed, fuzzed, input_of, larger, worker, written,
};
use rewrite::Rewrite;
use test_programs::FIRST_O3_SEED;
use whole_programs::generated;

/// The most bytes, framed functions, calls and table calls outside `core`.
type Bounds = [u64; 4];

const WHOLE_O3: Bounds = [61900, 6, 494, 7];

const APART_O3: Bounds = [61700, 6, 506, 7];

const FUZZED_O3: Bounds = [1350000, 104, 810, 38];

/// A build by steps also has the functions that nothing calls.
const STEPS_O3: Bounds = [62200, 361, 510, 7];

/// The most of `core`'s functions that the fixed programs may have with a frame.
const CORE_FRAMED_O3: u64 = 4;

/// The same for the standard library, per thousand. It is about twice what is usual, so that it
/// only fails if much of the library falls back to the one-pass backend.
const LIBRARY_FRAMED_O3: u64 = 200;

/// The most calls of shared code from the functions of the apps that aren't generic.
const SHARED_CALLS_O3: u64 = 15;

/// How many of the fuzzer's programs are optimized too.
const GENERATED: usize = 6;

/// The fewest functions that the optimizer has to change or make, apart and as one program.
const CHANGED_O3: (u64, u64) = (2413, 1862);

fn main() {
    let pool = Pool::new(1);
    let (programs, fuzzed, mut workers) = (fixed(&pool), fuzzed(), vec![worker()]);
    for (name, scope, bounds, inputs) in [
        ("whole O3", Scope::WholeProgram, WHOLE_O3, &programs),
        ("apart O3", Scope::EachCrate, APART_O3, &programs),
        ("fuzzed O3", Scope::WholeProgram, FUZZED_O3, &fuzzed),
    ] {
        let (built, found) = at_once(inputs, &CORE, scope, &mut workers, &pool);
        check(name, built, found, bounds);
        at_most(name, "framed in core", found.library.framed, CORE_FRAMED_O3);
    }

    let (built, found, calls) = in_steps(&programs, &CORE, &mut workers, &pool);
    check("steps O3", built, found, STEPS_O3);
    eprint!("calls in the apps {}; ", calls.all);
    let shared = calls.shared;
    at_most(
        "steps O3",
        "shared calls in the apps",
        shared,
        SHARED_CALLS_O3,
    );
    check_changed(&pool);

    let with_std = sources(&pool);
    for (name, scope) in [
        ("whole O3 with std", Scope::WholeProgram),
        ("apart O3 with std", Scope::EachCrate),
    ] {
        let (built, found) = at_once(&with_std, &STANDARD, scope, &mut workers, &pool);
        show(name, built, found);
    }
    // Each such build compiles all of the library, so one is enough.
    let last = with_std.split_at(with_std.len().saturating_sub(1)).1;
    let (built, found, _) = in_steps(last, &STANDARD, &mut workers, &pool);
    show("steps O3 with std", built, found);
}

/// How many were built, and what they have between them.
fn at_once(
    programs: &[Program],
    library: &[&str],
    scope: Scope,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> (u64, Split) {
    let (mut built, mut measures) = (0, Split::NONE);
    for program in programs {
        if let Ok(it) = build(input_of(program), Config::o3(scope), workers, pool) {
            built += 1;
            measures.add(&it.bytes.to_vec(), library);
        }
    }
    (built, measures)
}

fn in_steps(
    programs: &[Program],
    library: &[&str],
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> (u64, Split, Calls) {
    let (mut built, mut measures) = (0, Split::NONE);
    let mut calls = Calls { all: 0, shared: 0 };
    for program in programs {
        if let Some(bytes) = by_steps(program, workers, pool, &mut calls) {
            built += 1;
            measures.add(&bytes, library);
        }
    }
    (built, measures, calls)
}

/// Apart, `core`'s own rewrite doesn't count.
fn check_changed(pool: &Pool) {
    let (mut apart, mut whole) = (0, 0);
    let mut all = fixed(pool);
    all.append(&mut generated(FIRST_O3_SEED, GENERATED));
    for program in all {
        for (index, id) in program.crates.iter().enumerate() {
            if *id != ItemId::root("core") {
                let crates = program.bodies.get(index..).expect("the crate is there");
                apart += really_changed(*id, crates, pool);
            }
        }
        let Program { bodies, main, .. } = program;
        let one = Bodies::program(bodies, vec![main])
            .ok()
            .expect("ids are distinct");
        whole += really_changed(ItemId::root("app"), &[one], pool);
    }
    eprint!("\nchanged O3: ");
    at_least("changed O3", "apart", apart, CHANGED_O3.0);
    at_least("changed O3", "whole", whole, CHANGED_O3.1);
}

fn sources(pool: &Pool) -> Vec<Program> {
    let mut programs = written(pool);
    programs.append(&mut larger(pool));
    programs
}

/// A function counts if it is new, or differs from the one that it replaces.
fn really_changed(id: ItemId, crates: &[Bodies], pool: &Pool) -> u64 {
    let Some(rewrite) = rewrite_crate(id, crates, CompilationConfig::default(), budget(), pool)
    else {
        return 0;
    };
    let library = Library::new(crates, CompilationConfig::default());
    let mut count = 0;
    for new in rewrite.changed() {
        count += match library.find(new.id()) {
            Some(old) => encoding::to_bytes(&old.function) != encoding::to_bytes(new.item()),
            None => true,
        } as u64;
    }
    count
}

fn at_least(name: &str, what: &str, found: u64, bound: u64) {
    eprint!("{} {}; ", what, found);
    println!("{}: {} at least {}: {}", name, what, bound, found >= bound);
}

fn by_steps(
    program: &Program,
    workers: &mut Vec<Worker>,
    pool: &Pool,
    calls: &mut Calls,
) -> Option<Vec<u8>> {
    let (mut rewrites, mut pieces) = (Vec::new(), Vec::new());
    for (index, id) in program.crates.iter().enumerate() {
        let crates = program.bodies.get(index..).expect("the crate is there");
        let Some(rewrite) = rewrite_crate(*id, crates, CompilationConfig::default(), budget(), pool)
        else {
            return None;
        };
        let Ok(own) = compile_crate(crates, &rewrite, workers, pool) else {
            return None;
        };
        pieces.append(&mut own.into_vec());
        rewrites.push(rewrite);
    }

    let config = codegen::runtime_config();
    let Ok(linked) = codegen::link_pieces(
        pieces,
        program.main,
        CompilationConfig::default(),
        config,
        pool,
    ) else {
        return None;
    };
    let Ok(bytes) = executable_from(
        &program.units,
        program.main,
        &rewrites,
        CompilationConfig::default(),
        &linked,
    ) else {
        return None;
    };
    add_app(program, rewrites.first().expect("the app is first"), calls);
    Some(bytes.to_vec())
}

/// The new version of each function counts, if there is one, and so do the instances.
fn add_app(program: &Program, rewrite: &Rewrite, calls: &mut Calls) {
    for changed in rewrite.changed() {
        calls.add(changed.item().get().body.clone());
    }
    for own in program.units.first().expect("the app is first").functions() {
        let function = own.item().get();
        let is_changed = rewrite.changed().iter().any(|it| it.id() == own.id());
        if !is_changed && function.generics.parameter_count == 0 {
            calls.add(function.body.clone());
        }
    }
}

fn check(name: &str, built: u64, found: Split, bounds: Bounds) {
    let own = found.own;
    eprint!("\n{}: built {}; ", name, built);
    println!("{}: built {}", name, built);
    at_most(name, "bytes", own.bytes, bounds[0]);
    at_most(name, "framed", own.framed, bounds[1]);
    at_most(name, "calls", own.calls, bounds[2]);
    at_most(name, "table calls", own.table_calls, bounds[3]);
}

fn show(name: &str, built: u64, found: Split) {
    let (own, library) = (found.own, found.library);
    eprint!("\n{}: own {:?}; library {:?}; ", name, own, library);
    println!("{}: built {}", name, built);
    let framed = (1000 * library.framed).checked_div(library.functions);
    let what = "library framed a thousand";
    at_most(name, what, framed.unwrap_or(0), LIBRARY_FRAMED_O3);
}

fn at_most(name: &str, what: &str, found: u64, bound: u64) {
    eprint!("{} {}; ", what, found);
    println!("{}: {} at most {}: {}", name, what, bound, found <= bound);
}
