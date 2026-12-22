// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds programs whose crates are compiled apart, into the folder that the argument names. `runs`
//! says what each has to print. Parts that don't fit the crates give no executable.

mod generated;
mod samples;
mod steps;
mod writing;

use codegen::BuildError;
use limits::CompilationConfig;
use pool::Pool;
use samples::{Numbers, USUAL};
use specializer::{DEFAULT_FUEL, Policy};
use specializer_programs::{Program, written};
use specializing::{executable_for, link_parts};

/// For each amount of fuel, how many functions of `tests/programs` are compiled directly.
const LEAST_DIRECT: [(u32, usize); 2] = [(DEFAULT_FUEL, 5700), (4, 5600)];

fn main() {
    let (pool, written) = (Pool::new(2), written());
    for program in written.iter().chain(&generated::random(&pool)) {
        save(&program.name, program, DEFAULT_FUEL, &pool);
    }
    for program in samples::all().iter().chain(&generated::recursion()) {
        save(
            &format!("{}-usual", program.name),
            program,
            DEFAULT_FUEL,
            &pool,
        );
        save(&format!("{}-shared", program.name), program, 0, &pool);
    }

    check_thunk(&pool);
    check_dyn(&pool);
    check_direct(&written, &pool);
    check_threads(&written);
    check_whole(&pool);
    for fuel in [DEFAULT_FUEL, 0] {
        check_stale(fuel, &pool);
        check_missing(fuel, &pool);
        let verdict = steps::build(&samples::with_thread_local(), fuel, &pool).map(|_| ());
        report(&format!("fuel {}, an unused thread-local", fuel), verdict);
    }
}

fn save(name: &str, program: &Program, fuel: u32, pool: &Pool) {
    let is_written = match steps::build(program, fuel, pool) {
        Ok(bytes) => write(name, &bytes),
        Err(error) => {
            eprintln!("{}: {:?}", name, error);
            false
        }
    };
    println!("{}: {}", name, is_written);
}

fn write(name: &str, bytes: &[u8]) -> bool {
    let Some(folder) = std::env::args().nth(1) else {
        return false;
    };
    std::fs::write(&format!("{}/{}", folder, name), bytes).is_ok()
}

/// Both of its functions are compiled directly.
fn check_thunk(pool: &Pool) {
    let it = samples::thunk();
    save("thunk-apart", &it, DEFAULT_FUEL, pool);
    println!("thunk-apart: direct {}", direct_in(&it, DEFAULT_FUEL, pool));

    let config = codegen::runtime_config();
    let whole = specializing::build(
        &it.units,
        &it.hints,
        &[],
        it.main,
        Policy::with_exposed(DEFAULT_FUEL),
        CompilationConfig::default(),
        config,
        pool,
    );
    if let Ok(built) = whole {
        println!(
            "thunk-whole: {}",
            write("thunk-whole", &built.bytes.to_vec())
        );
        println!("thunk-whole: direct {}", built.direct);
    }
}

/// A function that calls a method of a `dyn` has no summary, so it's packed.
fn check_dyn(pool: &Pool) {
    let it = samples::dyn_call();
    for name in ["by_dyn", "eight"] {
        println!("{}: summary {:?}", name, samples::has_summary(&it, name));
    }
    for fuel in [DEFAULT_FUEL, 0] {
        let verdict = steps::build(&it, fuel, pool).map(|_| ());
        report(&format!("fuel {}, a dyn call", fuel), verdict);
    }
}

fn check_direct(programs: &[Program], pool: &Pool) {
    for (fuel, least) in LEAST_DIRECT {
        let found: usize = programs.iter().map(|it| direct_in(it, fuel, pool)).sum();
        eprintln!("fuel {}: direct {}", fuel, found);
        println!(
            "fuel {}: direct at least {}: {}",
            fuel,
            least,
            found >= least
        );
    }
}

fn direct_in(program: &Program, fuel: u32, pool: &Pool) -> usize {
    steps::link(program, fuel, pool).map_or(0, |it| it.direct_functions())
}

fn check_threads(programs: &[Program]) {
    let mut are_same = true;
    for program in programs {
        let first = steps::build(program, DEFAULT_FUEL, &Pool::new(1)).ok();
        are_same &= first.is_some();
        for threads in [2, 4, 8] {
            are_same &= steps::build(program, DEFAULT_FUEL, &Pool::new(threads)).ok() == first;
        }
    }
    println!("the same bytes on any number of threads: {}", are_same);
}

fn check_whole(pool: &Pool) {
    let config = codegen::runtime_config();
    let cases = [
        ("layers", samples::layers(USUAL)),
        ("clash", samples::clash()),
    ];
    for (name, it) in &cases {
        let said = match specializing::build(
            &it.units,
            &it.hints,
            &[],
            it.main,
            Policy::with_exposed(DEFAULT_FUEL),
            CompilationConfig::default(),
            config,
            pool,
        ) {
            Ok(_) => "built",
            Err(_) => "not built",
        };
        println!("{}: {}", name, said);
    }
}

fn check_stale(fuel: u32, pool: &Pool) {
    let changes = [
        ("nothing", USUAL),
        (
            "a generic body",
            Numbers {
                in_generic: 9,
                ..USUAL
            },
        ),
        (
            "an inlined body",
            Numbers {
                in_inlined: 9,
                ..USUAL
            },
        ),
        (
            "a plain body",
            Numbers {
                in_plain: 9,
                ..USUAL
            },
        ),
        ("a type", Numbers { size: 9, ..USUAL }),
    ];
    let Ok(linked) = steps::link(&samples::layers(USUAL), fuel, pool) else {
        println!("fuel {}: not linked", fuel);
        return;
    };
    for (what, numbers) in changes {
        let newer = samples::layers(numbers);
        let verdict = executable_for(
            &newer.units,
            newer.main,
            CompilationConfig::default(),
            &linked,
        )
        .map(|_| ());
        report(&format!("fuel {}, {} changed", fuel, what), verdict);
    }
}

fn check_missing(fuel: u32, pool: &Pool) {
    let program = samples::layers(USUAL);
    for left_out in 0..program.units.len() + 1 {
        let verdict = without(&program, left_out, fuel, pool);
        report(
            &format!("fuel {}, without part {}", fuel, left_out),
            verdict,
        );
    }
}

fn without(program: &Program, part: usize, fuel: u32, pool: &Pool) -> Result<(), BuildError> {
    let mut parts = steps::parts_of(program, fuel, pool)?;
    parts.remove(part);
    let linked = link_parts(
        parts,
        program.main,
        CompilationConfig::default(),
        codegen::runtime_config(),
        pool,
    )?;
    executable_for(
        &program.units,
        program.main,
        CompilationConfig::default(),
        &linked,
    )?;
    Ok(())
}

fn report(case: &str, verdict: Result<(), BuildError>) {
    let said = match verdict {
        Ok(()) => "accepted",
        Err(BuildError::StaleRewrite(_)) => "a stale rewrite",
        Err(BuildError::StaleDeclaration(_)) => "a stale declaration",
        Err(BuildError::OtherMir(_)) => "other MIR",
        Err(BuildError::NotCompiled(_)) => "not compiled",
        Err(BuildError::NoMain) => "no main",
        Err(BuildError::Missing(_)) => "missing",
        Err(BuildError::Link(_)) => "not linked",
        Err(_) => "another error",
    };
    println!("{}: {}", case, said);
}
