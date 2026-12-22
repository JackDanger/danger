// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds executables with the proved driver.

use crate::elf::Split;
use limits::CompilationConfig;
use pool::Pool;
use specializer::Policy;
use specializer_programs::Program;
use specializing::Built;

/// With no second try.
fn build(program: &Program, fuel: u32, threads: usize) -> Option<Built> {
    let (units, hints, pool) = (&program.units, &program.hints, Pool::new(threads));
    let config = codegen::runtime_config();
    match specializing::build(
        units,
        hints,
        &[],
        program.main,
        Policy::with_exposed(fuel),
        CompilationConfig::default(),
        config,
        &pool,
    ) {
        Ok(built) => Some(built),
        Err(error) => {
            eprintln!("not built: {:?}", error);
            None
        }
    }
}

fn bytes_of(program: &Program, fuel: u32, threads: usize) -> Option<Vec<u8>> {
    Some(build(program, fuel, threads)?.bytes.to_vec())
}

/// Also gives how many functions were compiled directly.
pub fn measure(programs: &[Program], library: &[&str], fuel: u32) -> (Split, u64) {
    let (mut built, mut measures, mut direct) = (0, Split::NONE, 0);
    for program in programs {
        if let Some(it) = build(program, fuel, 1) {
            built += 1;
            measures.add(&it.bytes.to_vec(), library);
            direct += it.direct as u64;
        }
    }
    println!("fuel {}: built {}", fuel, built);
    (measures, direct)
}

/// The executable doesn't depend on the threads. Over a pool that makes its calls in order, this
/// only tries other splits of the work.
pub fn compare(programs: &[Program], name: &str, fuel: u32) {
    let mut are_same = true;
    for program in programs {
        let first = bytes_of(program, fuel, 1);
        are_same &= first.is_some();
        for threads in [1, 2, 4, 8] {
            are_same &= bytes_of(program, fuel, threads) == first;
        }
    }
    println!(
        "{}: the same bytes on any number of threads: {}",
        name, are_same
    );
}

pub fn save(programs: &[Program], name: &str, fuel: u32) {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    for program in programs {
        let file = format!("{}/{}-{}", folder, program.name, name);
        let is_written = match bytes_of(program, fuel, 4) {
            Some(bytes) => std::fs::write(&file, &bytes).is_ok(),
            None => false,
        };
        println!("{}-{}: {}", program.name, name, is_written);
    }
}
