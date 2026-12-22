// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests the backend against the interpreter, on random programs that print what they compute.
//!
//! For one seed, this writes the executable and what it should print. `compare.sh` checks it.
//! Odd seeds have 3 GiB of zeros among their statics.


mod build;

use interpreter::{Options, Outcome};
use test_programs::{Fixed, Program, generate};

const USAGE: &str =
    "usage: x64_fuzz SEED EXECUTABLE EXPECTED [GAP], or x64_fuzz SEED to see the MIR";

/// The status that a shell gives a process that dies of SIGILL.
const PANICKED: u128 = 132;

/// The same for SIGTRAP.
const OVERFLOWED: u128 = 133;

fn main() {
    let words: Vec<String> = std::env::args().collect();
    let seed = words.get(1).expect(USAGE).parse::<u64>().expect(USAGE);
    let program = generate(seed);

    if let [_, _, executable, expected, ..] = words.as_slice() {
        let gap = words
            .get(4)
            .map_or(0, |word| word.parse::<usize>().expect(USAGE));
        std::fs::write(expected, interpret(&program).as_slice()).expect("the path is writable");
        std::fs::write(
            executable,
            build::executable(&program, seed % 2 * (3 << 30), gap).as_slice(),
        )
        .expect("the path is writable");
        return;
    }

    for (id, declaration) in &program.declarations {
        println!("{}: {:?}", id.to_bits(), declaration.get());
    }
    for (id, function) in &program.functions {
        println!("{}: {:?}", id.to_bits(), function.get());
    }
}

/// The program's output, and then its exit status.
fn interpret(program: &Program) -> Vec<u8> {
    let mut loaded = interpreter::Program::new(limits::CompilationConfig::default());
    loaded.set_any_trait(Fixed::Sample.id());
    for (id, declaration) in &program.declarations {
        loaded.add_declaration(*id, declaration.clone());
    }
    for (id, function) in &program.functions {
        let name = format!("{}", id.to_bits());

        if *id == Fixed::Abort.id() {
            loaded.add_function(Fixed::Overflow.id(), &name, function.clone());
        } else if *id != Fixed::Overflow.id() {
            loaded.add_function(*id, &name, function.clone());
        }
    }

    let run = loaded.run(Fixed::Main.id(), &[], &Options::new());
    let status = match run.outcome() {
        Outcome::Returned(status) => status,
        Outcome::Aborted(mir::AbortKind::UserAbort) => PANICKED,
        Outcome::Aborted(_) => OVERFLOWED,
        _ => {
            eprintln!("{run}");
            panic!("the program faulted or didn't end");
        }
    };

    let mut expected = run.stdout().to_vec();
    expected.extend_from_slice(format!("{status}\n").as_bytes());
    expected
}
