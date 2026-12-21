// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `main` of a crate of tests. `rattle_test` can't yet expect a panic, or link foreign code.

#![dialect(Rust)]

pub struct Test {
    name: &'static str,
    run: fn(),
    /// Part of the message that it has to panic with, or empty if it has to return.
    panic: &'static str,
}

impl Test {
    pub fn new(name: &'static str, run: fn()) -> Test {
        Test::panicking(name, run, "")
    }

    pub fn panicking(name: &'static str, run: fn(), panic: &'static str) -> Test {
        Test { name, run, panic }
    }
}

/// Runs the test that the program's argument names. With no argument, it lists them for `run.sh`.
pub fn run(tests: &[Test]) {
    let Some(name) = std::env::args().nth(1) else {
        for test in tests {
            println!("{} {}", test.name, test.panic);
        }
        return;
    };

    let test = tests.iter().find(|test| test.name == name.as_str());
    (test.expect("a test has that name").run)();
    println!("returned");
}
