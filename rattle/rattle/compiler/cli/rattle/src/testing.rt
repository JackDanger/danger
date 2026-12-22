// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a crate's tests, for `bazel/run_tests.sh` to run.

use cli::arguments::Arguments;
use cli::{disk, render, steps};
use codegen::Unit;
use driver::{Session, Test, Tests};
use pool::Pool;
use resolve::Expectation;
use std::sync::Arc;

#[never_panics]
#[unconfined]
pub fn list(arguments: &Arguments<'_>, pool: &Pool) -> Result<(), String> {
    let mut session = steps::open_lazily(arguments, Tests::Kept, pool)?;
    if session.tests_what_ships() {
        let without = steps::open_lazily(arguments, Tests::Compared, pool)?;
        let (_, shipped) = with_mir(arguments, without, pool)?;
        let outcome = session.check_unchanged(&shipped, pool);
        steps::check_layouts(arguments, &session)?;
        outcome.map_err(|errors| render::errors(&session, &errors))?;
    }

    let outcome = session.tests(pool);
    steps::check_layouts(arguments, &session)?;
    let tests = outcome.map_err(|errors| render::errors(&session, &errors))?;
    if tests.is_empty() {
        return Err(format!("error: `{}` has no tests", arguments.crate_name));
    }
    disk::write(arguments.output, list_of(&tests).as_bytes())
}

/// Whether `--tests` adds anything to what the crate's ordinary theorem covers.
#[never_panics]
#[unconfined]
pub fn has_test_code(arguments: &Arguments<'_>, pool: &Pool) -> Result<bool, String> {
    let without = steps::open_with(arguments, Tests::Compared, pool)?;
    let (shipped, mir) = with_mir(arguments, without, pool)?;
    let mut session = steps::open_with(arguments, Tests::Kept, pool)?;
    session
        .has_test_code(&mir, shipped.items(), pool)
        .map_err(|errors| render::errors(&session, &errors))
}

/// Whether `with_io_tests` lists anything, given these interfaces. Its list comes from `add_tests` too.
#[never_panics]
#[unconfined]
pub fn has_io_test(interfaces: &[&str]) -> Result<bool, String> {
    let mut tests = Vec::new();
    for &path in interfaces {
        let (_, interface) = disk::read_interface(path)?;
        interface.add_tests(&mut tests);
    }
    for test in &tests {
        if test.has_io {
            return Ok(true);
        }
    }
    Ok(false)
}

#[never_panics]
#[unconfined]
fn with_mir(
    arguments: &Arguments<'_>,
    mut session: Session,
    pool: &Pool,
) -> Result<(Session, Vec<Arc<Unit>>), String> {
    let outcome = session.check(pool);
    steps::check_layouts(arguments, &session)?;
    let mir = outcome.map_err(|errors| render::errors(&session, &errors))?;
    Ok((session, mir))
}

/// A line for each test, with its id and its name. `ignored` may follow, or `panics` and a text in hexadecimal.
#[never_panics]
fn list_of(tests: &[Test]) -> String {
    let mut list = String::new();
    for test in tests {
        list.push_str(&format!(
            "{:016x} {}",
            test.id.to_bits(),
            test.name.as_str()
        ));
        match &test.expected {
            Expectation::Returns => {}
            Expectation::Ignored => list.push_str(" ignored"),
            Expectation::Panics(text) => list.push_str(&format!(" panics {}", hexadecimal(text))),
        }
        list.push('\n');
    }
    list
}

#[never_panics]
fn hexadecimal(bytes: &[u8]) -> String {
    let mut text = String::new();
    for &byte in bytes {
        text.push_str(&format!("{byte:02x}"));
    }
    text
}
