// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that each function of the last crate has just the error that a one-word comment above it names,
//! or none. Each argument is `NAME=FOLDER`, and depends on all those before it.

#![targets("x86_64-linux")]
#![total(derives)]

use crate_loader::rest_of_line;
use pool::Pool;
use typeck_tests::{Checked, check_functions};

#[unconfined]
fn main() {
    let (krate, dependencies) = crate_loader::from_arguments(0).expect("there is a crate");
    let files = krate.parse();
    let sources = krate.sources(&files);
    let resolved = krate.resolve(&Pool::new(1), &sources, &dependencies);

    let mut passes = true;
    let functions = check_functions(&krate, &resolved);
    for function in &functions {
        if !is_as_expected(krate.text(function.file), function) {
            passes = false;
        }
    }
    println!("{}: {} functions", krate.name(), functions.len());
    assert!(passes);
}

#[unconfined]
fn is_as_expected(text: &str, function: &Checked) -> bool {
    let expected = named_above(text, function.span.start() as usize).unwrap_or("");
    let found = match function.errors.first() {
        Some(error) => before(before(error.as_str(), "("), " "),
        None => "",
    };
    if found == expected && function.errors.len() <= 1 {
        return true;
    }

    println!("{}", rest_of_line(text, function.span));
    println!("    expected [{expected}], found {:?}", function.errors);
    false
}

fn named_above(text: &str, start: usize) -> Option<&str> {
    let (_, line) = text.get(..start)?.trim_end().rsplit_once("\n")?;
    let word = line.trim_start().strip_prefix("// ")?;
    if word.contains(" ") { None } else { Some(word) }
}

fn before<'a>(text: &'a str, separator: &str) -> &'a str {
    match text.split_once(separator) {
        Some((first, _)) => first,
        None => text,
    }
}
