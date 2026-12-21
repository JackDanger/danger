// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In the last crate, each function's first line has to end with its summary, as a comment.

#![targets("x86_64-linux")]
#![total(derives)]

use crate_loader::Crate;
use elaborate_tests::elaborate_functions;
use pool::Pool;
use resolve::Interface;

#[unconfined]
fn main() {
    let (krate, dependencies) = crate_loader::from_arguments(0).expect("there is a crate");
    check(&krate, &dependencies);
}

#[unconfined]
fn check(krate: &Crate, dependencies: &[Interface]) {
    let files = krate.parse();
    let sources = krate.sources(&files);
    let resolved = krate.resolve(&Pool::new(1), &sources, dependencies);

    let mut all_pass = true;
    for function in &elaborate_functions(krate, &resolved) {
        let line = crate_loader::rest_of_line(krate.text(function.file), function.span);
        let found = format!("//{}", function.summary);
        if !line.ends_with(found.as_str()) {
            println!("{line}\n    but it gives {found}");
            all_pass = false;
        }
    }
    assert!(all_pass, "a case fails");
}
