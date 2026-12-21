// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An error and its causes are written through a `dyn`, whose trait rules out a panic.

use std::fmt::Write;

trait Report {
    fn report(&self, out: &mut String)
        spec { λ run. partial (λ _ _ _. all_but panics) (λ _ _ _. ⊤) run (λ _ _ _ _. ⊤) };
}

#[derive(Drop)]
struct Code(u8);

#[derive(Drop)]
struct Context(Box<dyn Report + Drop>);

impl Report for Code {
    fn report(&self, out: &mut String) {
        let _ = write!(out, "{}", self.0);
    }
}

impl Report for Context {
    fn report(&self, out: &mut String) {
        out.push_str("read: ");
        self.0.report(out);
    }
}

#[never_panics]
fn text_of(error: &dyn Report) -> String {
    let mut text = String::new();
    error.report(&mut text);
    text
}

fn text_unless(is_empty: bool, error: &dyn Report) -> String
    panics_only_if { is_empty ≡ true }
{
    assert!(!is_empty);
    let mut text = String::new();
    error.report(&mut text);
    text
}

fn main() -> u8 {
    let error = Context(Box::new(Code(42)));
    if text_of(&error) == text_unless(false, &error) && text_of(&error).len() == 8 { 8 } else { 0 }
}
