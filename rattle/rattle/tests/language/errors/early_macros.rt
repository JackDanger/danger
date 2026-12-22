// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// These calls may write an item, so they are expanded before any body is checked.

macro_rules! discards {
    ($($token:tt)*) => {};
}

macro_rules! marks {
    () => { #[total] fn f() {} };
}

fn a_macro_writes_no_mark() {
    marks!();
}

fn and_takes_no_clause() {
    discards! { fn f() ensures { true } {} }
}

fn nor_a_clause_whose_word_is_no_keyword() {
    discards! { fn f() -> Option<u8> always io { true } {} }
}

fn nor_a_mark() {
    discards! { #[total] fn f() {} }
}

fn nor_a_clause_after_braces() {
    discards! { fn f(x: [u8; { 1 }]) spec { specs.f_spec } {} }
}
