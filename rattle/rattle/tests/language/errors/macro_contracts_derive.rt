// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A macro that is passed an item can't have a derive write the contract for it.

macro_rules! Weak {
    derive() (struct $name:ident {}) => { fn $name() requires { ⊥ } {} };
}

macro_rules! weaken {
    (fn $name:ident() {}) => { #[derive(Weak)] struct $name {} };
}

weaken!(fn of_the_caller() {});

fn main() {}
