// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The program that runs the tests with `io` clauses.
//!
//! `plain.rt` can't, since an unconfined program has no log of system calls to lend.

#![dialect(Rust)]

#[macro_use]
mod protocol;

/// Calls a macro with each of those tests.
macro_rules! with_io_tests {
    ($callback:ident) => { builtin # with_io_tests };
}

fn main() -> u8
    always io { ⊤ }
{
    with_io_tests!(run_requested)
}
