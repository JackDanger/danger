// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much the optimizer may do. Everything is counted in statements, so a build is deterministic.

#[derive(Clone, Copy)]
pub struct Budget {
    /// How many statements of generic or imported code a crate may take up.
    pub specializing_fuel: u32,
    /// It may also take up this percentage of its own size.
    pub specializing_percent: u32,
    /// How many instances of a function cost no fuel, below each call from code that isn't generic.
    pub free_copies: u32,
    /// How many statements those may have together.
    pub free_statements: u32,
    /// Whether it also makes the instances that a function pointer or a `dyn` leads to.
    pub specializes_pointers: bool,

    /// How many statements inlining may add to one function.
    pub inlining_fuel: u32,
    /// The largest function that is inlined anywhere, for no fuel.
    pub tiny_size: u32,
    /// The largest that is inlined at a call that seems to run often.
    pub hot_size: u32,

    /// How many times a function may be propagated through again.
    pub rounds: u32,
    /// How many levels of nested aggregates one round splits.
    pub split_depth: u32,
    /// Tests lower this, to stop after each pass.
    pub passes: u32,
    /// The functions have no other callers.
    pub sees_all_calls: bool,
}

impl Budget {
    pub fn large() -> Budget {
        Budget {
            specializing_fuel: 200_000,
            specializing_percent: 1000,
            free_copies: 4,
            free_statements: 20_000_000,
            specializes_pointers: true,
            inlining_fuel: 1500,
            tiny_size: 8,
            hot_size: 80,
            rounds: 2,
            split_depth: 8,
            passes: u32::MAX,
            sees_all_calls: false,
        }
    }
}
