// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The limits that whoever builds a program picks, and that MIR depends on.

ghost { use RattleLanguage.Limits as spec };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::{DEFAULT_TYPE_DEPTH, HELD_TYPES_PER_LEVEL};
use std::marker::Model;

/// This changes what MIR means, so all of a program's crates have to be compiled with the same one.
#[derive(Clone, Copy)]
pub struct CompilationConfig {
    max_type_depth: u32,
}

impl Model for CompilationConfig {
    ghost Value = { spec.CompilationConfig };

    ghost CompilationConfig = {
        λ max_type_depth. record { max_type_depth = max_type_depth }
    };
}

impl Default for CompilationConfig {
    fn default() -> Self {
        CompilationConfig::new(DEFAULT_TYPE_DEPTH)
    }
}

impl CompilationConfig {
    pub fn new(max_type_depth: u32) -> Self
        ensures { result ≡ record { max_type_depth = max_type_depth } }
    {
        CompilationConfig { max_type_depth }
    }

    /// How deeply types can nest by value, and how long a chain of associated types can be.
    pub fn max_type_depth(self) -> u32
        ensures { result ≡ self.max_type_depth }
    {
        self.max_type_depth
    }

    /// How many different types the compiler lays out for one that holds them by value. A few generic
    /// structs can hold exponentially many.
    #[inline]
    pub fn max_held_types(self) -> u32 {
        let levels = self.max_type_depth.max(1);
        levels.saturating_mul(HELD_TYPES_PER_LEVEL)
    }

    pub fn is_same(self, other: Self) -> bool
        ensures { IsTrue result → self ≡ other }
    {
        self.max_type_depth == other.max_type_depth
    }
}
