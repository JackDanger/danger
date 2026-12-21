// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The sizes that a program is linked with, and the processor that it needs.

ghost { from Rattle.runtime.specs.Object use CountsReserve };
ghost { use RattleBehavior.Budget as spec };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use none };

use crate::thread::ENTRY_BYTES;
use std::marker::Model;

/// Sizes are in bytes.
#[derive(Clone, Copy)]
pub struct RuntimeConfig {
    stack_size: u64,
    thread_overhead: u64,
    table_space: u64,
    uses_avx512: bool,
    ghost invariant: {
        ⊤
    },
}

impl Model for RuntimeConfig {
    ghost Value = { spec.RuntimeConfig };

    ghost RuntimeConfig = {
        λ stack_size thread_overhead table_space uses_avx512. record {
          stack_size = stack_size;
          thread_overhead = thread_overhead;
          table_space = table_space;
          uses_avx512 = uses_avx512;
          inputs = none;
        }
    };
}

impl RuntimeConfig {
    /// The default sizes, for code that needs `reserve` bytes below each stack's limit.
    pub fn new(reserve: u64) -> Self
        requires { reserve < 2 ^ 63 }
        ensures { CountsReserve result reserve × (result.uses_avx512 ≡ false) }
    {
        RuntimeConfig {
            stack_size: limits::DEFAULT_STACK_BYTES,
            thread_overhead: reserve + ENTRY_BYTES as u64,
            table_space: limits::DEFAULT_TABLE_SPACE_BYTES,
            uses_avx512: false,
        }
    }

    pub fn is_for(self, reserve: u32) -> bool
        ensures { IsTrue result → CountsReserve self reserve }
    {
        self.thread_overhead == reserve as u64 + ENTRY_BYTES as u64
    }

    /// Sets the stack size to use when `ulimit -s` is too large.
    pub fn with_stack_size(self, size: u64) -> Self
        ensures { result ≡ record self { stack_size = size } }
    {
        RuntimeConfig {
            stack_size: size,
            ..self
        }
    }

    /// Sets the space for tables, which all threads share.
    pub fn with_table_space(self, size: u64) -> Self
        ensures { result ≡ record self { table_space = size } }
    {
        RuntimeConfig {
            table_space: size,
            ..self
        }
    }

    pub fn with_avx512(self, is_used: bool) -> Self
        ensures { result ≡ record self { uses_avx512 = is_used } }
    {
        RuntimeConfig {
            uses_avx512: is_used,
            ..self
        }
    }

    pub fn stack_size(self) -> u64
        ensures { result ≡ self.stack_size }
    {
        self.stack_size
    }

    pub fn table_space(self) -> u64
        ensures { result ≡ self.table_space }
    {
        self.table_space
    }
}
