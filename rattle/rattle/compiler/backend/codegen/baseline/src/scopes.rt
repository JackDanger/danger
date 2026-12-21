// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blocks, loops and allocations around the current statement.

ghost { from RattleLemmas.Results use IfOk };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use reverse };

pub mod table;
pub mod terms;
pub mod witness;

use crate::refusal::Refusal;
use assembler::{Address, Label};
use std::marker::Model;

/// Where an `exit` goes.
#[derive(Clone, Copy)]
pub struct Target {
    pub label: Label,
    /// How many allocations on `rsp` are live there.
    pub allocations: usize,
}

#[derive(Drop)]
pub struct Scopes {
    /// The blocks and loops, innermost last.
    targets: Vec<Target>,
    /// Where each live allocation on `rsp` has saved the `rsp` from before it.
    allocations: Vec<Address>,
}

impl Model for Scopes {
    ghost { from Rattle.assembler.types use instruction-Address as Address };
    ghost { from Rattle.x64_backend.types use scopes-Target as Target };

    ghost Value = { List Target × List Address };

    ghost Scopes = {
        λ targets allocations. (targets, allocations)
    };
}

impl Scopes {
    pub fn new() -> Scopes
        ensures { result ≡ ([], []) }
    {
        Scopes {
            targets: Vec::new(),
            allocations: Vec::new(),
        }
    }

    pub fn clear(&mut self)
        ensures { self.new ≡ ([], []) }
    {
        self.targets.clear();
        self.allocations.clear();
    }

    pub fn push_target(&mut self, label: Label)
        ensures {
            self.new ≡ (self.old.0 ++ [ record { label = label; allocations = length self.old.1 } ],
              self.old.1)
        }
    {
        let allocations = self.allocations.len();
        self.targets.push(Target { label, allocations });
    }

    pub fn pop_target(&mut self) -> Target
        requires { 0 < length self.old.0 }
        ensures { self.old ≡ (self.new.0 ++ [ result ], self.new.1) }
    {
        self.targets.pop().unwrap()
    }

    pub fn push_allocation(&mut self, saved: Address)
        ensures { self.new ≡ (self.old.0, self.old.1 ++ [ saved ]) }
    {
        self.allocations.push(saved);
    }

    pub fn pop_allocation(&mut self) -> Address
        requires { 0 < length self.old.1 }
        ensures { self.old ≡ (self.new.0, self.new.1 ++ [ result ]) }
    {
        self.allocations.pop().unwrap()
    }

    pub fn target_count(&self) -> u32 {
        self.targets.len().min(u32::MAX as usize) as u32
    }

    /// The block or loop that has this many others inside it.
    pub fn exit_target(&self, count: usize) -> Result<Target, Refusal>
        ensures value { IfOk result λ it. slice_get (reverse self.now.0) count ≡ Some it }
        ensures is_listed {
            IfOk result λ it. slice_get self.now.0 (length self.now.0 - 1 - count) ≡ Some it
        }
    {
        if count >= self.targets.len() {
            return Err(Refusal::IllTyped);
        }
        Ok(self.targets[self.targets.len() - 1 - count])
    }

    /// Where `rsp` was saved after the first `kept` allocations, if there are more.
    pub fn saved_after(&self, kept: usize) -> Option<Address>
        ensures { result ≡ slice_get self.now.1 kept }
    {
        self.allocations.get(kept).copied()
    }
}
