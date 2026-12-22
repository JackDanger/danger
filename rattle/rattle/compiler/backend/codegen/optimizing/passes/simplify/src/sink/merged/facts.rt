// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is known of the words that hold several numbers.

ghost { from Rattle.lanes_theory.specs.Lane use per };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Checks.Sharing use FactAt, PartsBelow, at_of, part_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use machine::Width;
use mid::{BLOCKS, INSTS, Operand, REGS, Reg};

/// The most lanes of a word.
pub const LANES: usize = 8;

pub const FACTS: usize = 8192;

/// The first facts may hold from one block to the next. Their words are the first new registers.
pub const CROSSING: usize = 64;

/// What a row of the target is.
#[derive(Clone, Copy)]
pub enum Role {
    /// A row of the source.
    Kept,
    /// A new row, which writes a register of its own.
    Scratch,
    /// A new row, which takes a number out of its word.
    Taken,
    Makes { fact: u16 },
}

/// Each lane of the word is a part, cut to the width. An exact fact's parts fit their lanes. A low
/// fact speaks of the first lane alone.
#[derive(Clone, Copy)]
pub struct Fact {
    pub w: Width,
    pub word: Reg,
    pub parts: [Operand; LANES],
    pub exact: bool,
    pub is_low: bool,
}

#[derive(Drop)]
pub struct Plan {
    pub facts: [Fact; FACTS],
    pub roles: [Role; INSTS],
    /// The facts that hold where each block starts, as bits.
    pub at: [u64; BLOCKS],
}

pub fn lanes_of(w: Width) -> usize
    ensures { (result ≡ per w) × (result ≤ 8) }
{
    match w {
        Width::W8 => 8,
        Width::W16 => 4,
        Width::W32 => 2,
        Width::W64 => 1,
    }
}

fn parts_are_below(it: &Fact, n: usize) -> bool
    ensures { T result → PartsBelow it.now n 8 }
{
    for k in 0..LANES {
        if let Operand::Reg { reg } = it.parts[k] {
            if reg.id as usize >= n {
                return false;
            }
        }
    }
    true
}

impl Fact {
    pub fn first(&self) -> Operand
        ensures { result ≡ part_of self.now 0 }
    {
        self.parts[0]
    }
}

impl Plan {
    /// The fact, if its parts are among the source's `n` registers and its word is new.
    pub fn fact(&self, nth: usize, n: usize) -> Option<Fact>
        ensures { IfSome result (FactAt self.now nth n) }
    {
        if nth >= FACTS {
            return None;
        }
        let it = self.facts[nth];
        let word = it.word.id as usize;
        if word < n || word >= REGS || !parts_are_below(&it, n) {
            return None;
        }
        Some(it)
    }

    pub fn starts_with(&self, block: usize, fact: usize) -> bool
        requires { (block < BLOCKS) × (fact < 64) }
        ensures { result ≡ at_of self.now block fact }
    {
        (self.at[block] >> fact) & 1 == 1
    }
}
