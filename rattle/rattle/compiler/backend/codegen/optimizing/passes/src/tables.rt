// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The memory that the passes work in. Every table is an array of a fixed size.

use crate::counts::Trained;
use crate::pass::Pass;
use refusal::Outcome;
use simplify::skipped::Skipped;
use wide_x64_low::FIRST_VIRTUAL;

/// Each part starts as zeroed pages of its own, few of which are ever touched. Together they span
/// gigabytes of addresses, and no type may take 2 GiB.
#[derive(Drop)]
pub struct Tables {
    pub function: &'static mut mid::Func,
    pub signatures: &'static mut ids::Signatures,
    pub equations: &'static mut equation_func::Tables,
    pub middle: Middle,
    pub back: Back,
}

impl Tables {
    /// What `simplify` left out of the latest function.
    pub fn skipped(&self) -> Skipped {
        self.middle.skipped
    }

    /// The pass that refused the latest function, if it was then compiled with less of `simplify`.
    pub fn refused_simplified(&self) -> Option<Pass> {
        self.middle.refused_simplified
    }

    /// Whether leaving the vectors out was enough for it.
    pub fn is_scalar(&self) -> bool {
        self.middle.is_scalar
    }

    pub fn refused_pairs(&self) -> bool {
        self.back.refused_pairs
    }

    pub fn refused_tails(&self) -> bool {
        self.back.tails.was_refused
    }

    /// How many of the latest function's values have a place in its frame.
    pub fn spilled(&self) -> u32 {
        let function = &self.back.allocated;
        let words = function.nregs.saturating_sub(FIRST_VIRTUAL);
        words.saturating_add(function.nxmms.saturating_sub(FIRST_VIRTUAL))
    }

    /// How the pass that refused the latest function ended.
    pub fn refused_by(&self, pass: Pass) -> Outcome {
        match pass {
            Pass::Lower | Pass::Simplify | Pass::Expand => self.middle.last,
            Pass::Select | Pass::Allocate | Pass::CheckAllocation => self.back.last,
        }
    }
}

#[derive(Drop)]
pub struct Middle {
    /// It ends up holding the optimized function.
    pub spare: &'static mut mid::Func,
    pub saved: &'static mut simplify::Saved,
    pub simplify: &'static mut simplify::Scratch,
    pub skipped: Skipped,
    pub refused_simplified: Option<Pass>,
    pub is_scalar: bool,
    /// How the last pass that may refuse ended.
    pub last: Outcome,
}

#[derive(Drop)]
pub struct Back {
    pub selected: &'static mut wide_x64_low::Func,
    pub spare: &'static mut wide_x64_low::Func,
    pub allocated: &'static mut wide_x64_low::Func,

    pub select: &'static mut x64_select::Scratch,
    pub double: &'static mut x64_double::Tables,
    pub allocator: &'static mut register_alloc::Scratch,
    pub apart: &'static mut x64_layout::apart::Scratch,
    pub base: &'static mut x64_layout::base::Scratch,
    pub tails: &'static mut tails::Scratch<x64::Cond>,
    pub shorter: &'static mut x64_select::shorter::Scratch,
    /// Of the function in hand.
    pub trained: Trained,
    /// How the last pass that ran ended.
    pub last: Outcome,
    /// The check refused the latest function's pairs of vectors.
    pub refused_pairs: bool,
}

/// A table's rows that are in use.
pub(crate) fn first<T>(table: &[T], count: usize) -> &[T]
    requires { count ≤ length table.now }
    ensures { result.now ≡ take count table.now }
{
    &table[..count]
}
