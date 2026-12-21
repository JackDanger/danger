// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the check is told of the new function.

use ids::{Label, Run};
use machine::{Size, Width};
use mid::{Addr, BLOCKS, Reg, Test};

/// The most facts of one loop.
pub const AT_ONCE: usize = 64;

/// The most facts of a function: room for 2048 loops at the least.
pub const FACTS: usize = 1 << 17;

#[derive(Clone, Copy)]
pub enum Fact {
    Nothing,
    /// A load of the word is not stuck.
    Readable { w: Width, at: Addr },
    /// It gives what `by` holds.
    Held { w: Width, at: Addr, by: Reg },
    /// The `len` bytes at `at` are none of the `span` bytes at `from`.
    Apart {
        at: Addr,
        len: u32,
        from: Addr,
        span: u32,
    },
    /// The test has this outcome.
    Tested { test: Test, out: bool },
    /// The register holds at most `top`.
    Most { of: Reg, top: u64 },
    /// It is a sum with that much room.
    Room { of: Reg, space: Space },
    /// The first register holds the second with its bits turned.
    Flip { dst: Reg, of: Reg, s: Size },
    /// The first register holds at least what the second does.
    Above { dst: Reg, of: Reg },
    Same { one: Reg, other: Reg },
    Is { of: Reg, bits: u64 },
    /// The first register holds the sum of the second and the number.
    Ahead { dst: Reg, of: Reg, s: Size, by: u64 },
}

/// A sum may take `each` for each of the `turns`, and `extra` more, and not pass `top`.
#[derive(Clone, Copy)]
pub struct Space {
    pub turns: Reg,
    pub each: u64,
    pub extra: u64,
    pub top: u64,
}

/// Where the source stands as control enters a block of the target.
#[derive(Clone, Copy)]
pub enum Place {
    Nowhere,
    Start { block: Label },
    /// At a row of the block.
    Rest { block: Label, row: u32 },
    /// At an end that goes to the block.
    Before { block: Label },
}

#[derive(Clone, Copy)]
pub struct Claim {
    pub place: Place,
    /// The facts of the block's loop, and which of them hold as control enters.
    pub set: Run,
    pub mask: u64,
    /// The fact that the block's last rows and its end put to the test.
    pub measures: Option<u32>,
}

#[derive(Drop)]
pub struct Plan {
    pub claims: [Claim; BLOCKS],
    pub facts: [Fact; FACTS],
}
