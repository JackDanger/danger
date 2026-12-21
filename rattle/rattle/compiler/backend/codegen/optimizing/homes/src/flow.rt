// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blocks of a body, by the points at which they start.

/// Control may go from a point to the block that starts at another.
#[derive(Clone, Copy)]
pub(crate) struct Jump {
    pub(crate) from: u64,
    pub(crate) to: u64,
}

/// Paths meet at a point. `lowering` asks about it at the statement that has `order`.
#[derive(Clone, Copy)]
pub(crate) struct Meeting {
    pub(crate) point: u64,
    pub(crate) order: u64,
}

#[derive(Drop)]
pub(crate) struct Flow {
    /// In order. A block ends just before the next one starts.
    pub(crate) starts: Vec<u64>,
    pub(crate) jumps: Vec<Jump>,
    pub(crate) meetings: Vec<Meeting>,
    /// Where a coroutine may resume, in order.
    pub(crate) labels: Vec<u64>,
}

/// The block that has this point.
pub(crate) fn block_at(starts: &[u64], point: u64) -> usize
    requires { 0 < length starts.now }
    ensures { result < length starts.now }
{
    starts
        .partition_point(|&start| start <= point)
        .saturating_sub(1)
}

/// The block's last point.
pub(crate) fn end_of(starts: &[u64], block: usize) -> u64
    requires { block < length starts.now }
{
    if block < starts.len() - 1 {
        starts[block + 1].saturating_sub(1)
    } else {
        u64::MAX - 1
    }
}
