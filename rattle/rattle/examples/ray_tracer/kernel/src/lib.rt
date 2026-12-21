// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Many rays take turns going down a tree, one step each. While one waits for memory the others
//! work, and they queue by the kind of their next step, so hardly a branch is mispredicted.

#![total]

mod number;
mod reference;
mod shapes;
mod words;

pub use reference::Tree;
pub use width::LANES;

/// Other code takes a node or a row eight lanes at a time.
pub const PARTS: usize = LANES / 8;

/// The bits of a ray's 12 floats, and then the words below.
/// That is an odd number of cache lines, so walkers spread over the cache's sets.
pub type Walker = [u32; WORDS];
pub const WORDS: usize = 16 + 20 * LANES;

/// How far the ray goes.
pub const END: usize = 12;
/// Where it looks next.
pub const LINK: usize = 13;
/// Its top frame. Frame 0 is always empty.
pub const DEPTH: usize = 14;
/// What it ends on: a block's link, which is odd, or twice a ball's place in the rows.
pub const CAUSE: usize = 15;
/// When it enters the link's box, and that box's place in the nodes.
pub const TIME: usize = 16;
pub const PLACE: usize = 17;
/// Each of 17 frames has a link to a node, and for each lane the time of its box, or `DEAD`.
pub const NODES: usize = 18;
pub const KEYS: usize = 32 + LANES;
pub const DEAD: u32 = u32::MAX;

/// The numbers of some walkers. The last byte counts them.
pub type Queue = [u8; 256];
