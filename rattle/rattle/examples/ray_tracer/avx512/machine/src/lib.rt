// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel, written by hand in AVX-512.

#![total]

use kernel::{LANES, Queue, Tree, Walker};

ghost { from Rattle.kernel.specs.Steps use advanced, crowd, tables, words };
ghost { from Rattle.routine.specs.Code use body };

/// The first `turns` walkers of `order` take a step, and join the queue for their next link's kind.
/// One drops out if it is done or can't take its step, or if its end's bits fall below `enough`.
pub asm fn advance(
    order: &[u8; 512],
    turns: usize,
    walkers: &mut [Walker; 256],
    queues: &mut [Queue; 8],
    boxes: &[[[f32; LANES]; 6]],
    links: &[[usize; LANES]],
    balls: &[[[f32; LANES]; 4]],
    enough: usize,
)
    requires { turns ≤ 256 × (length links.now ≡ length boxes.now) }
    ensures {
        crowd walkers.new queues.new
        ≡ advanced (tables boxes.now links.now balls.now) enough (words order.now)
            (crowd walkers.old queues.old) turns
    }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" { body }
{
    Tree {
        boxes,
        links,
        balls,
        enough,
    }
    .advance(order, turns, walkers, queues);
}
