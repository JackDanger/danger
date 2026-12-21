// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sorts the same two points in three ways.

use sorted::{Pair, Point};
use up::Reversed;

fn main() -> u8
    ensures { result ≡ 19 }
{
    let (a, b) = (Point { x: 9, y: 1 }, Point { x: 2, y: 3 });

    let across = Pair::<across::ByX>::new(a, b);
    let down: Pair<Reversed<up::ByY>> = Pair::new(a, b);
    let unsorted = Pair::new(a, b);

    across.gap() + down.low.y + unsorted.low.x
}
