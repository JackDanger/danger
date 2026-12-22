// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Marks on blocks. A step clears those of the function's blocks before it sets any.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };

use mid::BLOCKS;

pub type Marks = [bool; BLOCKS];

pub fn clear(marks: &mut Marks, nblocks: usize)
    requires { nblocks ≤ BLOCKS }
{
    for b in 0..nblocks {
        marks[b] = false;
    }
}
