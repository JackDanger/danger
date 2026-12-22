// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a function's vector lines are worth.

ghost { from Rattle.wide_low.specs.Grown use Sized };

use crate::at_row;
use crate::reading::{depth_of, insts_of};
use crate::weigh::weight;
use machine::Width;
use wide_x64_low::{Func, Inst, Term};
use x64::{Lane, Long, Op};

/// Whether a word, a byte or two bytes are broadcast from memory, and no line but a broadcast works on over 128 bits.
pub fn only_spreads(f: &Func) -> bool {
    let mut found = false;
    for row in 0..f.ninsts {
        if let Inst::Op { op } = at_row(f, row) {
            match op {
                Op::Long {
                    op: Long::Broadcast {
                        w: Width::W8 | Width::W16 | Width::W64,
                        src: Lane::Mem { .. },
                        ..
                    },
                } => found = true,
                Op::Long {
                    op: Long::Broadcast { .. },
                } => {}
                Op::Long { .. } => return false,
                _ => {}
            }
        }
    }
    found
}

/// Whether top bits of 32 bytes are taken outside loops, and no loop works on over 128 bits.
pub fn signs_alone(f: &Func) -> bool {
    let mut found = false;
    for b in 0..f.nblocks {
        let (insts, is_straight) = (insts_of(f, b), depth_of(f, b) == 0);
        for row in insts.first as usize..insts.first as usize + insts.len as usize {
            if let Inst::Op {
                op: Op::Long { op },
            } = at_row(f, row)
            {
                if !is_straight {
                    return false;
                }
                found |= matches!(op, Long::Signs { w: Width::W8, .. });
            }
        }
    }
    found
}

/// Whether a block that doesn't end in a trap calls.
pub fn calls_and_goes_on(f: &Func) -> bool
    requires { Sized f.now }
{
    for b in 0..f.nblocks {
        if let Term::Trap = f.blocks[b].term {
            continue;
        }
        let insts = insts_of(f, b);
        for row in insts.first as usize..insts.first as usize + insts.len as usize {
            if let Inst::Call { .. } = at_row(f, row) {
                return true;
            }
        }
    }
    false
}

/// How many operations on single floats one on a vector outweighs.
const FLOATS_FOR_VECTOR: i64 = 4;

/// Whether the work on vectors outweighs that on single floats, by how often each line runs.
pub fn leans_on_lanes(f: &Func) -> bool {
    let mut lead: i64 = 0;
    for b in 0..f.nblocks {
        let insts = insts_of(f, b);
        let times = weight(depth_of(f, b));
        for row in insts.first as usize..insts.first as usize + insts.len as usize {
            let Inst::Op { op } = at_row(f, row) else {
                continue;
            };
            match op {
                Op::FloatArith { .. } => lead = lead.saturating_sub(times),
                Op::Vector { .. } | Op::MixLanes { .. } => {
                    lead = lead.saturating_add(times.saturating_mul(FLOATS_FOR_VECTOR))
                }
                _ => {}
            }
        }
    }
    lead > 0
}
