// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a spared register is wanted as a second base for the frame.

ghost { from Rattle.register_alloc.specs.Input use BlockFits, Numbered, Shaped };
ghost { from RattleLemmas.Options use IfSome };

use crate::occupancy::Occupancy;
use crate::order::Order;
use ids::Signatures;
use low_func::regs::Locs;
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows};
use wide_low::{Block, Inst, Loc};

fn names_frame<M: Machine>(op: M::Op, locs: &mut Locs) -> bool {
    locs.len = 0;
    M::reads(op, locs);
    for k in 0..locs.len {
        if let Loc::Gpr { reg } = locs.locs[k] {
            if reg.n == M::stack_pointer().n {
                return true;
            }
        }
    }
    false
}

/// The first line that names the frame or calls, after which values come from their slots. A loop
/// wants the base throughout.
fn first_want<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    block: &Block<M::Cond>,
    locs: &mut Locs,
) -> Option<u32>
    requires { Shaped f.now × BlockFits f.now block.now }
    ensures { IfSome result λ nth. nth < block.now.insts.len }
{
    for nth in 0..block.insts.len {
        let inst = rows::inst(f, (block.insts.first + nth) as usize);
        let wants = match *inst {
            Inst::Op { op } => names_frame::<M>(op, locs),
            _ => regs::clobbers(sigs, inst),
        };
        if wants || block.depth > 0 {
            return Some(nth);
        }
    }
    None
}

/// Marks `base` as taken at one line of each block that wants it, so that the caller's value is
/// split around those blocks. The function's first line still finds that value.
pub fn vacate<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    order: &Order,
    base: u64,
    fixed: &mut Occupancy,
)
    requires { Shaped f.now × Numbered f.now order.now }
{
    if base == 0 {
        return;
    }
    let mut locs = Locs::new();
    for b in 0..f.nblocks {
        if let Some(nth) = first_want::<M>(f, sigs, rows::block(f, b), &mut locs) {
            let point = 2 * (order.starts[b] + nth);
            if point > 0 {
                fixed.mark(point, point + 2, base);
            }
        }
    }
}
