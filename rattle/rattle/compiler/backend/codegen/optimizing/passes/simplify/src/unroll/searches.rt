// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loops that look through a list, and may go far before their data ends them.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks };

use crate::analyses::Analyses;
use crate::ssa::roles::Roles;
use crate::unroll::count::{Count, covers_list};
use crate::unroll::counted::Tables;
use ids::{Label, Run};
use mid::{Func, Inst, Reg};
use mid_func::operand::{reg, same};

fn is_handed_on(f: &Func, t: &Tables, blocks: Run, x: Reg) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    for k in 0..blocks.len {
        let insts = f.blocks[t.members[(blocks.first + k) as usize].id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            if let Inst::Move { src, .. } = f.insts[row as usize] {
                if same(src, reg(x)) {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether the loop neither stores nor hands on what it picks. One that does is seldom a search of
/// a whole list.
fn only_looks(f: &Func, t: &Tables, blocks: Run) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    for k in 0..blocks.len {
        let insts = f.blocks[t.members[(blocks.first + k) as usize].id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            let inst = f.insts[row as usize];
            match inst {
                Inst::Store { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => return false,
                Inst::Select { dst, .. } if is_handed_on(f, t, blocks, dst) => return false,
                _ => {}
            }
        }
    }
    true
}

/// A loop that takes a word or more of its list in a turn was written for long lists.
const MIN_STRIDE: u64 = 8;

/// Whether the loop seems to search a whole list, or a long part of one.
pub fn searches_far(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &Tables,
    entry: Label,
    blocks: Run,
    count: Count,
) -> bool
    requires { Good f.now × (entry.id < f.now.nblocks) × Blocks f.now t.now blocks }
{
    if covers_list(f, a, roles, t, entry, count) {
        return count.goes_up() || only_looks(f, t, blocks);
    }
    count.goes_up() && count.step >= MIN_STRIDE && only_looks(f, t, blocks)
}
