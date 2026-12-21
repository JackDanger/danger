// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arms that set the state of the loop round them. The state's test further round would wait for a
//! select and branch all the same, and the numbers let `unroll::states` give each state a loop.

ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::diamonds::{Diamond, diamond_at, input_of};
use crate::ssa::roles::{Role, Roles};
use crate::unroll::peel::compares;
use ids::Label;
use mid::{BLOCKS, Func, Inst, REGS, Reg};
use mid_flow::graph::Graph;
use mid_flow::loops::Loops;
use mid_func::operand::{is_imm, same};

/// Whether a block of the loop branches on the state, and can't become a select.
fn steers(f: &Func, g: &Graph, nest: &Loops, head: Label, state: Reg) -> bool
    requires { Good f.now }
{
    let at = head.id as usize % BLOCKS;
    for row in g.rank[at] as usize..nest.last[at] as usize + 1 {
        let block = g.order[row % BLOCKS];
        if (block.id as usize) < f.nblocks
            && compares(&f.blocks[block.id as usize].term, state)
            && nest.is_in(head, block)
            && diamond_at(f, g, block).is_none()
        {
            return true;
        }
    }
    false
}

pub fn sets_state(f: &Func, g: &Graph, nest: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    if !nest.is_head[d.merge.id as usize % BLOCKS] {
        return false;
    }
    let insts = d.yes.inputs;
    for k in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, src } = f.insts[k as usize] {
            let other = input_of(f, d.no.inputs, dst);
            if let Role::Phi { result, .. } = roles.of[dst.id as usize % REGS] {
                if is_imm(src)
                    && is_imm(other)
                    && !same(src, other)
                    && steers(f, g, nest, d.merge, result)
                {
                    return true;
                }
            }
        }
    }
    false
}
