// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a loop leaves of a count that it carries, where a turn takes the lesser of it and a number,
//! as `chunks` and `step_by` do. As a select, that makes each turn wait for the test, the select
//! and the difference in a row. A branch goes one way in all turns but the last, and only the
//! subtraction then stands between one turn and the next. A loop that holds a search gets the
//! select (`holds_search`).

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::diamonds::loaded::is_loaded;
use crate::diamonds::shared::{MAX_SCANNED, after_head};
use crate::diamonds::{Arm, Diamond, input_of};
use crate::ssa::roles::{Role, Roles};
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Func, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_flow::loops;
use mid_flow::loops::Loops;
use mid_func::operand::{imm, reg, same};
use support::word;

/// The phi register from which the loop's head takes the operand.
fn phi_of(f: &Func, roles: &Roles, head: Label, x: Operand) -> Option<Reg>
    requires { Good f.now × (head.id < f.now.nblocks) }
{
    let insts = f.blocks[head.id as usize].insts;
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg: from },
        } = inst
        {
            if same(reg(dst), x) {
                return match roles.of[from.id as usize % REGS] {
                    Role::Phi { .. } => Some(from),
                    Role::Value => None,
                };
            }
        }
    }
    None
}

/// The register to which the block moves `x`, which is `phi` if it is one of several.
fn moved_in(f: &Func, b: Label, x: Reg, phi: Reg) -> Option<Reg>
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let insts = f.blocks[b.id as usize].insts;
    let mut found = None;
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        if let Inst::Move { dst, src } = inst {
            if same(src, reg(x)) && (found.is_none() || dst.id == phi.id) {
                found = Some(dst);
            }
        }
    }
    found
}

/// The same for the blocks of the loop.
fn moved_in_loop(f: &Func, g: &Graph, nest: &Loops, head: Label, x: Reg, phi: Reg) -> Option<Reg>
    requires { Good f.now }
{
    let mut found = None;
    for k in 0..MAX_SCANNED {
        let Some(block) = after_head(f, g, head, k) else {
            break;
        };
        if nest.is_in(head, block) {
            if let Some(dst) = moved_in(f, block, x, phi) {
                if found.is_none() || dst.id == phi.id {
                    found = Some(dst);
                }
            }
        }
    }
    found
}

/// A join takes two moves, into its phi register and out of it. This passes three joins.
const MAX_MOVES: u32 = 6;

/// Whether one way through the loop brings `x` to the phi register by moves alone. Only the first
/// move of each value is followed.
fn goes_back(f: &Func, g: &Graph, nest: &Loops, head: Label, x: Reg, phi: Reg) -> bool
    requires { Good f.now }
{
    let mut at = x;
    for counter in 0..MAX_MOVES {
        let Some(next) = moved_in_loop(f, g, nest, head, at, phi) else {
            return false;
        };
        if next.id == phi.id {
            return true;
        }
        at = next;
    }
    false
}

/// Whether the innermost loop around the block carries `left`, and hands `rest` to its next turn.
pub fn is_carried(
    f: &Func,
    g: &Graph,
    nest: &Loops,
    roles: &Roles,
    b: Label,
    left: Operand,
    rest: Reg,
) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let loops::Within::Loop { head } = nest.innermost(b) else {
        return false;
    };
    if head.id as usize >= f.nblocks {
        return false;
    }
    match phi_of(f, roles, head, left) {
        Some(phi) => rest.id == phi.id || goes_back(f, g, nest, head, rest, phi),
        None => false,
    }
}

/// Whether an edge to `to` goes out to fewer loops, other than for a trap.
fn leaves(f: &Func, nest: &Loops, head: Label, to: Label) -> bool {
    let row = to.id as usize % BLOCKS;
    nest.depth[row] < nest.depth[head.id as usize % BLOCKS]
        && !matches!(f.blocks[row].term, Term::Stuck)
}

/// Whether the block leaves the loop by a test of what it has loaded.
fn leaves_on_data(f: &Func, g: &Graph, nest: &Loops, head: Label, b: Label) -> bool {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Branch { test, yes, no } = term else {
        return false;
    };
    let tested = match test {
        Test::Int {
            lhs: Operand::Reg { reg },
            ..
        } => reg,
        Test::Int { .. } => return false,
        Test::Float { lhs, .. } => lhs,
    };
    (leaves(f, nest, head, yes) || leaves(f, nest, head, no)) && is_loaded(f, g, nest, b, tested)
}

/// Whether the next loop out from the loop at `head` is the innermost loop around the block.
fn is_next_in(nest: &Loops, head: Label, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    match nest.parent_loop[head.id as usize % BLOCKS] {
        loops::Within::Loop { head: outer } => nest.is_in(outer, b),
        loops::Within::None => false,
    }
}

/// Whether the loop around the block directly holds a loop that its data can end. With a branch, a
/// count of that loop down to 0 would start at a phi of this one, which `resumes` in
/// `unroll/count.rt` reads as a search taken up again, so it would get no fast loop.
fn holds_search(f: &Func, g: &Graph, nest: &Loops, around: Label) -> bool
    requires { Good f.now × (around.id < f.now.nblocks) }
{
    let loops::Within::Loop { head: outer } = nest.innermost(around) else {
        return false;
    };
    for k in 0..MAX_SCANNED {
        let Some(block) = after_head(f, g, outer, k) else {
            break;
        };
        if let loops::Within::Loop { head } = nest.innermost(block) {
            if is_next_in(nest, head, around) && leaves_on_data(f, g, nest, head, block) {
                return true;
            }
        }
    }
    false
}

/// Whether a line of the run writes `rest` as `left` less the number.
fn writes_rest(f: &Func, insts: Run, left: Operand, part: u64, rest: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        match inst {
            Inst::Bin {
                op: BinOp::Add,
                s,
                dst,
                lhs,
                rhs: Operand::Imm { bits },
            } if same(reg(dst), rest) => {
                return same(lhs, left) && bits == word::low(word::width_of(s), word::neg(part));
            }
            _ => {}
        }
    }
    false
}

/// The phi register to which one arm hands 0 and the other the rest.
fn handed_rest(f: &Func, all: &Arm, some: &Arm, left: Operand, part: u64) -> Option<Reg>
    requires {
        Good f.now
        × Within_ all.now.inputs f.now.ninsts
        × Within_ some.now.inputs f.now.ninsts
        × Within_ some.now.body f.now.ninsts
    }
{
    let insts = all.inputs;
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        if let Inst::Move {
            dst: phi,
            src: Operand::Imm { bits: 0 },
        } = inst
        {
            if writes_rest(f, some.body, left, part, input_of(f, some.inputs, phi)) {
                return Some(phi);
            }
        }
    }
    None
}

/// The rest, if the arms meet where what they pick, `left` or the number, is taken from `left`.
fn taken_from(f: &Func, d: &Diamond, left: Operand, part: u64) -> Option<Reg>
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let insts = f.blocks[d.merge.id as usize].insts;
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        if let Inst::Bin {
            op: BinOp::Sub,
            dst,
            lhs,
            rhs: Operand::Reg { reg: taken },
            ..
        } = inst
        {
            if same(lhs, left) {
                if let Operand::Reg { reg: phi } = input_of(f, insts, taken) {
                    let yes = input_of(f, d.yes.inputs, phi);
                    let no = input_of(f, d.no.inputs, phi);
                    let n = imm(part);
                    if (same(yes, left) && same(no, n)) || (same(no, left) && same(yes, n)) {
                        return Some(dst);
                    }
                }
            }
        }
    }
    None
}

/// Whether the diamond tests what is left against the number that a turn takes of it, and the next
/// turn has the rest left, and the loop holds no search. Which arm takes which is not asked.
pub fn leaves_rest(f: &Func, graph: &Graph, loops: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let Test::Int {
        lhs: left,
        rhs: Operand::Imm { bits: part },
        ..
    } = d.test
    else {
        return false;
    };
    let found = match taken_from(f, d, left, part) {
        Some(rest) => Some(rest),
        None => match handed_rest(f, &d.yes, &d.no, left, part) {
            Some(rest) => Some(rest),
            None => handed_rest(f, &d.no, &d.yes, left, part),
        },
    };
    match found {
        Some(rest) => {
            is_carried(f, graph, loops, roles, d.from, left, rest)
                && !holds_search(f, graph, loops, d.from)
        }
        None => false,
    }
}
