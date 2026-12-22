// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a diamond picks, and whether a branch serves it better.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::blocks::rows_of;
use crate::diamonds::costs::selects;
use crate::diamonds::worth::is_cheap;
use crate::diamonds::{Diamond, chosen, diamond_at, predicted};
use crate::ssa::roles::Roles;
use ids::{Label, Run};
use mid::{BinOp, Func, INSTS, Inst, Operand, Reg, Test};
use mid_flow::graph::Graph;
use mid_func::operand::{is_imm, reg, same};

/// Whether the operand is a number, or what the test compares with one.
fn is_bound(test: Test, a: Operand) -> bool {
    match test {
        Test::Int {
            lhs,
            rhs: Operand::Imm { .. },
            ..
        } => is_imm(a) || same(a, lhs),
        _ => is_imm(a),
    }
}

/// Whether each select would choose between two numbers, or hold a value to a limit.
pub fn picks_numbers(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires {
        Good f.now × Within_ d.now.yes.inputs f.now.ninsts × Within_ d.now.no.inputs f.now.ninsts
    }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            if !is_bound(d.test, yes) || !is_bound(d.test, no) {
                return false;
            }
        }
    }
    true
}

/// What the register comes from at the start of the branch's block.
pub fn origin(f: &Func, d: &Diamond, of: Reg) -> Reg
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let past_yes = predicted::source_before(f, d.yes.body, of);
    let past_arms = predicted::source_before(f, d.no.body, past_yes);
    predicted::source_before(f, f.blocks[d.from.id as usize].insts, past_arms)
}

/// Whether the block starts by taking the register from the way in, as a loop's head does.
pub fn is_taken(f: &Func, b: Label, r: Reg) -> bool
    requires { Good f.now }
{
    let insts = rows_of(f, b);
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Move { dst, .. } = inst {
            if dst.id == r.id {
                return true;
            }
        }
    }
    false
}

/// Whether the test compares what the block `made` finds at `kept`, or its key, and `other` comes
/// from elsewhere. From a block above, only a place that the last turn handed on counts.
pub fn keeps(f: &Func, d: &Diamond, made: Label, kept: Operand, other: Operand) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let (Operand::Reg { reg: place }, Operand::Reg { reg: new }) = (kept, other) else {
        return false;
    };
    predicted::tests_item_at(f, rows_of(f, made), d.test, place)
        && origin(f, d, new).id != origin(f, d, place).id
        && (made.id == d.from.id || is_taken(f, d.merge, place))
}

/// Whether the branch looks for the place of the least item or key. It seldom changes, and a
/// select would make each turn wait for the last turn's load.
pub fn keeps_place(f: &Func, roles: &Roles, d: &Diamond, made: Label) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            if keeps(f, d, made, no, yes) || keeps(f, d, made, yes, no) {
                return true;
            }
        }
    }
    false
}

fn is_compared(test: Test, a: Operand) -> bool {
    match test {
        Test::Int { lhs, rhs, .. } => same(a, lhs) || same(a, rhs),
        Test::Float { .. } => false,
    }
}

/// Whether the one select is the lesser or the greater of what the test compares, or picks between
/// two differences, as a distance does. Data decide such a test, so it is seldom predicted.
pub fn picks_by_order(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    if selects(f, roles, d) != 1 {
        return false;
    }
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            return (is_compared(d.test, yes) && is_compared(d.test, no))
                || (predicted::is_difference(f, d.yes.body, yes)
                    && predicted::is_difference(f, d.no.body, no));
        }
    }
    false
}

/// How many lines of a chain are followed.
const MAX_CHAIN: usize = 8;

/// What the line costs in products. A small factor takes none, and a division by a number two.
fn products_of(line: Inst) -> u32 {
    match line {
        Inst::Bin {
            op: BinOp::Mul,
            rhs: Operand::Imm { bits },
            ..
        } => (bits > 10) as u32,
        Inst::Bin {
            op: BinOp::Mul | BinOp::MulHigh,
            ..
        } => 1,
        Inst::Div { .. } => 2,
        _ => 0,
    }
}

fn is_among(chain: &[Reg; MAX_CHAIN], a: Operand) -> bool {
    let mut found = false;
    for k in 0..MAX_CHAIN {
        found |= same(a, reg(chain[k]));
    }
    found
}

/// The products among the lines that follow from `kept`.
fn products_from(f: &Func, insts: Run, kept: Reg) -> u32 {
    let (mut chain, mut len, mut count) = ([kept; MAX_CHAIN], 1usize, 0u32);
    for k in 0..insts.len {
        let line = f.insts[(insts.first as usize % INSTS + k as usize % INSTS) % INSTS];
        let (dst, follows) = match line {
            Inst::Bin { dst, lhs, rhs, .. } | Inst::Div { dst, lhs, rhs, .. } => {
                (dst, is_among(&chain, lhs) || is_among(&chain, rhs))
            }
            Inst::Zext { dst, src, .. } | Inst::AssumeFits { dst, src, .. } => {
                (dst, is_among(&chain, reg(src)))
            }
            _ => (kept, false),
        };
        if follows {
            chain[len % MAX_CHAIN] = dst;
            len = len.saturating_add(1);
            count = count.saturating_add(products_of(line));
        }
    }
    count
}

/// Whether a select, on a test of what was loaded, keeps a value or takes what two products make of
/// it. The next turn would wait for them about as long as for a missed branch.
fn waits_for_products(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select {
            yes: Operand::Reg { reg: a },
            no: Operand::Reg { reg: b },
            ..
        } = chosen(f, roles, d, inst)
        {
            if products_from(f, d.yes.body, b) >= 2 || products_from(f, d.no.body, a) >= 2 {
                return predicted::tests_load(f, f.blocks[d.from.id as usize].insts, d.test);
            }
        }
    }
    false
}

/// Whether a branch beats a select here: it keeps the place that it compares with or, unless it
/// picks by an order, it tests a slow quotient, the arm picks a switch's case, or an arm divides
/// before the test of a mask, which would wait for both arms.
pub fn is_better_predicted(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    if keeps_place(f, roles, d, d.from) || waits_for_products(f, roles, d) {
        return true;
    }
    if picks_by_order(f, roles, d) {
        return false;
    }
    predicted::tests_quotient(f, f.blocks[d.from.id as usize].insts, d.test)
        || predicted::picks_case(f, d.yes.inputs, d.merge)
        || (an_arm_divides(f, d) && predicted::leads_to_mask(f, d.merge))
}

fn an_arm_divides(f: &Func, d: &Diamond) -> bool {
    predicted::divides(f, d.yes.body) || predicted::divides(f, d.no.body)
}

pub fn ends_in_cheap_branch(f: &Func, g: &Graph, roles: &Roles, from: Label) -> bool
    requires { Good f.now × (from.id < f.now.nblocks) }
{
    let Some(d) = diamond_at(f, g, from) else {
        return false;
    };
    is_cheap(f, roles, &d)
}
