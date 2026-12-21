// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value held to a bound, as `clamp` holds it: the arm that gives the bound is to be flattened,
//! not threaded into the code below, which would leave a branch on data. So is an arm that gives a
//! number for a test of floats, as the sign of a value, one that gives 0 in place of a difference,
//! one that gives a bit to compute with, the second test of a span, and an arm of `abs`.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnGraph, OnlyListed };
ghost { from Rattle.simplify.specs.Flattening use Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::{in_order, only_moves, rows_of};
use crate::diamonds::costs::selects;
use crate::diamonds::predicted::{is_difference, tests_load};
use crate::diamonds::{Diamond, chosen, input_of};
use crate::edit::{Written, written_by};
use crate::ssa::roles::{Role, Roles};
use crate::walk::deciding::ways::is_equality;
use crate::walk::threading::{Copied, Copies, is_fill};
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Func, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_func::operand::{imm, is_imm, reg, same, same_pair};

/// A value, and the number with which a test of order compares it.
#[derive(Clone, Copy)]
struct Bound {
    value: Operand,
    bits: u64,
}

fn bound_of(test: Test) -> Option<Bound> {
    match test {
        Test::Int {
            cond,
            lhs,
            rhs: Operand::Imm { bits },
            ..
        } if !is_equality(cond) => Some(Bound { value: lhs, bits }),
        _ => None,
    }
}

/// Whether `a` is the value, or a select of the run between the value and something else.
fn is_held(f: &Func, insts: Run, a: Operand, value: Operand) -> bool
    requires { Sized f.now × Within_ insts f.now.ninsts }
{
    if same(a, value) {
        return true;
    }
    for row in insts.first..insts.first + insts.len {
        if let Inst::Select { dst, yes, no, .. } = f.insts[row as usize] {
            if same(a, reg(dst)) && (same(yes, value) || same(no, value)) {
                return true;
            }
        }
    }
    false
}

/// Whether the run has a short copy whose length is a multiple of what it reads from a phi
/// register.
fn sizes_by_phi(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut at = imm(0);
    let mut k = insts.len;
    while k > 0 {
        k -= 1;
        let inst = f.insts[(insts.first + k) as usize];
        match inst {
            Inst::Bulk { len, .. } if is_fill(&inst) => at = reg(len),
            Inst::Bin {
                op: BinOp::Mul | BinOp::Shl,
                dst,
                lhs,
                rhs,
                ..
            } if same(at, reg(dst)) && is_imm(rhs) => at = lhs,
            Inst::Move { dst, src } if same(at, reg(dst)) => return !is_imm(src),
            _ => {}
        }
    }
    false
}

/// Whether a way into the block may make the length of such a copy known, which a select would not.
pub fn fills_vector(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    sizes_by_phi(f, f.blocks[b.id as usize].insts)
}

/// Whether the one select gives the bound on one side and the tested value on the other.
pub fn picks_bound(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let Some(b) = bound_of(d.test) else {
        return false;
    };
    if selects(f, roles, d) != 1 {
        return false;
    }
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            return (same(yes, imm(b.bits)) && is_held(f, d.no.body, no, b.value))
                || (same(no, imm(b.bits)) && is_held(f, d.yes.body, yes, b.value));
        }
    }
    false
}

/// The largest bound of a span that is flattened. Larger ones, as in Unicode's blocks, gain
/// nothing.
const MAX_SPAN_BOUND: u64 = 127;

/// Whether both tests hold one value, at one width, to a small bound.
fn bound_alike(first: Test, second: Test) -> bool {
    let (Test::Int { w, .. }, Test::Int { w: other, .. }) = (first, second) else {
        return false;
    };
    let (Some(a), Some(b)) = (bound_of(first), bound_of(second)) else {
        return false;
    };
    w == other && same(a.value, b.value) && a.bits <= MAX_SPAN_BOUND && b.bits <= MAX_SPAN_BOUND
}

/// Whether the run writes the operand by a test like `first`.
fn bounds_value(f: &Func, insts: Run, x: Operand, first: Test) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Set { dst, test } = f.insts[row as usize] {
            if same(reg(dst), x) {
                return bound_alike(first, test);
            }
        }
    }
    false
}

/// Whether the way that skips the second test hands on a number, or the flag of the first.
fn is_settled(f: &Func, own: Run, x: Operand, first: Test) -> bool
    requires { Good f.now × Within_ own f.now.ninsts }
{
    is_imm(x) || bounds_value(f, own, x, first)
}

/// Whether the diamond seems to be `lo <= x && x <= hi`, or its opposite. Flattened, that is one
/// test of a span, where threading would part its two tests for good. A pair that makes no span
/// stays two tests and a select.
fn picks_span(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    if selects(f, roles, d) != 1 {
        return false;
    }
    let own = f.blocks[d.from.id as usize].insts;
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            return (is_settled(f, own, no, d.test) && bounds_value(f, d.yes.body, yes, d.test))
                || (is_settled(f, own, yes, d.test) && bounds_value(f, d.no.body, no, d.test));
        }
    }
    false
}

/// Whether a test of the run writes the operand, as in a link of `&&`, which is often well
/// predicted.
fn sets(f: &Func, insts: Run, x: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Set { dst, .. } = f.insts[row as usize] {
            if same(reg(dst), x) {
                return true;
            }
        }
    }
    false
}

/// Whether the branch tests floats, and its one select gives a number on some side and no flag.
fn picks_sign(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let Test::Float { .. } = d.test else {
        return false;
    };
    if selects(f, roles, d) != 1 {
        return false;
    }
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            return (is_imm(yes) || is_imm(no))
                && !sets(f, d.yes.body, yes)
                && !sets(f, d.no.body, no);
        }
    }
    false
}

/// Whether the diamond gives a sign or tests a span.
pub fn picks_early(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    picks_sign(f, roles, d) || picks_span(f, roles, d)
}

/// Whether the run writes `x` as 0 less the value.
fn negates(f: &Func, insts: Run, x: Operand, value: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Bin {
            op: BinOp::Sub,
            dst,
            lhs,
            rhs,
            ..
        } = inst
        {
            if same(reg(dst), x) {
                return same(lhs, imm(0)) && same(rhs, value);
            }
        }
    }
    false
}

/// Whether the branch that ends `merge` tests what the phi register gives.
fn tests_result(f: &Func, roles: &Roles, merge: Label, phi: Reg) -> bool {
    let Role::Phi { result, .. } = roles.of[phi.id as usize % REGS] else {
        return false;
    };
    let term = f.blocks[merge.id as usize % BLOCKS].term;
    match term {
        Term::Branch {
            test: Test::Int { lhs, rhs, .. },
            ..
        } => same(lhs, reg(result)) || same(rhs, reg(result)),
        _ => false,
    }
}

/// Whether the one select gives a loaded number or its negation, by a test against 0, as `abs` of
/// 32 or 64 bits does. A number that is not loaded may come from the last turn, which would then
/// wait for the select. If the next branch tests the result, an arm may decide it, so threading
/// pays.
pub fn picks_magnitude(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let Some(b) = bound_of(d.test) else {
        return false;
    };
    let own = f.blocks[d.from.id as usize].insts;
    if b.bits != 0 || selects(f, roles, d) != 1 || !tests_load(f, own, d.test) {
        return false;
    }
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { dst, yes, no, .. } = chosen(f, roles, d, inst) {
            return !tests_result(f, roles, d.merge, dst)
                && ((same(no, b.value) && negates(f, d.yes.body, yes, b.value))
                    || (same(yes, b.value) && negates(f, d.no.body, no, b.value)));
        }
    }
    false
}

/// Whether the run has one move, and that of a number.
fn gives_one_number(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut found = false;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { src, .. } = f.insts[row as usize] {
            if found || !is_imm(src) {
                return false;
            }
            found = true;
        }
    }
    found
}

fn numbers_given(f: &Func, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut count = 0u32;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { src, .. } = f.insts[row as usize] {
            count = count.saturating_add(is_imm(src) as u32);
        }
    }
    count
}

/// Whether some way into `to` writes the value to the phi register.
fn brings(f: &Func, a: &Analyses, to: Label, phi: Reg, value: Operand) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph to.id }
{
    for k in 0..a.graph.npreds(to) {
        let from = a.graph.pred(to, k);
        if same(input_of(f, f.blocks[from.id as usize].insts, phi), value) {
            return true;
        }
    }
    false
}

/// Whether the block reads `read` from a phi register to which some way brings the value.
fn joins_value(f: &Func, a: &Analyses, b: Label, read: Operand, value: Operand) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph b.id }
{
    let insts = f.blocks[b.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Move {
            dst,
            src: Operand::Reg { reg: phi },
        } = inst
        {
            if same(reg(dst), read) && brings(f, a, b, phi, value) {
                return true;
            }
        }
    }
    false
}

/// Whether another way into `to` gives the phi register the value, held to another bound or not.
fn meets_value(f: &Func, a: &Analyses, to: Label, phi: Reg, value: Operand) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph to.id }
{
    for k in 0..a.graph.npreds(to) {
        let from = a.graph.pred(to, k);
        let insts = f.blocks[from.id as usize].insts;
        let input = input_of(f, insts, phi);
        if is_held(f, insts, input, value) || joins_value(f, a, from, input, value) {
            return true;
        }
    }
    false
}

/// Whether some way into `to` gives the phi register a difference.
fn meets_difference(f: &Func, a: &Analyses, to: Label, phi: Reg) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph to.id }
{
    for k in 0..a.graph.npreds(to) {
        let from = a.graph.pred(to, k);
        let insts = f.blocks[from.id as usize].insts;
        if is_difference(f, insts, input_of(f, insts, phi)) {
            return true;
        }
    }
    false
}

/// Whether the run gives 0 where another way gives a difference, as `saturating_sub` does.
fn gives_floor(f: &Func, a: &Analyses, insts: Run, to: Label) -> bool
    requires {
        Good f.now × Analyzed a.now f.now × Within_ insts f.now.ninsts × InOrder a.now.graph to.id
    }
{
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, src } = f.insts[row as usize] {
            if same(src, imm(0)) && meets_difference(f, a, to, dst) {
                return true;
            }
        }
    }
    false
}

/// Whether the block ends in a test of what it reads from the phi register against a number.
fn branches_on(f: &Func, b: Label, phi: Reg) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let block = f.blocks[b.id as usize];
    let Term::Branch {
        test: Test::Int { lhs, rhs, .. },
        ..
    } = block.term
    else {
        return false;
    };
    let Operand::Reg { reg: read } = lhs else {
        return false;
    };
    is_imm(rhs) && same(input_of(f, block.insts, read), reg(phi))
}

/// Whether the run gives 0 or 1 where another way gives the other, for code that computes with
/// it, as a carry is added, and does not branch on it.
fn gives_bit(f: &Func, a: &Analyses, insts: Run, to: Label) -> bool
    requires {
        Good f.now × Analyzed a.now f.now × Within_ insts f.now.ninsts × InOrder a.now.graph to.id
    }
{
    if numbers_given(f, insts) != 1 {
        return false;
    }
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Move {
            dst,
            src: Operand::Imm { bits },
        } = inst
        {
            return bits <= 1 && brings(f, a, to, dst, imm(bits ^ 1)) && !branches_on(f, to, dst);
        }
    }
    false
}

/// Whether the test, which ends `b`, orders a number that the block loads.
fn orders_load(f: &Func, b: Label, test: Test) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    match test {
        Test::Int { cond, .. } => {
            !is_equality(cond) && tests_load(f, f.blocks[b.id as usize].insts, test)
        }
        Test::Float { .. } => false,
    }
}

/// The block whose test leads along the edge from `b`: itself, or the one before an arm of moves.
fn tester(f: &Func, a: &Analyses, b: Label) -> Option<Label>
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph b.id }
    ensures { OnGraph a.now.graph result }
{
    let block = &f.blocks[b.id as usize];
    let Term::Jump { .. } = block.term else {
        return Some(b);
    };
    if a.graph.npreds(b) == 1 && only_moves(f, block.insts) {
        Some(a.graph.pred(b, 0))
    } else {
        None
    }
}

fn test_at(f: &Func, b: Label) -> Option<Test> {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    match term {
        Term::Branch { test, .. } => Some(test),
        _ => None,
    }
}

/// Whether `at` asks for a tie of what the block above it orders, as a three-way comparison does,
/// and `to` tests the same value again. Once the answer is threaded, the tie may need no test.
fn passes_tie(f: &Func, a: &Analyses, at: Label, to: Label) -> bool {
    let above = a.dom.idom[at.id as usize % BLOCKS];
    let (Some(Test::Int { cond, lhs, rhs, .. }), Some(order), Some(next)) = (
        test_at(f, at),
        test_at(f, above),
        test_at(f, to),
    ) else {
        return false;
    };
    match (order, next) {
        (
            Test::Int {
                cond: by,
                lhs: x,
                rhs: y,
                ..
            },
            Test::Int { lhs: again, .. },
        ) => is_equality(cond) && !is_equality(by) && same_pair(lhs, rhs, x, y) && same(again, lhs),
        _ => false,
    }
}

/// Whether a line of the run computes the operand from registers.
fn computes(f: &Func, insts: Run, x: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Written::One { dst } = written_by(&inst) {
            if same(reg(dst), x) {
                return !matches!(inst, Inst::Move { .. } | Inst::Load { .. });
            }
        }
    }
    false
}

fn scales(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Div { .. } | Inst::Bin { op: BinOp::Mul, .. } = inst {
            return true;
        }
    }
    false
}

/// Whether arms with a copy of the block could not be flattened, as it multiplies, divides or branches, and
/// its end tests nothing that it computes.
fn bars_flattening(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let (insts, term) = (rows_of(f, b), f.blocks[b.id as usize].term);
    match term {
        Term::Branch {
            test: Test::Int { lhs, rhs, .. },
            ..
        } => !computes(f, insts, lhs) && !computes(f, insts, rhs),
        Term::Jump { .. } => scales(f, insts),
        _ => false,
    }
}

/// The block that `b` jumps to, if it only gives it such a bit.
fn bit_taker(f: &Func, a: &Analyses, b: Label) -> Option<Label>
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph b.id }
    ensures { OnGraph a.now.graph result }
{
    let (insts, term) = (rows_of(f, b), f.blocks[b.id as usize].term);
    let Term::Jump { to } = term else {
        return None;
    };
    if !in_order(&a.graph, to) || !only_moves(f, insts) || !gives_bit(f, a, insts, to) {
        return None;
    }
    Some(to)
}

fn leads_bit(f: &Func, a: &Analyses, b: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph b.id }
{
    match bit_taker(f, a, b) {
        Some(to) => bars_flattening(f, to),
        None => false,
    }
}

/// Whether the copy, in a loop, would take the code that computes with such a bit into its arm.
pub fn takes_bit(f: &Func, a: &Analyses, edge: Copied) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    if !in_order(&a.graph, edge.from) || !in_order(&a.graph, edge.to) {
        return false;
    }
    if a.loops.depth[edge.to.id as usize] == 0 || fills_vector(f, edge.to) {
        return false;
    }
    match edge.blocks {
        1 => leads_bit(f, a, edge.from),
        2 => leads_bit(f, a, edge.to),
        _ => false,
    }
}

/// Whether the edge, in a loop, gives a bound in place of the value that was tested against it or 0
/// in place of a difference of data, leaves an arm that gives a number for a test of floats, or
/// leaves a tie.
fn gives_bound(f: &Func, a: &Analyses, edge: Copied) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    if !in_order(&a.graph, edge.from) || !in_order(&a.graph, edge.to) {
        return false;
    }
    if fills_vector(f, edge.to) {
        return false;
    }
    let Some(at) = tester(f, a, edge.from) else {
        return false;
    };
    let Term::Branch { test, .. } = f.blocks[at.id as usize].term else {
        return false;
    };
    if a.loops.depth[at.id as usize] == 0 {
        return false;
    }
    let insts = f.blocks[edge.from.id as usize].insts;
    if let Test::Float { .. } = test {
        return at.id != edge.from.id && gives_one_number(f, insts);
    }
    if passes_tie(f, a, at, edge.to) {
        return true;
    }
    if orders_load(f, at, test) && gives_floor(f, a, insts, edge.to) {
        return true;
    }
    if at.id != edge.from.id && a.graph.npreds(edge.to) == 2 && gives_bit(f, a, insts, edge.to) {
        return true;
    }
    let Some(b) = bound_of(test) else {
        return false;
    };
    for row in insts.first..insts.first + insts.len {
        if let Inst::Move { dst, src } = f.insts[row as usize] {
            if same(src, imm(b.bits)) && meets_value(f, a, edge.to, dst, b.value) {
                return true;
            }
        }
    }
    false
}

/// Drops the copies that threading proposes for such edges.
pub fn spare(f: &Func, a: &Analyses, copies: &mut Copies)
    requires { Good f.now × Analyzed a.now f.now }
    ensures { OnlyListed copies.old copies.new }
{
    for k in 0..copies.take_all() {
        let edge = copies.list[k];
        if !gives_bound(f, a, edge) {
            copies.keep(edge);
        }
    }
}
