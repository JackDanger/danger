// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for a branch whose two short arms meet again but serve other branches too, as those
//! of the last tests of a derived comparison, of a match on its answer or of a `filter` do. With
//! its own arms it can be flattened.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from RattleLemmas.Options use IfSome };

use crate::analyses::Analyses;
use crate::blocks::{depends_on, is_empty, only_moves, rows_of};
use crate::branches::ties::next_in_row;
use crate::diamonds::costs::cost;
use crate::diamonds::counting::counts_past;
use crate::diamonds::{Threaded, input_of, reads_phi};
use crate::ssa::roles::Roles;
use crate::walk::deciding::ways::is_equality;
use crate::walk::threading::{Copied, Copies};
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Func, Inst, Operand, Term, Test};
use mid_flow::graph::Graph;
use mid_flow::loops;
use mid_func::operand::{is_imm, reg, same};

/// The most that each arm may do.
const MAX_COST: u32 = 1;

/// Longer arms have more moves than a few selects replace.
const MAX_ROWS: u32 = 8;

/// Whether data decide the test: it orders two registers, or compares floats.
fn orders(test: Test) -> bool {
    match test {
        Test::Int { cond, rhs, .. } => !is_equality(cond) && !is_imm(rhs),
        Test::Float { .. } => true,
    }
}

fn compares(test: Test) -> bool {
    match test {
        Test::Int { rhs, .. } => !is_imm(rhs),
        Test::Float { .. } => true,
    }
}

/// Whether an arm counts, as `count` does after the last test of a `filter`.
fn counts(f: &Func, yes: Label, no: Label) -> bool
    requires { Good f.now }
{
    let (one, other) = (rows_of(f, yes), rows_of(f, no));
    counts_past(f, one, other) || counts_past(f, other, one)
}

/// What the lines cost in a copy that one edge enters, which reads no phi register.
fn cost_alone(f: &Func, roles: &Roles, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut spent = 0u32;
    for first in insts.first..insts.first + insts.len {
        let takes = match f.insts[first as usize] {
            Inst::Move { dst, src } => reads_phi(roles, src) && !roles.is_phi(dst),
            _ => false,
        };
        if !takes {
            spent = spent.saturating_add(cost(f, roles, Run { first, len: 1 }));
        }
    }
    spent
}

/// Where the block jumps, if it is a short arm.
pub fn goes_to(f: &Func, a: &Analyses, roles: &Roles, arm: Label) -> Option<Label>
    requires { Good f.now }
{
    let at = arm.id as usize % BLOCKS;
    let Term::Jump { to } = f.blocks[at].term else {
        return None;
    };
    let insts = rows_of(f, arm);
    if insts.len > MAX_ROWS || a.loops.is_head[at] || cost_alone(f, roles, insts) > MAX_COST {
        return None;
    }
    Some(to)
}

fn loads_by(f: &Func, insts: Run, x: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let Operand::Reg { reg: read } = x else {
        return false;
    };
    for row in insts.first..insts.first + insts.len {
        if let Inst::Load { addr, .. } = f.insts[row as usize] {
            if depends_on(addr, read) {
                return true;
            }
        }
    }
    false
}

/// How many blocks of the order a search of a loop reads.
pub const MAX_SCANNED: usize = 512;

/// The block that comes `k` rows after the loop's head in the order.
pub fn after_head(f: &Func, g: &Graph, head: Label, k: usize) -> Option<Label>
    ensures { IfSome result λ b. b.id < f.now.nblocks }
{
    let row = (g.rank[head.id as usize % BLOCKS] as usize).saturating_add(k);
    if row >= g.norder || row >= BLOCKS {
        return None;
    }
    let block = g.order[row];
    if block.id as usize >= f.nblocks {
        return None;
    }
    Some(block)
}

/// Whether a block of the loop loads from an address that names the operand.
fn is_place(f: &Func, a: &Analyses, head: Label, x: Operand) -> bool
    requires { Good f.now }
{
    for k in 0..MAX_SCANNED {
        let Some(block) = after_head(f, &a.graph, head, k) else {
            break;
        };
        if a.loops.is_in(head, block) && loads_by(f, rows_of(f, block), x) {
            return true;
        }
    }
    false
}

/// Whether the arms hand on different places from which the loop loads, as a search for the best
/// item does. A select would make each turn wait for the last turn's load.
fn picks_place(f: &Func, a: &Analyses, head: Label, yes: Run, no: Run) -> bool
    requires { Good f.now × Within_ yes f.now.ninsts × Within_ no f.now.ninsts }
{
    for row in yes.first..yes.first + yes.len {
        if let Inst::Move { dst, src } = f.insts[row as usize] {
            let other = input_of(f, no, dst);
            if !same(src, other) && is_place(f, a, head, src) && is_place(f, a, head, other) {
                return true;
            }
        }
    }
    false
}

/// Whether the run writes `x` by adding a number to `from`.
fn steps(f: &Func, insts: Run, x: Operand, from: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Bin {
            op: BinOp::Add,
            dst,
            lhs,
            rhs,
            ..
        } = inst
        {
            if same(reg(dst), x) {
                return same(lhs, from) && is_imm(rhs);
            }
        }
    }
    false
}

/// How the values differ that two arms hand on.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Handed {
    Same,
    /// Each pair is two numbers, or a value and that value with a number added.
    Counts,
    Others,
}

fn what_is_handed(f: &Func, yes: Run, no: Run) -> Handed
    requires { Good f.now × Within_ yes f.now.ninsts × Within_ no f.now.ninsts }
{
    let mut found = Handed::Same;
    for row in yes.first..yes.first + yes.len {
        if let Inst::Move { dst, src } = f.insts[row as usize] {
            let other = input_of(f, no, dst);
            if same(src, other) {
                continue;
            }
            let are_numbers = is_imm(src) && is_imm(other);
            if !are_numbers && !steps(f, yes, src, other) && !steps(f, no, other, src) {
                return Handed::Others;
            }
            found = Handed::Counts;
        }
    }
    found
}

fn has_other_edges(a: &Analyses, to: Label) -> bool {
    (to.id as usize) < BLOCKS && a.graph.npreds(to) >= 2
}

#[derive(Clone, Copy)]
struct Edge {
    from: Label,
    to: Label,
}

/// The edges that lead to the two arms of a branch.
#[derive(Clone, Copy)]
struct Arms {
    yes: Edge,
    no: Edge,
}

/// The next edge, if this one leads to an empty block of its own, as threading leaves.
fn past_empty(f: &Func, a: &Analyses, edge: Edge) -> Edge
    requires { Good f.now }
{
    let Term::Jump { to } = f.blocks[edge.to.id as usize % BLOCKS].term else {
        return edge;
    };
    if has_other_edges(a, edge.to) || !is_empty(f, edge.to) {
        return edge;
    }
    Edge { from: edge.to, to }
}

/// Whether the block only orders, under a branch whose other way is one of the arms, as the second
/// test of `&&` does. Both branches can then be flattened.
fn is_second(f: &Func, a: &Analyses, roles: &Roles, b: Label, test: Test, arms: Arms) -> bool
    requires { Good f.now }
{
    let above = a.dom.idom[b.id as usize % BLOCKS];
    let Term::Branch { yes, no, .. } = f.blocks[above.id as usize % BLOCKS].term else {
        return false;
    };
    let other = if yes.id == b.id { no } else { yes };
    let is_equal = matches!(test, Test::Int { cond, .. } if is_equality(cond));
    (yes.id == b.id || no.id == b.id)
        && (other.id == arms.yes.to.id || other.id == arms.no.to.id)
        && !is_equal
        && cost(f, roles, rows_of(f, b)) <= MAX_COST
}

/// Whether the branch at the end of `b` gains by arms of its own. Outside loops it must be such a
/// test, or order two registers and pick numbers or count, as a comparison that stays a call does.
fn pays(f: &Func, a: &Analyses, roles: &Roles, b: Label, test: Test, arms: Arms) -> bool
    requires { Good f.now × Linked a.now.graph × InOrder a.now.graph b.id × (b.id < BLOCKS) }
{
    let (yes, no) = (arms.yes.to, arms.no.to);
    let is_shared = has_other_edges(a, yes) || has_other_edges(a, no);
    if !is_shared || yes.id == no.id {
        return false;
    }
    let (Some(one), Some(other)) = (goes_to(f, a, roles, yes), goes_to(f, a, roles, no)) else {
        return false;
    };
    if one.id != other.id {
        return false;
    }
    let (first, second) = (rows_of(f, yes), rows_of(f, no));
    let handed = what_is_handed(f, first, second);
    let second_test = is_second(f, a, roles, b, test, arms);
    let loops::Within::Loop { head } = a.loops.innermost(b) else {
        return (handed == Handed::Counts && orders(test))
            || (handed != Handed::Same && second_test);
    };
    // A select of the same values is free, and one of numbers or counts is a flag.
    let gains = match handed {
        Handed::Same | Handed::Counts => true,
        Handed::Others => orders(test) || second_test || counts(f, yes, no),
    };
    gains && !picks_place(f, a, head, first, second)
}

/// Whether the block only moves values and jumps to `next`.
fn hands_on(f: &Func, a: &Analyses, b: Label, next: Label) -> bool
    requires { Good f.now }
{
    let at = b.id as usize % BLOCKS;
    let Term::Jump { to } = f.blocks[at].term else {
        return false;
    };
    let insts = rows_of(f, b);
    to.id == next.id && insts.len <= MAX_ROWS && !a.loops.is_head[at] && only_moves(f, insts)
}

/// The edge from the arm to a join that hands its values on to where the other arm goes.
fn way_on(f: &Func, a: &Analyses, roles: &Roles, arm: Label, other: Label) -> Option<Edge>
    requires { Good f.now }
{
    let (near, far) = (goes_to(f, a, roles, arm)?, goes_to(f, a, roles, other)?);
    let are_own = !has_other_edges(a, arm) && !has_other_edges(a, other);
    if are_own && near.id != far.id && hands_on(f, a, near, far) {
        Some(Edge {
            from: arm,
            to: near,
        })
    } else {
        None
    }
}

/// The arms of a test of two registers in a loop, where one of them ends in such a block, as the
/// answer of a search does that is built as `Err` and then taken apart.
fn past_join(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    b: Label,
    test: Test,
    near: Arms,
) -> Option<Arms>
    requires { Good f.now }
{
    if a.loops.depth[b.id as usize % BLOCKS] == 0 || !compares(test) {
        return None;
    }
    if let Some(yes) = way_on(f, a, roles, near.yes.to, near.no.to) {
        return Some(Arms { yes, ..near });
    }
    let no = way_on(f, a, roles, near.no.to, near.yes.to)?;
    Some(Arms { no, ..near })
}

/// Whether the block above tests the same floats and leads to one of the arms too. The two tests
/// are to be joined.
fn follows_like_test(f: &Func, a: &Analyses, b: Label, yes: Label, no: Label) -> bool {
    let above = a.dom.idom[b.id as usize % BLOCKS];
    let end = f.blocks[above.id as usize % BLOCKS].term;
    let Term::Branch { yes: first, .. } = end else {
        return false;
    };
    let is_next = match next_in_row(f, above) {
        Some(next) => next.id == b.id,
        None => false,
    };
    is_next && (first.id == yes.id || first.id == no.id)
}

/// The arms of such a branch at the end of `b`.
fn arms_at(f: &Func, a: &Analyses, roles: &Roles, b: Label) -> Option<Arms>
    requires { Good f.now × Linked a.now.graph × InOrder a.now.graph b.id × (b.id < BLOCKS) }
{
    let Term::Branch { test, yes, no } = f.blocks[b.id as usize].term else {
        return None;
    };
    if follows_like_test(f, a, b, yes, no) {
        return None;
    }
    let near = Arms {
        yes: Edge { from: b, to: yes },
        no: Edge { from: b, to: no },
    };
    if pays(f, a, roles, b, test, near) {
        return Some(near);
    }
    let far = Arms {
        yes: past_empty(f, a, near.yes),
        no: past_empty(f, a, near.no),
    };
    if pays(f, a, roles, b, test, far) {
        Some(far)
    } else {
        past_join(f, a, roles, b, test, far)
    }
}

/// Proposes a copy of the arm, if other edges lead to it.
pub fn propose(a: &Analyses, copies: &mut Copies, ends: &mut Threaded, from: Label, to: Label)
    ensures { OnlyListed copies.old copies.new }
{
    if has_other_edges(a, to) {
        let blocks = 1;
        ends.add(copies, Copied { from, to, blocks });
    }
}

/// Adds the copies to those that threading proposes, whose `ends` are marked.
pub fn part(f: &Func, a: &Analyses, roles: &Roles, copies: &mut Copies, ends: &mut Threaded)
    requires { Good f.now × Linked a.now.graph }
    ensures { OnlyListed copies.old copies.new }
{
    for i in 0..a.graph.norder {
        let b = a.graph.order[i];
        if b.id as usize >= BLOCKS {
            continue;
        }
        let Some(arms) = arms_at(f, a, roles, b) else {
            continue;
        };
        if !ends.touches(b) && !ends.touches(arms.yes.from) && !ends.touches(arms.no.from) {
            propose(a, copies, ends, arms.yes.from, arms.yes.to);
            propose(a, copies, ends, arms.no.from, arms.no.to);
        }
    }
}
