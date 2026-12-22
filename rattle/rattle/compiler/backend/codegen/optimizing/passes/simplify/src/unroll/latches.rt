// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parts a loop in two where one way round steps the counter that its head tests and the others set
//! it anew, as `flat_map` does when it takes the next part. Those others get a head of their own,
//! so that the way which steps is an inner loop.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::marks::Marks;
use crate::analyses::{Analyses, marks};
use crate::blocks::{in_order, input_from, way_to};
use crate::branches::copies::{has_room, may_grow, redirect};
use crate::ssa::roles::{Role, Roles};
use crate::unroll::counted::Tables;
use crate::unroll::inputs::number_in;
use crate::unroll::measure::def;
use crate::unroll::peel::{Loop, code_in};
use crate::unroll::states::StateWriters;
use check_reshape::Origin;
use ids::Label;
use mid::{BLOCKS, BinOp, Func, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{reg, same};

/// How many operations with a number a step may take.
const MAX_DEPTH: u32 = 2;

/// As a walk over the set bits of a word does.
fn clears_bits(line: Inst, word: Reg) -> bool {
    match line {
        Inst::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => same(lhs, reg(word)) || same(rhs, reg(word)),
        _ => false,
    }
}

/// Whether the operand is the counter, or comes from it by operations with numbers or a mask.
fn comes_from(f: &Func, rows: &Tables, a: Operand, counter: Reg) -> bool
    requires { Good f.now }
{
    let mut at = a;
    for nth_turn in 0..MAX_DEPTH {
        if same(at, reg(counter)) {
            return true;
        }
        let Operand::Reg { reg: made } = at else {
            return false;
        };
        if clears_bits(def(f, rows, made), counter) {
            return true;
        }
        let Inst::Bin {
            lhs,
            rhs: Operand::Imm { .. },
            ..
        } = def(f, rows, made)
        else {
            return false;
        };
        at = lhs;
    }
    same(at, reg(counter))
}

fn is_tested(turns: &Loop, rows: &Tables, counter: Reg) -> bool
    requires { Turns turns.now }
{
    let block = turns.f.blocks[turns.head.id as usize];
    let term = block.term;
    let Term::Branch {
        test: Test::Int { lhs, rhs, .. },
        ..
    } = term
    else {
        return false;
    };
    comes_from(turns.f, rows, lhs, counter) || comes_from(turns.f, rows, rhs, counter)
}

/// The one block whose way round steps the counter, if every other sets it anew and there is one.
fn stepping_latch(turns: &Loop, rows: &Tables, phi: Reg, counter: Reg) -> Option<Label>
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    let mut found = None;
    let mut is_set = false;
    for k in 0..g.npreds(turns.head) {
        let from = g.pred(turns.head, k);
        if !turns.has(from) {
            continue;
        }
        let input = input_from(turns.f, from, phi)?;
        if !comes_from(turns.f, rows, input, counter) {
            is_set = true;
            continue;
        }
        if let Some(_) = found {
            return None;
        }
        if same(input, reg(counter)) {
            return None;
        }
        found = Some(from);
    }
    if is_set { found } else { None }
}

/// A way with fewer lines only passes over an empty part, and seldom runs.
const MIN_WORK: u32 = 3;

fn work_in(f: &Func, b: Label) -> u32
    requires { Good f.now }
{
    if b.id as usize >= f.nblocks {
        return 0;
    }
    code_in(f, f.blocks[b.id as usize].insts)
}

/// Whether the way that steps does some work. A check may part its last lines from the rest.
fn does_work(turns: &Loop, latch: Label) -> bool
    requires { Good turns.now.f.now }
{
    let head = work_in(turns.f, turns.head);
    let above = turns.analyses.dom.idom[latch.id as usize % BLOCKS];
    let rest = if latch.id == turns.head.id {
        0
    } else if above.id == turns.head.id {
        work_in(turns.f, latch)
    } else {
        work_in(turns.f, latch).saturating_add(work_in(turns.f, above))
    };
    head.saturating_add(rest) >= MIN_WORK
}

/// Whether every other edge into the head sets the counter to a number, as the way into an inner
/// loop does. The search in a slice's `split` is such a loop, however few its lines.
fn restarts(turns: &Loop, rows: &Tables, phi: Reg, latch: Label) -> bool
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    for k in 0..g.npreds(turns.head) {
        let from = g.pred(turns.head, k);
        if from.id != latch.id && !gives_number(turns.f, rows, from, phi) {
            return false;
        }
    }
    true
}

fn gives_number(f: &Func, rows: &Tables, from: Label, phi: Reg) -> bool
    requires { Good f.now }
{
    if from.id as usize >= f.nblocks {
        return false;
    }
    let Some(input) = input_from(f, from, phi) else {
        return false;
    };
    number_in(f, rows, input).is_some()
}

/// Leads every edge into the head but the latch's through a new block.
fn add_head(turns: &Loop, out: &mut Func, origins: &mut [Origin], latch: Label)
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let outer = way_to(out, origins, turns.head);
    let g = &turns.analyses.graph;
    for k in 0..g.npreds(turns.head) {
        let from = g.pred(turns.head, k);
        if from.id != latch.id && (from.id as usize) < out.nblocks {
            redirect(out, from, turns.head, outer);
        }
    }
}

/// Whether some loop has such a latch.
pub fn finds(f: &Func, analyses: &Analyses, roles: &Roles, rows: &Tables) -> bool
    requires { Good f.now × Analyzed analyses.now f.now }
{
    if !may_grow(f) {
        return false;
    }
    for r in 0..f.nregs {
        let Role::Phi {
            block: head,
            result,
            ..
        } = roles.of[r]
        else {
            continue;
        };
        if !in_order(&analyses.graph, head) || !analyses.loops.is_head[head.id as usize] {
            continue;
        }
        let turns = Loop { f, analyses, head };
        let phi = Reg { id: r as u32 };
        if is_tested(&turns, rows, result) && stepping_latch(&turns, rows, phi, result).is_some() {
            return true;
        }
    }
    false
}

/// Adds the heads to `out`, a copy of `f`. Returns whether it added any.
pub fn part<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    w: &StateWriters,
    parted: &mut Marks,
) -> bool
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    marks::clear(parted, f.nblocks);
    let mut any = false;
    for r in 0..f.nregs {
        let Role::Phi {
            block: head,
            result,
            ..
        } = w.roles.of[r]
        else {
            continue;
        };
        if !has_room(out) || !in_order(&analyses.graph, head) {
            continue;
        }
        let turns = Loop { f, analyses, head };
        let at = head.id as usize;
        if parted[at] || !analyses.loops.is_head[at] || !is_tested(&turns, w.rows, result) {
            continue;
        }
        let phi = Reg { id: r as u32 };
        if let Some(latch) = stepping_latch(&turns, w.rows, phi, result) {
            if does_work(&turns, latch) || restarts(&turns, w.rows, phi, latch) {
                add_head(&turns, out, origins, latch);
                parted[at] = true;
                any = true;
            }
        }
    }
    any
}
