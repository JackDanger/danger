// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks a function against its source after loads moved to the blocks before their heads: each
//! block stays, loses its planned load to a move, is an empty block that loads for its head, or
//! loads for both arms of its branch.

ghost { from Rattle.check_reshape.specs.Paths use code_at, line_at, lines };
ghost { from Rattle.mid.specs.Graph use graph, jump, line_of, plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.mid.types use Func, Inst, Operand };
ghost {
  from Rattle.simplify.specs.Bounds.Copying use
    AvoidsPlans, CarriesAt, Chosen as Chosen_, Forks, Moved as Moved_, PlansFit, load_plan, plan_of
};
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Variants use a_inst_load };
ghost { from Rattle.simplify_theory.specs.Carried use Carried, Still };
ghost { from Rattle.simplify_theory.specs.Uses use All };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from std.Option use none };

use crate::blocks::depends_on;
use crate::diamonds::forks::differ_by_number;
use crate::edit;
use crate::edit::Written;
use crate::motion::carried::{Load, Plans};
use crate::motion::hoist_check::same_term;
use crate::walk::memory::carrying::are_apart;
use check_reshape::{equal, is_nop};
use ids::Label;
use machine::{Scale, Width};
use mid::{Addr, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, same, same_addr, same_test};
use mid_func::regs::{edge, edges};
use support::word;

fn is_planned(plans: &Plans, b: Label) -> bool
    requires { PlansFit plans.now × (b.id < BLOCKS) }
    ensures { result ≡ false → plan_of plans.now b.id ≡ none }
{
    match plans.of[b.id as usize] {
        None => false,
        Some(_) => true,
    }
}

/// Whether no edge of the block's terminator goes to a block that lost a load.
fn avoids_plans(f: &Func, plans: &Plans, b: usize) -> bool
    requires { Good f.now × PlansFit plans.now × (b < f.now.nblocks) }
    ensures { T result → AvoidsPlans f.now plans.now b }
{
    let term = &f.blocks[b].term;
    for k in 0..edges(term) {
        if is_planned(plans, edge(f, term, k)) {
            return false;
        }
    }
    true
}

/// Whether the rows are the same on both sides.
fn same_rows(source: &Func, target: &Func, first: u32, first2: u32, len: u32) -> bool
    requires {
        Sized source.now × Sized target.now × (first + len ≤ INSTS) × (first2 + len ≤ INSTS)
    }
    ensures {
        T result → lines target.now first2 (first2 + len) ≡ lines source.now first (first + len)
    }
{
    for k in 0..len {
        if !equal::inst(source, target, (first + k) as usize, (first2 + k) as usize) {
            return false;
        }
    }
    true
}

/// Whether the line leaves the bytes at the address alone, and the address's registers.
fn is_still(inst: &Inst, width: Width, addr: Addr) -> bool
    ensures { T result → (f : Func) → Still width addr (line_of f inst.now) }
{
    if is_nop(inst) {
        return true;
    }
    if let Inst::Store { w, addr: at, .. } = *inst {
        return are_apart(w, at, width, addr);
    }
    match edit::written_by(inst) {
        Written::One { dst } => !depends_on(addr, dst),
        Written::None | Written::Many { .. } => false,
    }
}

fn all_still(f: &Func, first: u32, len: u32, width: Width, addr: Addr) -> bool
    requires { Sized f.now × (first + len ≤ INSTS) }
    ensures { T result → All (Still width addr) (lines f.now first (first + len)) }
{
    for k in 0..len {
        if !is_still(&f.insts[(first + k) as usize], width, addr) {
            return false;
        }
    }
    true
}

fn is_move_of(target: &Func, row: usize, dst: Reg, held: Reg) -> bool
    requires { row < INSTS }
    ensures { T result → line_at target.now row ≡ plain (Inst.Move dst (Operand.Reg held)) }
{
    if let Inst::Move { dst: dst2, src } = target.insts[row] {
        if let Operand::Reg { reg } = src {
            if dst2.id == dst.id {
                return reg.id == held.id;
            }
        }
    }
    false
}

/// Whether the row of the source is the load and that of the target the move from `held`.
fn is_moved(source: &Func, target: &Func, load: Load, row: usize, row2: usize) -> bool
    requires { (row < INSTS) × (row2 < INSTS) }
    ensures { T result → Moved_ source.now target.now load row row2 }
{
    if let Inst::Load { w, dst, addr } = source.insts[row] {
        if w == load.w {
            if same_addr(addr, load.addr) {
                return is_move_of(target, row2, dst, load.held);
            }
        }
    }
    false
}

/// Whether the target's block is the source's with its load now a move.
fn head_holds(source: &Func, target: &Func, plans: &Plans, b: usize, load: Load) -> bool
    requires {
        Good source.now
        × Good target.now
        × PlansFit plans.now
        × (b < source.now.nblocks)
        × (b < target.now.nblocks)
        × (plan_of plans.now b ≡ load_plan load)
    }
    ensures { T result → CarriesAt source.now target.now plans.now b }
{
    let code = &source.blocks[b];
    let code2 = &target.blocks[b];
    let insts = code.insts;
    let insts2 = code2.insts;
    if insts.len != insts2.len {
        return false;
    }
    if load.at >= insts.len {
        return false;
    }
    if (load.held.id as usize) < source.nregs {
        return false;
    }
    if !same_term(source, target, &code.term, &code2.term) {
        return false;
    }
    if !avoids_plans(source, plans, b) {
        return false;
    }
    let at = load.at;
    if !same_rows(source, target, insts.first, insts2.first, at) {
        return false;
    }
    if !all_still(source, insts.first, at, load.w, load.addr) {
        return false;
    }
    let row = (insts.first + at) as usize;
    let row2 = (insts2.first + at) as usize;
    if !is_moved(source, target, load, row, row2) {
        return false;
    }
    let after = at + 1;
    same_rows(
        source,
        target,
        insts.first + after,
        insts2.first + after,
        insts.len - after,
    )
}

/// Whether the target's block is the source's.
fn stays_holds(source: &Func, target: &Func, plans: &Plans, b: usize) -> bool
    requires {
        Good source.now
        × Good target.now
        × PlansFit plans.now
        × (b < source.now.nblocks)
        × (b < target.now.nblocks)
        × (plan_of plans.now b ≡ none)
    }
    ensures { T result → CarriesAt source.now target.now plans.now b }
{
    let code = &source.blocks[b];
    let code2 = &target.blocks[b];
    if code.insts.len != code2.insts.len {
        return false;
    }
    if !same_term(source, target, &code.term, &code2.term) {
        return false;
    }
    if !avoids_plans(source, plans, b) {
        return false;
    }
    same_rows(
        source,
        target,
        code.insts.first,
        code2.insts.first,
        code.insts.len,
    )
}

fn is_load_of(target: &Func, row: usize, load: Load) -> bool
    requires { row < INSTS }
    ensures { T result → line_at target.now row ≡ plain (a_inst_load load.w load.held load.addr) }
{
    if let Inst::Load { w, dst, addr } = target.insts[row] {
        if w == load.w {
            if same_addr(addr, load.addr) {
                return dst.id == load.held.id;
            }
        }
    }
    false
}

/// Whether the target's block loads for the head, where the source's block only jumps there.
fn fill_holds(target: &Func, b: usize, to: Label, load: Load) -> bool
    requires { Good target.now × (b < target.now.nblocks) }
    ensures {
        T result
        → code_at target.now b ≡ (plain (a_inst_load load.w load.held load.addr) ∷ [], jump to.id)
    }
{
    let code2 = &target.blocks[b];
    if code2.insts.len != 1 {
        return false;
    }
    if let Term::Jump { to: to2 } = code2.term {
        if to.id == to2.id {
            return is_load_of(target, code2.insts.first as usize, load);
        }
    }
    false
}

/// Whether the row is the distance of `one` where the test holds and else that of `other`, in a new
/// register, and the next row loads at that distance.
fn is_choice_of(
    source: &Func,
    target: &Func,
    row: usize,
    test: Test,
    one: Load,
    other: Load,
) -> bool
    requires { row + 1 < INSTS }
    ensures { T result → Chosen_ source.now target.now row test one other }
{
    let Inst::Select {
        test: own,
        dst,
        yes,
        no,
    } = target.insts[row]
    else {
        return false;
    };
    let addr = Addr {
        base: one.addr.base,
        index: Index::Scaled {
            reg: dst,
            scale: Scale::X1,
        },
        disp: 0,
    };
    dst.id as usize >= source.nregs
        && same_test(own, test)
        && same(yes, imm(word::unsigned(one.addr.disp as i64)))
        && same(no, imm(word::unsigned(other.addr.disp as i64)))
        && differ_by_number(one.addr, other.addr)
        && is_load_of(target, row + 1, Load { addr, ..one })
}

/// Whether the target's block is the source's, and then loads for both arms of its branch.
fn fork_holds(source: &Func, target: &Func, b: usize, test: Test, one: Load, other: Load) -> bool
    requires {
        Good source.now × Good target.now × (b < source.now.nblocks) × (b < target.now.nblocks)
    }
    ensures { T result → Forks source.now target.now b test one other }
{
    let code = &source.blocks[b];
    let code2 = &target.blocks[b];
    let len = code.insts.len;
    if one.w != other.w || one.held.id != other.held.id || code2.insts.len <= len {
        return false;
    }
    if !same_term(source, target, &code.term, &code2.term) {
        return false;
    }
    if !same_rows(source, target, code.insts.first, code2.insts.first, len) {
        return false;
    }
    let row = (code2.insts.first + len) as usize;
    if code2.insts.len == len + 1 {
        return same_addr(one.addr, other.addr) && is_load_of(target, row, one);
    }
    code2.insts.len == len + 2 && is_choice_of(source, target, row, test, one, other)
}

fn block_holds(source: &Func, target: &Func, plans: &Plans, b: usize) -> bool
    requires {
        Good source.now
        × Good target.now
        × PlansFit plans.now
        × (b < source.now.nblocks)
        × (b < target.now.nblocks)
    }
    ensures { T result → CarriesAt source.now target.now plans.now b }
{
    if let Some(load) = plans.of[b] {
        return head_holds(source, target, plans, b, load);
    }
    let code = &source.blocks[b];
    if code.insts.len == 0 {
        if let Term::Jump { to } = code.term {
            if let Some(load) = plans.of[to.id as usize] {
                return fill_holds(target, b, to, load);
            }
        }
    }
    if let Term::Branch { test, yes, no } = code.term {
        if let (Some(one), Some(other)) = (plans.of[yes.id as usize], plans.of[no.id as usize]) {
            return fork_holds(source, target, b, test, one, other);
        }
    }
    stays_holds(source, target, plans, b)
}

/// Whether `target` is `source` with the planned loads moved.
pub fn holds(source: &Func, target: &Func, plans: &Plans) -> bool
    requires { Good source.now × Good target.now × PlansFit plans.now }
    ensures { T result → Carried (graph source.now) (graph target.now) }
{
    if source.nblocks != target.nblocks {
        return false;
    }
    if source.area != target.area {
        return false;
    }
    if !equal::results(source, target, source.params, target.params) {
        return false;
    }
    if let Some(_) = plans.of[0] {
        return false;
    }
    for b in 0..source.nblocks {
        if !block_holds(source, target, plans, b) {
            return false;
        }
    }
    true
}
