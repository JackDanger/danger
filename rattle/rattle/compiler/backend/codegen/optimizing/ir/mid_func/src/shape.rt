// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Well-formedness: every label, register and run is in bounds, so a pass can read the function.

ghost { from Rattle.mid.specs.Edges use case_count };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost {
  from Rattle.mid.specs.Shape use
    Below, InstRuns, Listed, Shaped, TermRuns, Worded, addr_regs, base_regs, index_regs,
    operand_regs, test_regs
};
ghost { from Rattle.mid_func.specs.Filled use Room, ids_of };
ghost {
  from Rattle.mid_func.specs.Fits use
    BlockFits, CommonEndFits, CommonFits, Counted, EndFits, InstFits, RowsFit
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::regs;
use crate::regs::Regs;
use ids::{Label, MAX_WORDS, Run};
use mid::{
    Addr, BLOCKS, Base, Block, Func, INSTS, Index, Inst, LISTS, Operand, REGS, Reg, Term, Test,
};
use support::run::within;

fn is_list(run: Run, count: usize) -> bool
    ensures { T result → Listed run count }
{
    run.len as usize <= MAX_WORDS && within(run, count)
}

fn are_known(f: &Func, list: &Regs) -> bool
    requires { Sized f.now × Room list.now }
    ensures { T result → Below f.now.nregs (ids_of list.now) }
{
    for k in 0..list.len {
        if list.regs[k].id as usize >= f.nregs {
            return false;
        }
    }
    true
}

fn is_known(f: &Func, r: Reg) -> bool
    ensures { T result → r.id < f.now.nregs }
{
    (r.id as usize) < f.nregs
}

fn holds(f: &Func, a: Operand) -> bool
    ensures { T result → Below f.now.nregs (operand_regs a) }
{
    match a {
        Operand::Reg { reg } => is_known(f, reg),
        Operand::Imm { .. } => true,
    }
}

/// Whether the line that writes `dst` and reads `a` and `b` fits.
fn fits_two(f: &Func, dst: Reg, a: Operand, b: Operand) -> bool
    ensures {
        T result
        → (dst.id < f.now.nregs)
          × Below f.now.nregs (operand_regs a)
          × Below f.now.nregs (operand_regs b)
    }
{
    if !is_known(f, dst) {
        return false;
    }
    if !holds(f, a) {
        return false;
    }
    holds(f, b)
}

fn base_fits(f: &Func, base: Base) -> bool
    ensures { T result → Below f.now.nregs (base_regs base) }
{
    match base {
        Base::Reg { reg } => is_known(f, reg),
        Base::Area => true,
    }
}

fn index_fits(f: &Func, index: Index) -> bool
    ensures { T result → Below f.now.nregs (index_regs index) }
{
    match index {
        Index::Scaled { reg, .. } => is_known(f, reg),
        Index::None => true,
    }
}

fn addr_fits(f: &Func, addr: Addr) -> bool
    ensures { T result → Below f.now.nregs (addr_regs addr) }
{
    if !base_fits(f, addr.base) {
        return false;
    }
    index_fits(f, addr.index)
}

fn test_fits(f: &Func, test: Test) -> bool
    ensures { T result → Below f.now.nregs (test_regs test) }
{
    match test {
        Test::Int { lhs, rhs, .. } => {
            if !holds(f, lhs) {
                return false;
            }
            holds(f, rhs)
        }
        Test::Float { lhs, rhs, .. } => {
            if !is_known(f, lhs) {
                return false;
            }
            is_known(f, rhs)
        }
    }
}

/// Whether the line that writes `dst` and reads `addr` fits.
fn fits_addr(f: &Func, dst: Reg, addr: Addr) -> bool
    ensures { T result → (dst.id < f.now.nregs) × Below f.now.nregs (addr_regs addr) }
{
    if !is_known(f, dst) {
        return false;
    }
    addr_fits(f, addr)
}

fn fits_store(f: &Func, addr: Addr, src: Operand) -> bool
    ensures { T result → Below f.now.nregs (addr_regs addr) × Below f.now.nregs (operand_regs src) }
{
    if !addr_fits(f, addr) {
        return false;
    }
    holds(f, src)
}

fn fits_test(f: &Func, dst: Reg, test: Test) -> bool
    ensures { T result → (dst.id < f.now.nregs) × Below f.now.nregs (test_regs test) }
{
    if !is_known(f, dst) {
        return false;
    }
    test_fits(f, test)
}

fn fits_select(f: &Func, dst: Reg, test: Test, a: Operand, b: Operand) -> bool
    ensures {
        T result
        → (dst.id < f.now.nregs)
          × Below f.now.nregs (test_regs test)
          × Below f.now.nregs (operand_regs a)
          × Below f.now.nregs (operand_regs b)
    }
{
    if !test_fits(f, test) {
        return false;
    }
    fits_two(f, dst, a, b)
}

/// Whether a common line fits, read straight from its fields. None for the others.
fn common_fits(f: &Func, inst: &Inst) -> Option<bool>
    ensures { CommonFits f.now inst.now result }
{
    let none = Operand::Imm { bits: 0 };
    if let Inst::Move { dst, src } = *inst {
        return Some(fits_two(f, dst, src, none));
    }
    match *inst {
        Inst::Nop => Some(true),
        Inst::Bin { dst, lhs, rhs, .. } => Some(fits_two(f, dst, lhs, rhs)),
        Inst::Lanes { dst, lhs, rhs, .. } => Some(fits_two(f, dst, lhs, rhs)),
        Inst::Zext { dst, src, .. } => Some(fits_two(f, dst, Operand::Reg { reg: src }, none)),
        Inst::AssumeFits { dst, src, .. } => Some(fits_two(
            f,
            dst,
            Operand::Reg { reg: src },
            none,
        )),
        Inst::Load { dst, addr, .. } => Some(fits_addr(f, dst, addr)),
        Inst::Store { addr, src, .. } => Some(fits_store(f, addr, src)),
        Inst::Set { test, dst } => Some(fits_test(f, dst, test)),
        Inst::Select { test, dst, yes, no } => Some(fits_select(f, dst, test, yes, no)),
        Inst::Lea { dst, addr } => Some(fits_addr(f, dst, addr)),
        Inst::Havoc { dst } => Some(is_known(f, dst)),
        _ => None,
    }
}

fn has_lists(f: &Func, inst: &Inst) -> bool
    ensures { T result → InstRuns f.now inst.now }
{
    if let Inst::Call { args, results, .. } = *inst {
        return is_list(args, f.noperands) && is_list(results, f.nresults);
    }
    true
}

fn inst_fits(f: &Func, inst: &Inst, list: &mut Regs) -> bool
    requires { Sized f.now × Room list.old }
    ensures { Room list.new × (T result → InstFits f.now inst.now) }
{
    if let Some(fits) = common_fits(f, inst) {
        return fits;
    }
    if !has_lists(f, inst) {
        return false;
    }
    regs::reads(f, inst, list);
    if !are_known(f, list) {
        return false;
    }
    regs::writes(f, inst, list);
    are_known(f, list)
}

fn has_rows(f: &Func, term: &Term) -> bool
    ensures { T result → TermRuns f.now term.now }
{
    match *term {
        Term::Switch { cases, .. } => within(cases, f.ncases),
        Term::Return { values } => is_list(values, f.noperands),
        Term::Jump { .. } | Term::Branch { .. } | Term::Stuck => true,
    }
}

/// Whether an edge may go there: block 0 has no way in.
fn goes_in(f: &Func, to: Label) -> bool
    ensures { T result → (0 < to.id) × (to.id < f.now.nblocks) }
{
    if to.id == 0 {
        return false;
    }
    (to.id as usize) < f.nblocks
}

/// Whether a common end fits, read straight from its fields. None for the others.
fn common_end_fits(f: &Func, term: &Term) -> Option<bool>
    ensures { CommonEndFits f.now term.now result }
{
    match *term {
        Term::Stuck => Some(true),
        Term::Jump { to } => Some(goes_in(f, to)),
        Term::Branch { test, yes, no } => {
            if !goes_in(f, yes) {
                return Some(false);
            }
            if !goes_in(f, no) {
                return Some(false);
            }
            Some(test_fits(f, test))
        }
        Term::Switch { .. } | Term::Return { .. } => None,
    }
}

#[inline(always)]
fn end_fits(f: &Func, term: &Term, list: &mut Regs) -> bool
    requires { Sized f.now × Room list.old }
    ensures { Room list.new × (T result → EndFits f.now term.now) }
{
    if let Some(fits) = common_end_fits(f, term) {
        return fits;
    }
    if !has_rows(f, term) {
        return false;
    }
    for k in 0..regs::edges(term) {
        let to = regs::edge(f, term, k).id as usize;
        if to == 0 || to >= f.nblocks {
            return false;
        }
    }
    regs::term_reads(f, term, list);
    are_known(f, list)
}

fn block_fits(f: &Func, b: &Block, list: &mut Regs) -> bool
    requires { Sized f.now × Room list.old }
    ensures { Room list.new × (T result → BlockFits f.now b.now) }
{
    within(b.insts, f.ninsts) && end_fits(f, &b.term, list)
}

/// Every row of the table, whether or not a block holds it, so that a pass can walk the table.
fn insts_fit(f: &Func, list: &mut Regs) -> bool
    requires { Sized f.now × Room list.old }
    ensures { Room list.new × (T result → RowsFit f.now) }
{
    for i in 0..f.ninsts {
        if !inst_fits(f, &f.insts[i], list) {
            return false;
        }
    }
    true
}

fn case_count(term: &Term) -> usize
    ensures { result ≡ case_count term.now }
{
    match *term {
        Term::Switch { cases, .. } => cases.len as usize,
        Term::Jump { .. } | Term::Branch { .. } | Term::Return { .. } | Term::Stuck => 0,
    }
}

fn counts_fit(f: &Func) -> bool
    ensures { T result → Counted f.now }
{
    f.nblocks <= BLOCKS
        && f.ninsts <= INSTS
        && f.noperands <= LISTS
        && f.nresults <= LISTS
        && f.ncases <= LISTS
        && f.nregs <= REGS
}

/// Whether every row, run and name lies in its table, no edge goes to block 0, and the switches
/// have at most `ncases` cases in all, which bounds the number of edges.
pub fn fits(f: &Func) -> bool
    ensures { T result → Sized f.now × Shaped f.now }
{
    if !fits_around_rows(f) {
        return false;
    }
    let mut list = Regs::new();
    insts_fit(f, &mut list)
}

/// What `fits` asks but that each row of the table of lines fits.
pub fn fits_around_rows(f: &Func) -> bool
    ensures { T result → Sized f.now × (RowsFit f.now → Shaped f.now) }
{
    if f.full || f.nblocks == 0 || !counts_fit(f) || !is_list(f.params, f.nresults) {
        return false;
    }
    let mut list = Regs::new();
    for k in 0..f.params.len {
        if f.results[(f.params.first + k) as usize].id as usize >= f.nregs {
            return false;
        }
    }
    note_words(f);
    let mut cases = 0;
    for b in 0..f.nblocks {
        if !block_fits(f, &f.blocks[b], &mut list) {
            return false;
        }
        cases += case_count(&f.blocks[b].term);
    }
    cases <= f.ncases
}

/// It does nothing. Its proof shows that each number in the tables fits its type.
fn note_words(f: &Func)
    ensures { Worded f.now }
{
    'typed: {
        let _same = f;
    }
}
