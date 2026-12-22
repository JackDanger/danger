// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copying and renaming, for the steps that build a function anew in a spare one.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.mid.specs.Graph use end_of, line_of };
ghost { from Rattle.mid.specs.Grown use AreOpen, RowsGrew, RowsStay, Sized };
ghost {
  from Rattle.mid.specs.Shape use
    Below as Below_, InstRuns, TermRuns, Within as Within_, addr_regs, end_regs, line_reads,
    operand_regs, operands_regs, test_regs
};
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS, LISTS, REGS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.simplify.specs.Fitting use Fitting };
ghost { from Rattle.simplify.specs.Checks.Forming use OutIs, WrittenIs };
ghost {
  from Rattle.simplify.specs.Kept use
    Copied, Good, Took_blocks, Took_cases, Took_classes, Took_insts, Took_operands, Took_results
};
ghost { from Rattle.simplify.specs.Moved use Follows };
ghost { from Rattle.simplify.specs.Pooling use Adds };
ghost {
  from Rattle.simplify.specs.Renaming use
    Began, EndCopied, EndRenamed, EndsIn, Labeled, Pushed_operands, Pushed_results, ReadsRenamed,
    TermsRun, name_of, on_dst
};
ghost { from Rattle.walk_theory.specs.Renames use on_addr, on_operand, on_reg, on_test };
ghost { from std.List use map };

use ids::{Label, Run};
use mid::{Addr, Base, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;

/// Empties `out`, then copies the registers, the parameters and the area of `f` to it.
pub fn begin(f: &Func, out: &mut Func)
    requires { Good f.now × Sized out.old }
    ensures { Began f.now out.new }
{
    build::clear(out);
    for r in 0..f.nregs {
        out.classes[r] = f.classes[r];
    }
    out.nregs = f.nregs;
    out.area = f.area;
    out.params = copy_results(f, out, f.params);
}

/// Gives `out` as many blocks as `f` has.
pub fn name_blocks(f: &Func, out: &mut Func)
    requires { (f.now.nblocks ≤ BLOCKS) × Sized out.old }
    ensures {
        Labeled out.old out.new
        × (out.old.nblocks ≤ f.now.nblocks → out.new.nblocks ≡ f.now.nblocks)
        × (EndsIn out.old → EndsIn out.new)
        × (TermsRun out.old → TermsRun out.new)
        × (out.new.full ≡ out.old.full)
        × (AreOpen out.old → AreOpen out.new)
    }
{
    while out.nblocks < f.nblocks {
        build::label(out);
    }
}

/// Makes `out` a copy of `f`, without its `Nop`s.
pub fn copy(f: &Func, out: &mut Func)
    requires { Good f.now × Sized out.old }
    ensures {
        Sized out.new × EndsIn out.new × (out.new.nblocks ≡ f.now.nblocks) × Fitting f.now out.new
    }
{
    begin(f, out);
    name_blocks(f, out);
    for b in 0..f.nblocks {
        let label = Label { id: b as u32 };
        build::start(out, label);
        copy_insts(f, out, f.blocks[b].insts);
        let term = copy_term(f, out, f.blocks[b].term);
        build::end(out, label, term);
    }
}

/// Makes `f` the same function as `spare`, row for row.
pub fn replace_with(f: &mut Func, spare: &Func)
    requires { Sized spare.now × Sized f.old }
    ensures { Copied spare.now f.new }
{
    hooks::mid(spare);
    replace_blocks(spare, f);
    replace_insts(spare, f);
    replace_operands(spare, f);
    replace_results(spare, f);
    replace_cases(spare, f);
    replace_classes(spare, f);
    f.params = spare.params;
    f.area = spare.area;
    f.full = spare.full;
}

fn replace_blocks(f: &Func, out: &mut Func)
    requires {
        (f.now.nblocks ≤ BLOCKS) × (length f.now.blocks ≡ BLOCKS) × (length out.old.blocks ≡ BLOCKS)
    }
    ensures { Took_blocks f.now out.old out.new }
{
    for k in 0..f.nblocks {
        out.blocks[k] = f.blocks[k];
    }
    out.nblocks = f.nblocks;
}

fn replace_insts(f: &Func, out: &mut Func)
    requires {
        (f.now.ninsts ≤ INSTS) × (length f.now.insts ≡ INSTS) × (length out.old.insts ≡ INSTS)
    }
    ensures { Took_insts f.now out.old out.new }
{
    for k in 0..f.ninsts {
        out.insts[k] = f.insts[k];
    }
    out.ninsts = f.ninsts;
}

fn replace_operands(f: &Func, out: &mut Func)
    requires {
        (f.now.noperands ≤ LISTS)
        × (length f.now.operands ≡ LISTS)
        × (length out.old.operands ≡ LISTS)
    }
    ensures { Took_operands f.now out.old out.new }
{
    for k in 0..f.noperands {
        out.operands[k] = f.operands[k];
    }
    out.noperands = f.noperands;
}

fn replace_results(f: &Func, out: &mut Func)
    requires {
        (f.now.nresults ≤ LISTS) × (length f.now.results ≡ LISTS) × (length out.old.results ≡ LISTS)
    }
    ensures { Took_results f.now out.old out.new }
{
    for k in 0..f.nresults {
        out.results[k] = f.results[k];
    }
    out.nresults = f.nresults;
}

fn replace_cases(f: &Func, out: &mut Func)
    requires {
        (f.now.ncases ≤ LISTS) × (length f.now.cases ≡ LISTS) × (length out.old.cases ≡ LISTS)
    }
    ensures { Took_cases f.now out.old out.new }
{
    for k in 0..f.ncases {
        out.cases[k] = f.cases[k];
    }
    out.ncases = f.ncases;
}

fn replace_classes(f: &Func, out: &mut Func)
    requires {
        (f.now.nregs ≤ REGS) × (length f.now.classes ≡ REGS) × (length out.old.classes ≡ REGS)
    }
    ensures { Took_classes f.now out.old out.new }
{
    for k in 0..f.nregs {
        out.classes[k] = f.classes[k];
    }
    out.nregs = f.nregs;
}

/// Pushes a row of `f`, with a call's lists copied.
pub fn copy_row(f: &Func, out: &mut Func, inst: Inst)
    requires { Sized f.now × InstRuns f.now inst × Sized out.old }
    ensures {
        Sized out.new
        × RowsStay out.old out.new
        × (out.new.full ≡ false → Adds out.old out.new (line_of f.now inst ∷ []))
        × (out.old.ninsts ≤ out.new.ninsts)
    }
{
    let mut row = inst;
    if let Inst::Call { args, results, .. } = &mut row {
        *args = copy_operands(f, out, *args);
        *results = copy_results(f, out, *results);
    }
    build::push(out, row);
}

/// Pushes these instructions of `f`, except `Nop`s.
pub fn copy_insts(f: &Func, out: &mut Func, insts: Run)
    requires { Good f.now × Within_ insts f.now.ninsts × Sized out.old }
    ensures {
        Sized out.new
        × RowsStay out.old out.new
        × (Fitting f.now out.old → Fitting f.now out.new)
        × (Fitting f.now out.old → out.new.full ≡ false → Follows f.now out.old out.new insts)
        × (out.old.ninsts ≤ out.new.ninsts)
    }
{
    for k in 0..insts.len {
        let inst = &f.insts[(insts.first + k) as usize];
        match *inst {
            Inst::Nop => {}
            Inst::Call { .. } => copy_row(f, out, *inst),
            _ => build::push(out, *inst),
        }
    }
}

pub fn copy_term(f: &Func, out: &mut Func, term: Term) -> Term
    requires { Sized f.now × TermRuns f.now term × Sized out.old }
    ensures {
        Sized out.new × EndCopied f.now out.old out.new term result × RowsGrew out.old out.new
    }
{
    let mut copied = term;
    match &mut copied {
        Term::Jump { .. } | Term::Branch { .. } | Term::Stuck => {}
        Term::Switch { cases, .. } => *cases = build::copy_cases(f, out, *cases),
        Term::Return { values } => *values = copy_operands(f, out, *values),
    }
    copied
}

pub fn copy_operands(f: &Func, out: &mut Func, run: Run) -> Run
    requires { Sized f.now × Within_ run f.now.noperands × Sized out.old }
    ensures { Pushed_operands out.old out.new result (rows f.now.operands run) }
{
    let first = out.noperands;
    for k in 0..run.len {
        build::push_operand(out, f.operands[(run.first + k) as usize]);
    }
    support::run::from(first, out.noperands)
}

pub fn copy_results(f: &Func, out: &mut Func, run: Run) -> Run
    requires { Sized f.now × Within_ run f.now.nresults × Sized out.old }
    ensures { Pushed_results out.old out.new result (rows f.now.results run) }
{
    let first = out.nresults;
    for k in 0..run.len {
        build::push_result(out, f.results[(run.first + k) as usize]);
    }
    support::run::from(first, out.nresults)
}

#[derive(Drop)]
pub enum Written {
    None,
    One { dst: Reg },
    /// A run of the table of results.
    Many { results: Run },
}

pub fn written_by(inst: &Inst) -> Written
    ensures { ((f : Func) → WrittenIs f inst.now result) × OutIs inst.now result }
{
    match *inst {
        Inst::Nop | Inst::Store { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => Written::None,
        Inst::Move { dst, .. }
        | Inst::Bin { dst, .. }
        | Inst::Div { dst, .. }
        | Inst::Un { dst, .. }
        | Inst::Zext { dst, .. }
        | Inst::Sext { dst, .. }
        | Inst::AssumeFits { dst, .. }
        | Inst::AssumeIs { dst, .. }
        | Inst::Set { dst, .. }
        | Inst::Select { dst, .. }
        | Inst::Lea { dst, .. }
        | Inst::Load { dst, .. }
        | Inst::FloatBin { dst, .. }
        | Inst::Three { dst, .. }
        | Inst::FloatNeg { dst, .. }
        | Inst::IntToFloat { dst, .. }
        | Inst::FloatToInt { dst, .. }
        | Inst::FloatToFloat { dst, .. }
        | Inst::Lanes { dst, .. }
        | Inst::Block { dst, .. }
        | Inst::Address { dst, .. }
        | Inst::Havoc { dst } => Written::One { dst },
        Inst::Call { results, .. } => Written::Many { results },
    }
}

/// Returns the instruction with `new` as its one destination.
pub fn with_dst(inst: Inst, new: Reg) -> Inst
    ensures { result ≡ on_dst new.id inst }
{
    let mut changed = inst;
    match &mut changed {
        Inst::Nop
        | Inst::Store { .. }
        | Inst::Copy { .. }
        | Inst::Bulk { .. }
        | Inst::Call { .. } => {}
        Inst::Move { dst, .. } => *dst = new,
        Inst::Bin { dst, .. } => *dst = new,
        Inst::Div { dst, .. } => *dst = new,
        Inst::Un { dst, .. } => *dst = new,
        Inst::Zext { dst, .. } => *dst = new,
        Inst::Sext { dst, .. } => *dst = new,
        Inst::AssumeFits { dst, .. } => *dst = new,
        Inst::AssumeIs { dst, .. } => *dst = new,
        Inst::Set { dst, .. } => *dst = new,
        Inst::Select { dst, .. } => *dst = new,
        Inst::Lea { dst, .. } => *dst = new,
        Inst::Load { dst, .. } => *dst = new,
        Inst::FloatBin { dst, .. } => *dst = new,
        Inst::Three { dst, .. } => *dst = new,
        Inst::FloatNeg { dst, .. } => *dst = new,
        Inst::IntToFloat { dst, .. } => *dst = new,
        Inst::FloatToInt { dst, .. } => *dst = new,
        Inst::FloatToFloat { dst, .. } => *dst = new,
        Inst::Havoc { dst } => *dst = new,
        Inst::Lanes { dst, .. } => *dst = new,
        Inst::Block { dst, .. } => *dst = new,
        Inst::Address { dst, .. } => *dst = new,
    }
    changed
}

fn rename_reg(names: &[Reg], reg: &mut Reg)
    requires { reg.old.id < length names.now }
    ensures { reg.new ≡ on_reg (name_of names.now) reg.old }
{
    *reg = names[reg.id as usize];
}

fn rename_operand(names: &[Reg], operand: &mut Operand)
    requires { Below_ (length names.now) (operand_regs operand.old) }
    ensures { operand.new ≡ on_operand (name_of names.now) operand.old }
{
    if let Operand::Reg { reg } = operand {
        rename_reg(names, reg);
    }
}

fn rename_both(names: &[Reg], lhs: &mut Operand, rhs: &mut Operand)
    requires {
        Below_ (length names.now) (operand_regs lhs.old)
        × Below_ (length names.now) (operand_regs rhs.old)
    }
    ensures {
        (lhs.new ≡ on_operand (name_of names.now) lhs.old)
        × (rhs.new ≡ on_operand (name_of names.now) rhs.old)
    }
{
    rename_operand(names, lhs);
    rename_operand(names, rhs);
}

fn rename_addr(names: &[Reg], addr: &mut Addr)
    requires { Below_ (length names.now) (addr_regs addr.old) }
    ensures { addr.new ≡ on_addr (name_of names.now) addr.old }
{
    if let Base::Reg { reg } = &mut addr.base {
        rename_reg(names, reg);
    }
    if let Index::Scaled { reg, .. } = &mut addr.index {
        rename_reg(names, reg);
    }
}

fn rename_test(names: &[Reg], test: &mut Test)
    requires { Below_ (length names.now) (test_regs test.old) }
    ensures { test.new ≡ on_test (name_of names.now) test.old }
{
    match test {
        Test::Int { lhs, rhs, .. } => rename_both(names, lhs, rhs),
        Test::Float { lhs, rhs, .. } => {
            rename_reg(names, lhs);
            rename_reg(names, rhs);
        }
    }
}

pub fn renamed_addr(names: &[Reg], addr: Addr) -> Addr
    requires { Below_ (length names.now) (addr_regs addr) }
    ensures { result ≡ on_addr (name_of names.now) addr }
{
    let mut renamed = addr;
    rename_addr(names, &mut renamed);
    renamed
}

pub fn renamed_operand(names: &[Reg], operand: Operand) -> Operand
    requires { Below_ (length names.now) (operand_regs operand) }
    ensures { result ≡ on_operand (name_of names.now) operand }
{
    let mut renamed = operand;
    rename_operand(names, &mut renamed);
    renamed
}

pub fn renamed_test(names: &[Reg], test: Test) -> Test
    requires { Below_ (length names.now) (test_regs test) }
    ensures { result ≡ on_test (name_of names.now) test }
{
    let mut renamed = test;
    rename_test(names, &mut renamed);
    renamed
}

fn renamed_operands(f: &Func, out: &mut Func, names: &[Reg], run: Run) -> Run
    requires {
        Sized f.now
        × Within_ run f.now.noperands
        × Sized out.old
        × Below_ (length names.now) (operands_regs (rows f.now.operands run))
    }
    ensures {
        Pushed_operands out.old out.new result
          (map (on_operand (name_of names.now)) (rows f.now.operands run))
    }
{
    let first = out.noperands;
    for k in 0..run.len {
        let operand = f.operands[(run.first + k) as usize];
        build::push_operand(out, renamed_operand(names, operand));
    }
    support::run::from(first, out.noperands)
}

/// Returns the instruction reading `names[r]` for each r. A call's arguments are copied to `out`,
/// and its results stay a run of `f`.
#[inline(always)]
pub fn with_reads_renamed(f: &Func, out: &mut Func, names: &[Reg], inst: Inst) -> Inst
    requires {
        Sized f.now
        × InstRuns f.now inst
        × Sized out.old
        × Below_ (length names.now) (line_reads (line_of f.now inst))
    }
    ensures {
        Sized out.new
        × ReadsRenamed (name_of names.now) f.now out.old out.new inst result
        × RowsGrew out.old out.new
    }
{
    let mut renamed = inst;
    match &mut renamed {
        Inst::Nop | Inst::Havoc { .. } | Inst::Address { .. } => {}
        Inst::Move { src, .. } => rename_operand(names, src),
        Inst::Bin { lhs, rhs, .. } => rename_both(names, lhs, rhs),
        Inst::Div { lhs, rhs, .. } => rename_both(names, lhs, rhs),
        Inst::Un { src, .. } => rename_reg(names, src),
        Inst::Zext { src, .. } => rename_reg(names, src),
        Inst::Sext { src, .. } => rename_reg(names, src),
        Inst::AssumeFits { src, .. } => rename_reg(names, src),
        Inst::AssumeIs { src, .. } => rename_reg(names, src),
        Inst::Set { test, .. } => rename_test(names, test),
        Inst::Select { test, yes, no, .. } => {
            rename_test(names, test);
            rename_both(names, yes, no);
        }
        Inst::Lea { addr, .. } => rename_addr(names, addr),
        Inst::Load { addr, .. } => rename_addr(names, addr),
        Inst::Store { addr, src, .. } => {
            rename_addr(names, addr);
            rename_operand(names, src);
        }
        Inst::Copy { dst, src, .. } => {
            rename_addr(names, dst);
            rename_addr(names, src);
        }
        Inst::FloatBin { lhs, rhs, .. } => {
            rename_reg(names, lhs);
            rename_reg(names, rhs);
        }
        Inst::Three { a, b, c, .. } => {
            rename_reg(names, a);
            rename_reg(names, b);
            rename_reg(names, c);
        }
        Inst::FloatNeg { src, .. } => rename_reg(names, src),
        Inst::IntToFloat { src, .. } => rename_reg(names, src),
        Inst::FloatToInt { src, .. } => rename_reg(names, src),
        Inst::FloatToFloat { src, .. } => rename_reg(names, src),
        Inst::Lanes { lhs, rhs, .. } => rename_both(names, lhs, rhs),
        Inst::Block { a, b, c, .. } => {
            rename_reg(names, &mut a.low);
            rename_reg(names, &mut a.high);
            rename_reg(names, &mut b.low);
            rename_reg(names, &mut b.high);
            rename_reg(names, &mut c.low);
            rename_reg(names, &mut c.high);
        }
        Inst::Call { args, .. } => *args = renamed_operands(f, out, names, *args),
        Inst::Bulk { dst, src, len, .. } => {
            rename_reg(names, dst);
            rename_reg(names, src);
            rename_reg(names, len);
        }
    }
    renamed
}

/// Returns the terminator reading `names[r]` for each r, with its lists copied to `out`.
pub fn renamed_term(f: &Func, out: &mut Func, names: &[Reg], term: Term) -> Term
    requires {
        Sized f.now
        × TermRuns f.now term
        × Sized out.old
        × Below_ (length names.now) (end_regs (end_of f.now term))
    }
    ensures {
        Sized out.new
        × EndRenamed (name_of names.now) f.now out.old out.new term result
        × RowsGrew out.old out.new
    }
{
    let mut renamed = term;
    match &mut renamed {
        Term::Jump { .. } | Term::Stuck => {}
        Term::Branch { test, .. } => rename_test(names, test),
        Term::Switch { on, cases: run, .. } => {
            rename_reg(names, on);
            *run = build::copy_cases(f, out, *run);
        }
        Term::Return { values } => *values = renamed_operands(f, out, names, *values),
    }
    renamed
}
