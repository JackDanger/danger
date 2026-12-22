// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The registers that an instruction reads and writes, and a terminator's successors.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.mid.specs.Edges use EdgeIn, EdgesFit, edge_at, edge_count };
ghost { from Rattle.mid.specs.Graph use end_of, line_of };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost {
  from Rattle.mid.specs.Shape use
    InstRuns, Listed, TermRuns, addr_regs, end_regs, line_reads, line_writes, operand_regs,
    operands_regs, test_regs
};
ghost { from Rattle.mid_func.specs.Filled use Added, Fills, Room };
ghost { from Rattle.mid_func.specs.Memory use writes_memory };

use ids::{Label, MAX_WORDS, Run};
use mid::{Addr, Base, Func, Index, Inst, Operand, Otherwise, Reg, Term, Test};

/// Whether the instruction may change memory.
pub fn writes_memory(inst: &Inst) -> bool
    ensures { result ≡ writes_memory inst.now }
{
    match *inst {
        Inst::Store { .. } | Inst::Copy { .. } | Inst::Bulk { .. } | Inst::Call { .. } => true,
        Inst::Nop
        | Inst::Move { .. }
        | Inst::Havoc { .. }
        | Inst::Lea { .. }
        | Inst::Load { .. }
        | Inst::Bin { .. }
        | Inst::Div { .. }
        | Inst::Un { .. }
        | Inst::Set { .. }
        | Inst::Select { .. }
        | Inst::Zext { .. }
        | Inst::Sext { .. }
        | Inst::AssumeFits { .. }
        | Inst::AssumeIs { .. }
        | Inst::FloatBin { .. }
        | Inst::Three { .. }
        | Inst::FloatNeg { .. }
        | Inst::FloatToFloat { .. }
        | Inst::IntToFloat { .. }
        | Inst::FloatToInt { .. }
        | Inst::Lanes { .. }
        | Inst::Block { .. }
        | Inst::Address { .. } => false,
    }
}

/// A list that the caller lends and each query overwrites.
#[derive(Drop)]
pub struct Regs {
    pub regs: [Reg; MAX_WORDS],
    pub len: usize,
}

impl Regs {
    pub fn new() -> Regs
        ensures { Room result }
    {
        Regs {
            regs: [Reg { id: 0 }; MAX_WORDS],
            len: 0,
        }
    }

    fn put(&mut self, reg: Reg)
        requires { Room self.old × (self.old.len < 256) }
        ensures { Added self.old self.new (reg.id ∷ []) }
    {
        self.regs[self.len] = reg;
        self.len += 1;
    }

    fn put_operand(&mut self, operand: Operand)
        requires { Room self.old × (self.old.len + length (operand_regs operand) ≤ 256) }
        ensures { Added self.old self.new (operand_regs operand) }
    {
        if let Operand::Reg { reg } = operand {
            self.put(reg);
        }
    }

    fn put_addr(&mut self, addr: Addr)
        requires { Room self.old × (self.old.len + length (addr_regs addr) ≤ 256) }
        ensures { Added self.old self.new (addr_regs addr) }
    {
        if let Base::Reg { reg } = addr.base {
            self.put(reg);
        }
        if let Index::Scaled { reg, .. } = addr.index {
            self.put(reg);
        }
    }

    fn put_test(&mut self, test: Test)
        requires { Room self.old × (self.old.len + length (test_regs test) ≤ 256) }
        ensures { Added self.old self.new (test_regs test) }
    {
        match test {
            Test::Int { lhs, rhs, .. } => {
                self.put_operand(lhs);
                self.put_operand(rhs);
            }
            Test::Float { lhs, rhs, .. } => {
                self.put(lhs);
                self.put(rhs);
            }
        }
    }

    fn put_operands(&mut self, f: &Func, run: Run)
        requires {
            Room self.old
            × Sized f.now
            × Listed run f.now.noperands
            × (self.old.len + length (operands_regs (rows f.now.operands run)) ≤ 256)
        }
        ensures { Added self.old self.new (operands_regs (rows f.now.operands run)) }
    {
        for k in 0..run.len {
            self.put_operand(f.operands[(run.first + k) as usize]);
        }
    }
}

pub fn reads(f: &Func, inst: &Inst, out: &mut Regs)
    requires {
        Room out.old
        × Sized f.now
        × InstRuns f.now inst.now
        × (length (line_reads (line_of f.now inst.now)) ≤ 256)
    }
    ensures { Fills out.new (line_reads (line_of f.now inst.now)) }
{
    out.len = 0;
    match *inst {
        Inst::Nop | Inst::Havoc { .. } | Inst::Address { .. } => {}
        Inst::Move { src, .. } => out.put_operand(src),
        Inst::Bin { lhs, rhs, .. } | Inst::Div { lhs, rhs, .. } | Inst::Lanes { lhs, rhs, .. } => {
            out.put_operand(lhs);
            out.put_operand(rhs);
        }
        Inst::Un { src, .. }
        | Inst::Zext { src, .. }
        | Inst::Sext { src, .. }
        | Inst::AssumeFits { src, .. }
        | Inst::AssumeIs { src, .. } => out.put(src),
        Inst::Set { test, .. } => out.put_test(test),
        Inst::Select { test, yes, no, .. } => {
            out.put_test(test);
            out.put_operand(yes);
            out.put_operand(no);
        }
        Inst::Lea { addr, .. } | Inst::Load { addr, .. } => out.put_addr(addr),
        Inst::Store { addr, src, .. } => {
            out.put_addr(addr);
            out.put_operand(src);
        }
        Inst::Copy { dst, src, .. } => {
            out.put_addr(dst);
            out.put_addr(src);
        }
        Inst::FloatBin { lhs, rhs, .. } => {
            out.put(lhs);
            out.put(rhs);
        }
        Inst::FloatNeg { src, .. }
        | Inst::IntToFloat { src, .. }
        | Inst::FloatToInt { src, .. }
        | Inst::FloatToFloat { src, .. } => out.put(src),
        Inst::Three { a, b, c, .. } => {
            out.put(a);
            out.put(b);
            out.put(c);
        }
        Inst::Block { a, b, c, .. } => {
            out.put(a.low);
            out.put(a.high);
            out.put(b.low);
            out.put(b.high);
            out.put(c.low);
            out.put(c.high);
        }
        Inst::Call { args, .. } => out.put_operands(f, args),
        Inst::Bulk { dst, src, len, .. } => {
            out.put(dst);
            out.put(src);
            out.put(len);
        }
    }
}

pub fn writes(f: &Func, inst: &Inst, out: &mut Regs)
    requires {
        Room out.old
        × Sized f.now
        × InstRuns f.now inst.now
        × (length (line_writes (line_of f.now inst.now)) ≤ 256)
    }
    ensures { Fills out.new (line_writes (line_of f.now inst.now)) }
{
    out.len = 0;
    match *inst {
        Inst::Nop | Inst::Store { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => {}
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
        | Inst::Havoc { dst } => out.put(dst),
        Inst::Call { results, .. } => {
            for k in 0..results.len {
                out.put(f.results[(results.first + k) as usize]);
            }
        }
    }
}

pub fn term_reads(f: &Func, term: &Term, out: &mut Regs)
    requires {
        Room out.old
        × Sized f.now
        × TermRuns f.now term.now
        × (length (end_regs (end_of f.now term.now)) ≤ 256)
    }
    ensures { Fills out.new (end_regs (end_of f.now term.now)) }
{
    out.len = 0;
    match *term {
        Term::Jump { .. } | Term::Stuck => {}
        Term::Branch { test, .. } => out.put_test(test),
        Term::Switch { on, .. } => out.put(on),
        Term::Return { values } => out.put_operands(f, values),
    }
}

/// The number of successors.
pub fn edges(term: &Term) -> u32
    requires { EdgesFit term.now }
    ensures { result ≡ edge_count term.now }
{
    match *term {
        Term::Return { .. } | Term::Stuck => 0,
        Term::Jump { .. } => 1,
        Term::Branch { .. } => 2,
        Term::Switch {
            cases,
            otherwise: Otherwise::Stuck,
            ..
        } => cases.len,
        Term::Switch {
            cases,
            otherwise: Otherwise::Goto { .. },
            ..
        } => cases.len + 1,
    }
}

/// The nth successor, for n below `edges`.
pub fn edge(f: &Func, term: &Term, nth: u32) -> Label
    requires { EdgeIn term.now nth }
    ensures { result.id ≡ edge_at f.now term.now nth }
{
    match *term {
        Term::Return { .. } | Term::Stuck => unreachable!(),
        Term::Jump { to } => to,
        Term::Branch { yes, no, .. } => { if nth == 0 { yes } else { no } }
        Term::Switch {
            cases,
            otherwise: Otherwise::Stuck,
            ..
        } => f.cases[(cases.first + nth) as usize].to,
        Term::Switch {
            cases,
            otherwise: Otherwise::Goto { to },
            ..
        } => {
            if nth < cases.len {
                f.cases[(cases.first + nth) as usize].to
            } else {
                to
            }
        }
    }
}
