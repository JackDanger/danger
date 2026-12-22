// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares two instructions of Mid: what stays of each when its registers are taken away, and what
//! each reads and writes.

ghost {
  from Rattle.mid_pairs.specs.Views use
    Extended, Fresh, InputsOf, Paired, Room, addr_alike, as_operand, base_alike, index_alike,
    output_is, same_shape, test_alike
};
ghost { from Rattle.simplify_theory.specs.Uses use inputs, of_addr, of_test, output };

use crate::pairs::Pairs;
use machine::Width;
use mid::{Addr, Base, Index, Inst, LaneOp, Operand, Reg, Test, ThreeOp};
use mid_func::lanes;

/// The most operands that an instruction reads.
const INPUTS: usize = 6;

/// What an instruction reads, in order. A part of an address counts, whether it is there or not.
#[derive(Drop)]
struct Inputs {
    operands: [Operand; INPUTS],
    len: usize,
}

const ZERO: Operand = Operand::Imm { bits: 0 };

impl Inputs {
    fn put(&mut self, operand: Operand)
        requires { Room self.old 1 }
        ensures { Extended self.old self.new (operand ∷ []) }
    {
        self.operands[self.len] = operand;
        self.len += 1;
    }

    fn put_reg(&mut self, reg: Reg)
        requires { Room self.old 1 }
        ensures { Extended self.old self.new (as_operand reg ∷ []) }
    {
        self.put(Operand::Reg { reg });
    }

    fn put_addr(&mut self, addr: Addr)
        requires { Room self.old 2 }
        ensures { Extended self.old self.new (of_addr addr []) }
    {
        match addr.base {
            Base::Reg { reg } => self.put_reg(reg),
            Base::Area => self.put(ZERO),
        }
        match addr.index {
            Index::Scaled { reg, .. } => self.put_reg(reg),
            Index::None => self.put(ZERO),
        }
    }

    fn put_test(&mut self, test: Test)
        requires { Room self.old 2 }
        ensures { Extended self.old self.new (of_test test []) }
    {
        match test {
            Test::Int { lhs, rhs, .. } => {
                self.put(lhs);
                self.put(rhs);
            }
            Test::Float { lhs, rhs, .. } => {
                self.put_reg(lhs);
                self.put_reg(rhs);
            }
        }
    }

    fn put_two(&mut self, first: Operand, second: Operand)
        requires { Room self.old 2 }
        ensures { Extended self.old self.new (first ∷ second ∷ []) }
    {
        self.put(first);
        self.put(second);
    }

    /// Appends the operands of the instruction.
    fn fill_inputs(&mut self, inst: &Inst)
        requires { Room self.old 6 }
        ensures { Extended self.old self.new (inputs inst.now) }
    {
        match *inst {
            Inst::Nop | Inst::Call { .. } | Inst::Havoc { .. } | Inst::Address { .. } => {}
            Inst::Move { src, .. } => self.put(src),
            Inst::Bin { lhs, rhs, .. }
            | Inst::Div { lhs, rhs, .. }
            | Inst::Lanes { lhs, rhs, .. } => self.put_two(lhs, rhs),
            Inst::Un { src, .. }
            | Inst::Zext { src, .. }
            | Inst::Sext { src, .. }
            | Inst::AssumeFits { src, .. }
            | Inst::AssumeIs { src, .. } => self.put_reg(src),
            Inst::Set { test, .. } => self.put_test(test),
            Inst::Select { test, yes, no, .. } => {
                self.put_test(test);
                self.put_two(yes, no);
            }
            Inst::Lea { addr, .. } | Inst::Load { addr, .. } => self.put_addr(addr),
            Inst::Store { addr, src, .. } => {
                self.put_addr(addr);
                self.put(src);
            }
            Inst::Copy { dst, src, .. } => {
                self.put_addr(dst);
                self.put_addr(src);
            }
            Inst::FloatBin { lhs, rhs, .. } => {
                self.put_reg(lhs);
                self.put_reg(rhs);
            }
            Inst::FloatNeg { src, .. }
            | Inst::IntToFloat { src, .. }
            | Inst::FloatToInt { src, .. }
            | Inst::FloatToFloat { src, .. } => self.put_reg(src),
            Inst::Bulk { dst, src, len, .. } => {
                self.put_reg(dst);
                self.put_reg(src);
                self.put_reg(len);
            }
            Inst::Three { a, b, c, .. } => {
                self.put_reg(a);
                self.put_reg(b);
                self.put_reg(c);
            }
            Inst::Block { a, b, c, .. } => {
                self.put_reg(a.low);
                self.put_reg(a.high);
                self.put_reg(b.low);
                self.put_reg(b.high);
                self.put_reg(c.low);
                self.put_reg(c.high);
            }
        }
    }
}

fn inputs_of(inst: &Inst) -> Inputs
    ensures { InputsOf result inst.now }
{
    let mut out = Inputs {
        operands: [ZERO; INPUTS],
        len: 0,
    };
    out.fill_inputs(inst);
    out
}

#[derive(Drop)]
pub enum Output {
    Nothing,
    Written { reg: Reg },
}

pub fn output_of(inst: &Inst) -> Output
    ensures { output_is result ≡ output inst.now }
{
    match *inst {
        Inst::Nop
        | Inst::Call { .. }
        | Inst::Store { .. }
        | Inst::Copy { .. }
        | Inst::Bulk { .. } => Output::Nothing,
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
        | Inst::Havoc { dst } => Output::Written { reg: dst },
    }
}

fn same_base_shape(a: Base, b: Base) -> bool
    ensures { base_alike result a b }
{
    match a {
        Base::Reg { .. } => match b {
            Base::Reg { .. } => true,
            Base::Area => false,
        },
        Base::Area => match b {
            Base::Area => true,
            Base::Reg { .. } => false,
        },
    }
}

fn same_index_shape(a: Index, b: Index) -> bool
    ensures { index_alike result a b }
{
    match a {
        Index::Scaled { scale, .. } => match b {
            Index::Scaled { scale: scale2, .. } => scale == scale2,
            Index::None => false,
        },
        Index::None => match b {
            Index::None => true,
            Index::Scaled { .. } => false,
        },
    }
}

pub fn same_lanes(a: LaneOp, b: LaneOp, w: Width, v: Width) -> bool
    ensures { result ≡ true → (a ≡ b) × (w ≡ v) }
{
    lanes::same(a, b) && w == v
}

pub fn same_addr_shape(a: Addr, b: Addr) -> bool
    ensures { addr_alike result a b }
{
    a.disp == b.disp && same_base_shape(a.base, b.base) && same_index_shape(a.index, b.index)
}

pub fn same_test_shape(a: Test, b: Test) -> bool
    ensures { test_alike result a b }
{
    match a {
        Test::Int { cond, w, .. } => match b {
            Test::Int {
                cond: cond2,
                w: w2,
                ..
            } => cond == cond2 && w == w2,
            Test::Float { .. } => false,
        },
        Test::Float { cond, f, .. } => match b {
            Test::Float {
                cond: cond2,
                f: f2,
                ..
            } => cond == cond2 && f == f2,
            Test::Int { .. } => false,
        },
    }
}

fn same_integer_shape(source: &Inst, target: &Inst) -> bool
    ensures { same_shape result source.now target.now }
{
    match *source {
        Inst::Bin { op, s, .. } => match *target {
            Inst::Bin { op: op2, s: s2, .. } => op == op2 && s == s2,
            _ => false,
        },
        Inst::Div { op, s, .. } => match *target {
            Inst::Div { op: op2, s: s2, .. } => op == op2 && s == s2,
            _ => false,
        },
        Inst::Un { op, s, .. } => match *target {
            Inst::Un { op: op2, s: s2, .. } => op == op2 && s == s2,
            _ => false,
        },
        Inst::Zext { from, .. } => match *target {
            Inst::Zext { from: from2, .. } => from == from2,
            _ => false,
        },
        Inst::Sext { from, to, .. } => match *target {
            Inst::Sext {
                from: from2,
                to: to2,
                ..
            } => from == from2 && to == to2,
            _ => false,
        },
        Inst::AssumeFits { w, .. } => match *target {
            Inst::AssumeFits { w: w2, .. } => w == w2,
            _ => false,
        },
        Inst::Set { test, .. } => match *target {
            Inst::Set { test: test2, .. } => same_test_shape(test, test2),
            _ => false,
        },
        Inst::Select { test, .. } => match *target {
            Inst::Select { test: test2, .. } => same_test_shape(test, test2),
            _ => false,
        },
        Inst::Havoc { .. } => match *target {
            Inst::Havoc { .. } => true,
            _ => false,
        },
        Inst::AssumeIs { bits, .. } => match *target {
            Inst::AssumeIs { bits: bits2, .. } => bits == bits2,
            _ => false,
        },
        _ => false,
    }
}

fn same_memory_shape(source: &Inst, target: &Inst) -> bool
    ensures { same_shape result source.now target.now }
{
    match *source {
        Inst::Lea { addr, .. } => match *target {
            Inst::Lea { addr: addr2, .. } => same_addr_shape(addr, addr2),
            _ => false,
        },
        Inst::Address { at, .. } => match *target {
            Inst::Address { at: at2, .. } => at == at2,
            _ => false,
        },
        Inst::Load { w, addr, .. } => match *target {
            Inst::Load {
                w: w2,
                addr: addr2,
                ..
            } => w == w2 && same_addr_shape(addr, addr2),
            _ => false,
        },
        Inst::Store { w, addr, .. } => match *target {
            Inst::Store {
                w: w2,
                addr: addr2,
                ..
            } => w == w2 && same_addr_shape(addr, addr2),
            _ => false,
        },
        Inst::Copy {
            dst,
            src,
            len,
            apart,
        } => match *target {
            Inst::Copy {
                dst: dst2,
                src: src2,
                len: len2,
                apart: apart2,
            } => {
                len == len2
                    && apart == apart2
                    && same_addr_shape(dst, dst2)
                    && same_addr_shape(src, src2)
            }
            _ => false,
        },
        Inst::Bulk { within, .. } => match *target {
            Inst::Bulk { within: other, .. } => {
                within.work == other.work
                    && within.least == other.least
                    && within.most == other.most
            }
            _ => false,
        },
        _ => false,
    }
}

fn same_float_shape(source: &Inst, target: &Inst) -> bool
    ensures { same_shape result source.now target.now }
{
    match *source {
        Inst::FloatBin { op, f, .. } => match *target {
            Inst::FloatBin { op: op2, f: f2, .. } => lanes::same_float(op, op2) && f == f2,
            _ => false,
        },
        Inst::Three {
            op: ThreeOp::Fma { f },
            ..
        } => match *target {
            Inst::Three {
                op: ThreeOp::Fma { f: f2 },
                ..
            } => f == f2,
            _ => false,
        },
        Inst::Three {
            op: ThreeOp::Sum { less },
            ..
        } => match *target {
            Inst::Three {
                op: ThreeOp::Sum { less: other },
                ..
            } => less == other,
            _ => false,
        },
        Inst::Three {
            op: ThreeOp::Carry { less },
            ..
        } => match *target {
            Inst::Three {
                op: ThreeOp::Carry { less: other },
                ..
            } => less == other,
            _ => false,
        },
        Inst::Three {
            op: ThreeOp::Divide { rest },
            ..
        } => match *target {
            Inst::Three {
                op: ThreeOp::Divide { rest: other },
                ..
            } => rest == other,
            _ => false,
        },
        Inst::FloatNeg { f, .. } => match *target {
            Inst::FloatNeg { f: f2, .. } => f == f2,
            _ => false,
        },
        Inst::IntToFloat { f, s, .. } => match *target {
            Inst::IntToFloat { f: f2, s: s2, .. } => f == f2 && s == s2,
            _ => false,
        },
        Inst::FloatToInt { f, s, .. } => match *target {
            Inst::FloatToInt { f: f2, s: s2, .. } => f == f2 && s == s2,
            _ => false,
        },
        Inst::FloatToFloat { to, .. } => match *target {
            Inst::FloatToFloat { to: to2, .. } => to == to2,
            _ => false,
        },
        Inst::Lanes { op, w, .. } => match *target {
            Inst::Lanes { op: op2, w: w2, .. } => lanes::same(op, op2) && w == w2,
            _ => false,
        },
        Inst::Block { op, high, .. } => match *target {
            Inst::Block {
                op: op2,
                high: high2,
                ..
            } => op == op2 && high == high2,
            _ => false,
        },
        _ => false,
    }
}

/// Whether the two differ only in their registers and operands. False for a `Nop`, a move and a
/// call, which the checks take apart themselves.
fn same_shape(source: &Inst, target: &Inst) -> bool
    ensures { same_shape result source.now target.now }
{
    same_integer_shape(source, target)
        || same_memory_shape(source, target)
        || same_float_shape(source, target)
}

/// Fills `p`, which is new. `alike` stays false where the two do not have the same shape.
pub fn pair(p: &mut Pairs, source: &Inst, target: &Inst)
    requires { Fresh p.old }
    ensures { Paired p.new source.now target.now }
{
    p.alike = same_shape(source, target);
    if !p.alike {
        return;
    }
    let a = inputs_of(source);
    let b = inputs_of(target);
    for k in 0..a.len {
        p.read(a.operands[k], b.operands[k]);
    }
    if let Output::Written { reg } = output_of(source) {
        if let Output::Written { reg: reg2 } = output_of(target) {
            p.write(reg, reg2);
        }
    }
}
