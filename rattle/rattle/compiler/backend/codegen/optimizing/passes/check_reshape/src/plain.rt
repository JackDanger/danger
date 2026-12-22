// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a line is a given common line, read straight from its fields.

ghost { from Rattle.mid.types use Inst };

use machine::{Size, Width};
use mid::{Addr, BinOp, DivOp, Inst, LaneOp, Operand, Reg, Test, UnOp};
use mid_func::{lanes, operand};

pub fn bin(op: BinOp, s: Size, dst: Reg, lhs: Operand, rhs: Operand, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Bin op s dst lhs rhs }
{
    let Inst::Bin {
        op: o,
        s: t,
        dst: d,
        lhs: l,
        rhs: r,
    } = b
    else {
        return false;
    };
    op == o && s == t && dst.id == d.id && operand::same(lhs, l) && operand::same(rhs, r)
}

pub fn lanes(op: LaneOp, w: Width, dst: Reg, lhs: Operand, rhs: Operand, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Lanes op w dst lhs rhs }
{
    let Inst::Lanes {
        op: o,
        w: x,
        dst: d,
        lhs: l,
        rhs: r,
    } = b
    else {
        return false;
    };
    lanes::same(op, o) && w == x && dst.id == d.id && operand::same(lhs, l) && operand::same(rhs, r)
}

pub fn load(w: Width, dst: Reg, addr: Addr, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Load w dst addr }
{
    let Inst::Load {
        w: x,
        dst: d,
        addr: at,
    } = b
    else {
        return false;
    };
    w == x && dst.id == d.id && operand::same_addr(addr, at)
}

pub fn store(w: Width, addr: Addr, src: Operand, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Store w addr src }
{
    let Inst::Store {
        w: x,
        addr: at,
        src: from,
    } = b
    else {
        return false;
    };
    w == x && operand::same(src, from) && operand::same_addr(addr, at)
}

pub fn zext(from: Width, dst: Reg, src: Reg, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Zext from dst src }
{
    let Inst::Zext {
        from: x,
        dst: d,
        src: s,
    } = b
    else {
        return false;
    };
    from == x && dst.id == d.id && src.id == s.id
}

pub fn fits(w: Width, dst: Reg, src: Reg, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.AssumeFits w dst src }
{
    let Inst::AssumeFits {
        w: x,
        dst: d,
        src: s,
    } = b
    else {
        return false;
    };
    w == x && dst.id == d.id && src.id == s.id
}

pub fn set(test: Test, dst: Reg, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Set test dst }
{
    let Inst::Set { test: t, dst: d } = b else {
        return false;
    };
    dst.id == d.id && operand::same_test(test, t)
}

pub fn select(test: Test, dst: Reg, yes: Operand, no: Operand, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Select test dst yes no }
{
    let Inst::Select {
        test: t,
        dst: d,
        yes: y,
        no: n,
    } = b
    else {
        return false;
    };
    dst.id == d.id && operand::same_test(test, t) && operand::same(yes, y) && operand::same(no, n)
}

pub fn lea(dst: Reg, addr: Addr, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Lea dst addr }
{
    let Inst::Lea { dst: d, addr: at } = b else {
        return false;
    };
    dst.id == d.id && operand::same_addr(addr, at)
}

pub fn div(op: DivOp, s: Size, dst: Reg, lhs: Operand, rhs: Operand, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Div op s dst lhs rhs }
{
    let Inst::Div {
        op: o,
        s: t,
        dst: d,
        lhs: l,
        rhs: r,
    } = b
    else {
        return false;
    };
    op == o && s == t && dst.id == d.id && operand::same(lhs, l) && operand::same(rhs, r)
}

pub fn un(op: UnOp, s: Size, dst: Reg, src: Reg, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Un op s dst src }
{
    let Inst::Un {
        op: o,
        s: t,
        dst: d,
        src: a,
    } = b
    else {
        return false;
    };
    op == o && s == t && dst.id == d.id && src.id == a.id
}

pub fn sext(from: Width, to: Size, dst: Reg, src: Reg, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Sext from to dst src }
{
    let Inst::Sext {
        from: x,
        to: t,
        dst: d,
        src: s,
    } = b
    else {
        return false;
    };
    from == x && to == t && dst.id == d.id && src.id == s.id
}

pub fn assume_is(dst: Reg, src: Reg, bits: u64, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.AssumeIs dst src bits }
{
    let Inst::AssumeIs {
        dst: d,
        src: s,
        bits: n,
    } = b
    else {
        return false;
    };
    dst.id == d.id && src.id == s.id && bits == n
}

pub fn copy(dst: Addr, src: Addr, len: u32, apart: bool, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Copy dst src len apart }
{
    let Inst::Copy {
        dst: to,
        src: from,
        len: n,
        apart: a,
    } = b
    else {
        return false;
    };
    len == n && apart == a && operand::same_addr(dst, to) && operand::same_addr(src, from)
}

pub fn address(dst: Reg, at: u32, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Address dst at }
{
    let Inst::Address { dst: d, at: n } = b else {
        return false;
    };
    dst.id == d.id && at == n
}

pub fn havoc(dst: Reg, b: Inst) -> bool
    ensures { result ≡ true → b ≡ Inst.Havoc dst }
{
    let Inst::Havoc { dst: d } = b else {
        return false;
    };
    dst.id == d.id
}
