// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Building and comparing operands, tests and addresses.

ghost { from Rattle.mid.types use Operand, Reg-Type as Reg };
ghost { from RattleLemmas.Tests use Passes as T };

use mid::{Addr, Base, Index, Operand, Reg, Test};

pub fn reg(reg: Reg) -> Operand
    ensures { result ≡ Operand.Reg reg }
{
    Operand::Reg { reg }
}

pub fn imm(bits: u64) -> Operand
    ensures { result ≡ Operand.Imm bits }
{
    Operand::Imm { bits }
}

pub fn is_imm(a: Operand) -> bool
    ensures {
        (result ≡ true → (n : ℕ) × (a ≡ Operand.Imm n))
        × (result ≡ false → (d : Reg) × (a ≡ Operand.Reg d))
    }
{
    match a {
        Operand::Reg { .. } => false,
        Operand::Imm { .. } => true,
    }
}

pub fn same(a: Operand, b: Operand) -> bool
    ensures { (T result → a ≡ b) × (a ≡ b → T result) }
{
    match a {
        Operand::Reg { reg: x } => match b {
            Operand::Reg { reg: y } => x.id == y.id,
            Operand::Imm { .. } => false,
        },
        Operand::Imm { bits: x } => match b {
            Operand::Imm { bits: y } => x == y,
            Operand::Reg { .. } => false,
        },
    }
}

/// Whether `a` and `b` are `x` and `y`, in either order.
pub fn same_pair(a: Operand, b: Operand, x: Operand, y: Operand) -> bool
    ensures { T result → ((a ≡ x) × (b ≡ y)) ⊎ ((a ≡ y) × (b ≡ x)) }
{
    (same(a, x) && same(b, y)) || (same(a, y) && same(b, x))
}

pub fn same_test(a: Test, b: Test) -> bool
    ensures { T result → a ≡ b }
{
    match a {
        Test::Int { cond, w, lhs, rhs } => match b {
            Test::Int {
                cond: c,
                w: v,
                lhs: l,
                rhs: r,
            } => cond == c && w == v && same(lhs, l) && same(rhs, r),
            Test::Float { .. } => false,
        },
        Test::Float { cond, f, lhs, rhs } => match b {
            Test::Float {
                cond: c,
                f: g,
                lhs: l,
                rhs: r,
            } => cond == c && f == g && lhs.id == l.id && rhs.id == r.id,
            Test::Int { .. } => false,
        },
    }
}

pub fn same_base(a: Base, b: Base) -> bool
    ensures { T result → a ≡ b }
{
    match a {
        Base::Reg { reg: x } => match b {
            Base::Reg { reg: y } => x.id == y.id,
            Base::Area => false,
        },
        Base::Area => match b {
            Base::Area => true,
            Base::Reg { .. } => false,
        },
    }
}

fn same_index(a: Index, b: Index) -> bool
    ensures { T result → a ≡ b }
{
    match a {
        Index::Scaled { reg: x, scale } => match b {
            Index::Scaled {
                reg: y,
                scale: other,
            } => x.id == y.id && scale == other,
            Index::None => false,
        },
        Index::None => match b {
            Index::None => true,
            Index::Scaled { .. } => false,
        },
    }
}

/// Whether the addresses differ at most in their displacements.
pub fn same_start(a: Addr, b: Addr) -> bool
    ensures { T result → (a.base ≡ b.base) × (a.index ≡ b.index) }
{
    same_base(a.base, b.base) && same_index(a.index, b.index)
}

pub fn same_addr(a: Addr, b: Addr) -> bool
    ensures { T result → a ≡ b }
{
    same_start(a, b) && a.disp == b.disp
}
