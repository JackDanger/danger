// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a trial run of a loop knows of a value.

ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Has };
ghost { from Rattle.mir_optimizer.specs.Propagating.Knowledge use IsSized, room };

use super::lending::Storages;
use super::rvalues::Knowledge;
use mir::{BinaryOp, IntTy, Local, Mode, Operand, Ty};

/// No sum or product of two numbers below this overflows a word of 64 bits.
const SMALL: u64 = 1 << 24;

#[derive(Clone, Copy)]
pub enum Value {
    Unknown,
    Number(u64),
    Variant(u32),
    Storage,
    IntoStorage,
    /// The start of a static, and what a known index finds there.
    Static,
    Entry,
    /// An address inside storage that this turn has computed.
    Moved(u64),
}

pub fn constant(ty: Ty, bits: u64) -> Value {
    let is_wide = matches!(
        ty,
        Ty::Usize | Ty::Isize | Ty::Int(IntTy::U32 | IntTy::I32 | IntTy::U64 | IntTy::I64)
    );
    let is_narrow = matches!(
        ty,
        Ty::Bool | Ty::Int(IntTy::U8 | IntTy::I8 | IntTy::U16 | IntTy::I16)
    );
    if (is_wide && bits < SMALL) || (is_narrow && bits < 64) {
        Value::Number(bits)
    } else {
        Value::Unknown
    }
}

/// Only what propagation folds too, or it would miss the end of a loop that it writes out.
fn compute(op: BinaryOp, ty: Ty, a: u64, b: u64) -> Option<u64> {
    let is_signed = matches!(
        ty,
        Ty::Isize | Ty::Int(IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128)
    );
    match op {
        BinaryOp::Add(Mode::Strict | Mode::Wrapping) => a.checked_add(b),
        BinaryOp::Sub(Mode::Strict | Mode::Wrapping) => a.checked_sub(b),
        BinaryOp::Mul(Mode::Strict | Mode::Wrapping) => a.checked_mul(b),
        BinaryOp::Div(Mode::Strict) if !is_signed => a.checked_div(b),
        BinaryOp::Rem(Mode::Strict) if !is_signed => a.checked_rem(b),
        BinaryOp::BitAnd => Some(a & b),
        BinaryOp::BitOr => Some(a | b),
        BinaryOp::BitXor => Some(a ^ b),
        _ => None,
    }
}

fn holds(op: BinaryOp, a: u64, b: u64) -> Option<bool> {
    match op {
        BinaryOp::Eq => Some(a == b),
        BinaryOp::Ne => Some(a != b),
        BinaryOp::Lt => Some(a < b),
        BinaryOp::Le => Some(a <= b),
        BinaryOp::Gt => Some(a > b),
        BinaryOp::Ge => Some(a >= b),
        _ => None,
    }
}

pub fn binary(op: BinaryOp, ty: Ty, a: Value, b: Value) -> Value {
    let (Value::Number(a), Value::Number(b)) = (a, b) else {
        return Value::Unknown;
    };
    if let Some(answer) = holds(op, a, b) {
        return Value::Number(answer as u64);
    }
    match compute(op, ty, a, b) {
        Some(bits) => constant(ty, bits),
        None => Value::Unknown,
    }
}

fn is_storage(knowledge: &Knowledge, lent: &Storages, pointer: Operand) -> bool
    requires sized { IsSized knowledge.now }
    requires names { Has (room knowledge.now) pointer }
{
    match pointer {
        Operand::Copy(local) => {
            knowledge.facts.storage(pointer).is_some() && !lent.is_lent(local)
        }
        _ => false,
    }
}

pub fn is_counter(knowledge: &Knowledge, local: Local) -> bool
    requires sized { IsSized knowledge.now }
    requires names { local < room knowledge.now }
{
    matches!(
        knowledge.facts.equal(Operand::Copy(local)),
        Some(Operand::Constant(Ty::Usize, _))
    )
}

/// What the local holds at the top of the loop.
pub fn at_top(knowledge: &Knowledge, lent: &Storages, local: Local) -> Value
    requires sized { IsSized knowledge.now }
    requires names { local < room knowledge.now }
{
    let value = knowledge.value(Operand::Copy(local));
    if let Operand::Constant(ty, bits) = value {
        return constant(ty, bits);
    }
    if let Some(variant) = knowledge.facts.variant(value) {
        return Value::Variant(variant);
    }
    match knowledge.facts.pointee(value) {
        Some(base) if is_storage(knowledge, lent, base.pointer) => Value::IntoStorage,
        None if is_storage(knowledge, lent, value) => Value::Storage,
        _ => Value::Unknown,
    }
}
