// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bits of numbers, and of the constants that are inlined.

use crate::attributes::integer_in;
use crate::{Definitions, nearest_float};
use stack::{Machine, Step};
use std::collections::HashMap;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering::Relaxed;
use syntax::{ArithmeticOp, BinaryOp, Expr, ExprKind, Literal, UnaryOp};
use types::{FloatTy, Head, IntTy, Scalar};

/// The numbers in headers that have to be computed.
#[derive(Drop)]
pub(crate) struct Computed {
    /// While headers resolve, the value that an earlier round found for each `Head::Uncomputed`.
    pub(crate) values: Option<HashMap<Head, u64>>,
    /// It is set once the value of a stand-in could decide more than its own entry.
    matters: AtomicBool,
}

impl Computed {
    pub(crate) fn new() -> Self {
        Computed {
            values: None,
            matters: AtomicBool::new(false),
        }
    }

    #[cold]
    pub(crate) fn note_that_one_matters(&self) {
        self.matters.store(true, Relaxed);
    }
}

impl Definitions {
    /// Whether resolving again with the numbers would only put each in its stand-in's place.
    pub fn has_only_inert_stand_ins(&self) -> bool {
        !self.computed.matters.load(Relaxed) && !self.is_library()
    }
}

/// The bits of a literal, or of integer arithmetic on literals in which every step fits. It doesn't
/// check types, since the constant's body is checked as a function's is.
pub(crate) fn constant_bits(ty: Scalar, value: Expr<'_>) -> Option<u128> {
    match (ty, value.kind()) {
        (Scalar::Int(int), ExprKind::Literal(_)) => integer_bits(int, false, magnitude_in(value)?),
        (Scalar::Int(int), _) => exact_bits(int, evaluate_for_any_target(int, value)?),
        (
            Scalar::Float(format),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            },
        ) => float_bits(format, true, operand),
        (Scalar::Float(format), _) => float_bits(format, false, value),
        _ => match (ty, literal_in(value)?) {
            (Scalar::Bool, Literal::Bool(truth)) => Some(truth as u128),
            _ => None,
        },
    }
}

/// Two's complement at the type's width, if the number fits.
pub fn integer_bits(ty: IntTy, is_negative: bool, magnitude: u128) -> Option<u128> {
    let mask = ty.mask();
    match (ty.is_signed(), is_negative) {
        (true, true) if magnitude <= mask / 2 + 1 => Some(magnitude.wrapping_neg() & mask),
        (true, false) if magnitude <= mask / 2 => Some(magnitude),
        (false, false) if magnitude <= mask => Some(magnitude),
        _ => None,
    }
}

fn exact_bits(ty: IntTy, value: i128) -> Option<u128> {
    integer_bits(ty, value < 0, value.unsigned_abs())
}

/// A word that fits in 32 bits may be used on a 32-bit target, so each of its steps has to fit too.
fn evaluate_for_any_target(ty: IntTy, expr: Expr<'_>) -> Option<i128> {
    let value = evaluate(ty, expr)?;
    let narrow = match ty {
        IntTy::Usize => IntTy::U32,
        IntTy::Isize => IntTy::I32,
        _ => return Some(value),
    };

    match exact_bits(narrow, value) {
        Some(_) => evaluate(narrow, expr),
        None => Some(value),
    }
}

fn evaluate(ty: IntTy, expr: Expr<'_>) -> Option<i128> {
    stack::run(&mut Evaluation { ty }, expr)
}

/// Every step has to fit this type.
#[derive(Drop)]
struct Evaluation {
    ty: IntTy,
}

/// An operator that waits for this operand.
#[derive(Clone, Copy)]
enum Frame<'s> {
    Negated,
    Inverted,
    /// With the left operand.
    Right(ArithmeticOp, Expr<'s>),
    /// With the value of the right operand.
    Left(ArithmeticOp, i128),
}

type Next<'s> = Step<Expr<'s>, Frame<'s>, Option<i128>>;

impl<'s> Machine<Expr<'s>> for Evaluation {
    type Frame = Frame<'s>;

    type Value = Option<i128>;

    fn start(&mut self, expr: Expr<'s>) -> Next<'s> {
        Step::or_none(begin(self.ty, expr))
    }

    fn resume(&mut self, frame: Frame<'s>, operand: Option<i128>) -> Next<'s> {
        Step::or_none(apply(self.ty, frame, operand))
    }
}

fn begin<'s>(ty: IntTy, expr: Expr<'s>) -> Option<Next<'s>> {
    match expr.kind() {
        // `-128i8` fits, though `128i8` doesn't.
        ExprKind::Unary {
            op: UnaryOp::Neg,
            operand,
        } => match magnitude_in(operand) {
            Some(magnitude) => fitting(ty, 0i128.checked_sub_unsigned(magnitude)?),
            None => Some(Step::Call(operand, Frame::Negated)),
        },
        ExprKind::Unary {
            op: UnaryOp::Not,
            operand,
        } => Some(Step::Call(operand, Frame::Inverted)),
        ExprKind::Binary {
            op: BinaryOp::Arithmetic(op),
            left,
            right,
        } => Some(match op {
            ArithmeticOp::Shl | ArithmeticOp::Shr => {
                Step::Call(left, Frame::Left(op, power_of_two(ty, integer_in(right)?)?))
            }
            _ => Step::Call(right, Frame::Right(op, left)),
        }),
        _ => fitting(ty, i128::try_from(magnitude_in(expr)?).ok()?),
    }
}

fn apply<'s>(ty: IntTy, frame: Frame<'s>, operand: Option<i128>) -> Option<Next<'s>> {
    let value = operand?;
    match frame {
        Frame::Negated => fitting(ty, value.checked_neg()?),
        Frame::Inverted => fitting(ty, all_ones(ty)?.checked_sub(value)?),
        Frame::Right(op, left) => Some(Step::Call(left, Frame::Left(op, value))),
        Frame::Left(op, right) => fitting(ty, combine(ty, op, value, right)?),
    }
}

fn fitting<'s>(ty: IntTy, value: i128) -> Option<Next<'s>> {
    exact_bits(ty, value)?;
    Some(Step::Done(Some(value)))
}

/// A shift's `right` is two to the power of its amount.
fn combine(ty: IntTy, op: ArithmeticOp, left: i128, right: i128) -> Option<i128> {
    match op {
        ArithmeticOp::Add => left.checked_add(right),
        ArithmeticOp::Sub => left.checked_sub(right),
        ArithmeticOp::Mul | ArithmeticOp::Shl => left.checked_mul(right),
        ArithmeticOp::Div => left.checked_div(right),
        ArithmeticOp::Shr => left.checked_div_euclid(right),
        ArithmeticOp::Rem => {
            // It overflows whenever the division does.
            exact_bits(ty, left.checked_div(right)?)?;
            left.checked_rem(right)
        }
        ArithmeticOp::BitAnd => Some(left & right),
        ArithmeticOp::BitOr => Some(left | right),
        ArithmeticOp::BitXor => Some(left ^ right),
    }
}

/// A `usize`'s depends on the target.
fn all_ones(ty: IntTy) -> Option<i128> {
    match ty {
        IntTy::Usize => None,
        _ if ty.is_signed() => Some(-1),
        _ => i128::try_from(ty.mask()).ok(),
    }
}

/// If the amount is less than the type's width.
fn power_of_two(ty: IntTy, amount: u64) -> Option<i128> {
    let power = 1u128.checked_shl(u32::try_from(amount).ok()?)?;
    if power <= ty.mask() {
        i128::try_from(power).ok()
    } else {
        None
    }
}

fn float_bits(format: FloatTy, is_negative: bool, value: Expr<'_>) -> Option<u128> {
    let bits = match literal_in(value)? {
        Literal::Float { digits, .. } => nearest_float(format, is_negative, digits.as_bytes()),
        Literal::Integer { value, .. } => nearest_float(
            format,
            is_negative,
            value.to_string().as_bytes(),
        ),
        _ => None,
    };
    Some(bits? as u128)
}

fn magnitude_in(value: Expr<'_>) -> Option<u128> {
    match literal_in(value)? {
        Literal::Integer { value, .. } => Some(value),
        _ => None,
    }
}

fn literal_in<'s>(value: Expr<'s>) -> Option<Literal<'s>> {
    match value.kind() {
        ExprKind::Literal(token) => token.value().ok(),
        _ => None,
    }
}
