// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computes operators on constant integers and Booleans of up to 64 bits.
//!
//! An operation that would fault may give any value, or none.

ghost { from Rattle.mir.specs.Meaning use binary_op_of, mode_of, operand_of, ty_of, unary_op_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Propagating use ValueIn };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Has };
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Folding use
    Folds, IsInteger, IsNarrow, scalar_in, word_width
};
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow };
ghost { from RattleDenotation.Context use Context };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { use RattleMirOptimizer.Folding };
ghost { from std.Option use some };

use mir::{BinaryOp, Mode, Operand, Ty, UnaryOp};

#[derive(Clone, Copy)]
pub struct Integer {
    ty: Ty,
    width: u32,
    /// How many values it has.
    count: u128,
    /// The sign bit's weight, or 0.
    sign: u128,
}

impl Integer {
    pub fn of(ty: Ty) -> Option<Integer>
        ensures narrow { IfSome result IsNarrow }
        ensures own {
            IfSome result λ it.
              (it.ty ≡ ty) × ((context : Context) → word_width context ≡ 64 → IsInteger context it)
        }
    {
        match ty {
            Ty::Bool => Integer::new(ty, 1, false),
            Ty::Usize => Integer::new(ty, 64, false),
            Ty::Isize => Integer::new(ty, 64, true),
            Ty::Int(int) => Integer::new(ty, int.width(), int.is_signed()),
            _ => None,
        }
    }

    fn new(ty: Ty, width: u32, is_signed: bool) -> Option<Integer>
        ensures narrow { IfSome result IsNarrow }
        ensures own {
            IfSome result λ it.
              (width ≤ 64)
              × (it ≡ record {
                ty = ty;
                width = width;
                count = 2 ^ width;
                sign = cond is_signed (2 ^ width / 2) 0;
              })
        }
    {
        if width > 64 {
            return None;
        }
        let count = power_of_two(width);
        Some(Integer {
            ty,
            width,
            count,
            sign: if is_signed { count / 2 } else { 0 },
        })
    }

    pub fn unary(self, op: UnaryOp, operand: Operand) -> Option<Operand>
        requires { IsNarrow self }
        ensures learns {
            (context : Context)
            → IsInteger context self
            → Folds context
                (Syntax.unary (unary_op_of op) (ty_of self.ty) (operand_of operand))
                result
        }
        ensures names { (count : ℕ) → IfSome result (Has count) }
        ensures typed { (count : ℕ) → IsTypeBelow count self.ty → IfSome result (ValueIn count) }
    {
        let bits = bits_of(operand)?;
        match op {
            UnaryOp::Neg => Some(Operand::constant(
                self.ty,
                self.wrap(self.count.saturating_sub(bits)),
            )),
            UnaryOp::Not => Some(Operand::constant(self.ty, (self.count - 1).saturating_sub(bits))),
            _ => None,
        }
    }

    /// For a cast that keeps the number, or truncates it.
    pub fn cast(self, to: Integer, operand: Operand) -> Option<Operand>
        requires { IsNarrow self × IsNarrow to }
        ensures learns {
            (context : Context)
            → IsInteger context self
            → IsInteger context to
            → Folds context (Syntax.cast (ty_of self.ty) (ty_of to.ty) (operand_of operand)) result
              × Folds context
                  (Syntax.truncating_cast (ty_of self.ty) (ty_of to.ty) (operand_of operand))
                  result
        }
        ensures names { (count : ℕ) → IfSome result (Has count) }
        ensures typed { (count : ℕ) → IsTypeBelow count to.ty → IfSome result (ValueIn count) }
    {
        let bits = bits_of(operand)?;
        let extended = self.rank(bits) + (0x1_0000_0000_0000_0000 - self.sign);
        Some(Operand::constant(to.ty, to.wrap(extended)))
    }

    pub fn binary(self, op: BinaryOp, left: Operand, right: Operand) -> Option<Operand>
        requires { IsNarrow self }
        ensures learns {
            (context : Context)
            → IsInteger context self
            → Folds context
                (Syntax.binary
                  (binary_op_of op)
                  (ty_of self.ty)
                  (operand_of left)
                  (operand_of right))
                result
        }
        ensures names { (count : ℕ) → Has count left → IfSome result (Has count) }
        ensures typed {
            (count : ℕ)
            → IsTypeBelow count self.ty
            → ValueIn count left
            → IfSome result (ValueIn count)
        }
    {
        let b = bits_of(right)?;
        if is_identity(op, b) {
            return Some(left);
        }

        let a = bits_of(left)?;
        if let Some(holds) = compare(op, self.rank(a), self.rank(b)) {
            return Some(Operand::Constant(Ty::Bool, holds as u64));
        }
        let bits = self.compute(op, a, b)?;
        if bits < self.count {
            Some(Operand::constant(self.ty, bits))
        } else {
            None
        }
    }

    fn compute(self, op: BinaryOp, a: u128, b: u128) -> Option<u128>
        requires { IsNarrow self × (a < 2 ^ 64) × (b < 2 ^ 64) }
        ensures { IfSome result (Folding.Computes (scalar_in self) a b (binary_op_of op)) }
    {
        match op {
            BinaryOp::Add(mode) => only_if(may_wrap(mode), self.wrap(a + b)),
            BinaryOp::Sub(mode) => only_if(
                may_wrap(mode),
                self.wrap(a + self.count.saturating_sub(b)),
            ),
            BinaryOp::Mul(mode) => only_if(may_wrap(mode), self.wrap(product(a, b))),
            BinaryOp::Shl(_) => Some(self.wrap(product(a, self.weight(b)?))),
            BinaryOp::Shr(_) => only_if(self.sign == 0, a.checked_div(self.weight(b)?)?),
            BinaryOp::Div(Mode::Strict) => only_if(self.sign == 0, a.checked_div(b)?),
            BinaryOp::Rem(Mode::Strict) => only_if(self.sign == 0, a.checked_rem(b)?),
            BinaryOp::BitAnd => Some(a & b),
            BinaryOp::BitOr => Some(a | b),
            BinaryOp::BitXor => Some(a ^ b),
            _ => None,
        }
    }

    fn wrap(self, number: u128) -> u128
        requires { IsNarrow self }
        ensures value { result ≡ number % self.count }
        ensures small { result < 2 ^ 64 }
    {
        if number < self.count {
            number
        } else {
            number % self.count
        }
    }

    /// This puts signed numbers in order.
    fn rank(self, bits: u128) -> u128
        requires { IsNarrow self × (bits < 2 ^ 64) }
        ensures value { result ≡ Folding.rank (scalar_in self) bits }
        ensures small { result < 2 ^ 64 }
    {
        self.wrap(bits + self.sign)
    }

    /// The weight of the bit at this position, if the type has one.
    fn weight(self, position: u128) -> Option<u128>
        requires { IsNarrow self }
        ensures {
            IfSome result λ it. (position < self.width) × (it ≡ 2 ^ position) × (it < 2 ^ 64)
        }
    {
        if position < self.width as u128 {
            Some(power_of_two(position as u32))
        } else {
            None
        }
    }
}

fn bits_of(operand: Operand) -> Option<u128>
    ensures small { IfSome result λ bits. bits < 2 ^ 64 }
    ensures own {
        IfSome result λ bits. (ty : Syntax.Ty) × (operand_of operand ≡ Syntax.constant ty bits)
    }
{
    match operand {
        Operand::Constant(_, bits) => Some(bits as u128),
        _ => None,
    }
}

fn compare(op: BinaryOp, a: u128, b: u128) -> Option<bool>
    ensures { IfSome result λ holds. Folding.compared (binary_op_of op) a b ≡ some holds }
{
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

/// Whether the operator gives its left operand.
fn is_identity(op: BinaryOp, right: u128) -> bool
    ensures { result ≡ Folding.is_identity (binary_op_of op) right }
{
    match op {
        BinaryOp::Add(mode) | BinaryOp::Sub(mode) => may_wrap(mode) && right == 0,
        BinaryOp::Mul(mode) => may_wrap(mode) && right == 1,
        _ => false,
    }
}

fn may_wrap(mode: Mode) -> bool
    ensures { result ≡ Folding.may_wrap (mode_of mode) }
{
    matches!(mode, Mode::Strict | Mode::Wrapping)
}

fn only_if(condition: bool, bits: u128) -> Option<u128>
    ensures { IfSome result λ it. (condition ≡ true) × (it ≡ bits) }
{
    if condition { Some(bits) } else { None }
}

fn product(a: u128, b: u128) -> u128
    requires { (a < 2 ^ 64) × (b < 2 ^ 64) }
    ensures { result ≡ a * b }
{
    a * b
}

fn power_of_two(exponent: u32) -> u128
    requires { exponent ≤ 64 }
    ensures { result ≡ 2 ^ exponent }
{
    1 << exponent
}
