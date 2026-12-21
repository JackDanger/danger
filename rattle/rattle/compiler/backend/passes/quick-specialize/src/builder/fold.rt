// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Computes operators on constant integers and Booleans of up to 64 bits.
//!
//! An operation that would fault may give any value, or none.

ghost { from Rattle.mir.specs.Meaning use binary_op_of };
ghost {
  from Rattle.specializer.specs.Internal.Folding use
    IsBinary, IsCast, IsConstant, IsInteger, IsUnary, scalar_in, wrapped
};
ghost { from Rattle.specializer_rules.specs.Folding use binary_bits };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from std.Option use some };

use mir::{BinaryOp, Mode, Operand, Ty, UnaryOp};

/// A type's bits.
#[derive(Clone, Copy)]
pub struct Integer {
    ty: Ty,
    width: u32,
    is_signed: bool,
}

impl Integer {
    #[never_panics]
    pub fn of(ty: Ty) -> Option<Integer>
        ensures { IfSome result λ it. IsInteger it × (it.ty ≡ ty) }
    {
        let (width, is_signed) = match ty {
            Ty::Bool => (1, false),
            Ty::Usize => (64, false),
            Ty::Isize => (64, true),
            Ty::Int(int) => (int.width(), int.is_signed()),
            _ => return None,
        };
        if width <= 64 {
            Some(Integer {
                ty,
                width,
                is_signed,
            })
        } else {
            None
        }
    }

    #[never_panics]
    fn mask(self) -> u64
        ensures { IsInteger self → result ≡ 2 ^ self.width - 1 }
    {
        u64::MAX.wrapping_shr(64u32.wrapping_sub(self.width))
    }

    /// It is 0 for an unsigned type.
    #[never_panics]
    fn sign_bit(self) -> u64
        ensures { IsInteger self → result ≡ (scalar_in self).sign }
    {
        if self.is_signed {
            self.mask() ^ (self.mask() >> 1)
        } else {
            0
        }
    }

    #[never_panics]
    fn wrap(self, bits: u64) -> Operand
        ensures { IsInteger self → result ≡ wrapped self bits }
    {
        Operand::Constant(self.ty, bits & self.mask())
    }

    #[never_panics]
    pub fn unary(self, op: UnaryOp, operand: Operand) -> Option<Operand>
        ensures { IsInteger self → IfSome result (IsUnary self op operand) }
    {
        let bits = bits_of(operand)?;
        match op {
            UnaryOp::Neg => Some(self.wrap(0u64.wrapping_sub(bits))),
            UnaryOp::Not => Some(self.wrap(!bits)),
            _ => None,
        }
    }

    /// For a cast that keeps the number, or truncates it.
    #[never_panics]
    pub fn cast(self, to: Integer, operand: Operand) -> Option<Operand>
        ensures { IsInteger self → IsInteger to → IfSome result (IsCast self to operand) }
    {
        let extended = (bits_of(operand)? ^ self.sign_bit()).wrapping_sub(self.sign_bit());
        Some(to.wrap(extended))
    }

    #[never_panics]
    pub fn binary(self, op: BinaryOp, left: Operand, right: Operand) -> Option<Operand>
        ensures { IsInteger self → IfSome result (IsBinary self op left right) }
    {
        let b = bits_of(right)?;
        let Some(a) = bits_of(left) else {
            return match (op, b) {
                (BinaryOp::Add(_) | BinaryOp::Sub(_), 0)
                | (BinaryOp::Mul(_) | BinaryOp::Div(_), 1) => Some(left),
                _ => None,
            };
        };

        // Flipping the sign bit puts signed numbers in the order of their bits.
        let (ordered_a, ordered_b) = (a ^ self.sign_bit(), b ^ self.sign_bit());
        let holds = match op {
            BinaryOp::Eq => a == b,
            BinaryOp::Ne => a != b,
            BinaryOp::Lt => ordered_a < ordered_b,
            BinaryOp::Le => ordered_a <= ordered_b,
            BinaryOp::Gt => ordered_a > ordered_b,
            BinaryOp::Ge => ordered_a >= ordered_b,
            _ => return Some(self.wrap(self.arithmetic(op, a, b)?)),
        };
        Some(Operand::Constant(Ty::Bool, holds as u64))
    }

    #[never_panics]
    fn arithmetic(self, op: BinaryOp, a: u64, b: u64) -> Option<u64>
        ensures {
            IsInteger self
            → IfSome result λ bits. binary_bits (scalar_in self) (binary_op_of op) a b ≡ some bits
        }
    {
        match op {
            BinaryOp::Add(Mode::Strict | Mode::Wrapping) => Some(a.wrapping_add(b)),
            BinaryOp::Sub(Mode::Strict | Mode::Wrapping) => Some(a.wrapping_sub(b)),
            BinaryOp::Mul(Mode::Strict | Mode::Wrapping) => Some(a.wrapping_mul(b)),
            BinaryOp::Div(_) if !self.is_signed => a.checked_div(b),
            BinaryOp::Rem(_) if !self.is_signed => a.checked_rem(b),
            BinaryOp::BitAnd => Some(a & b),
            BinaryOp::BitOr => Some(a | b),
            BinaryOp::BitXor => Some(a ^ b),
            BinaryOp::Shl(Mode::Strict | Mode::Wrapping) => Some(a.wrapping_shl(self.amount(b)?)),
            BinaryOp::Shr(_) if !self.is_signed => Some(a.wrapping_shr(self.amount(b)?)),
            _ => None,
        }
    }

    #[never_panics]
    fn amount(self, bits: u64) -> Option<u32>
        ensures { IfSome result λ it. (it ≡ bits) × (bits < self.width) }
    {
        if bits < self.width as u64 {
            u32::try_from(bits).ok()
        } else {
            None
        }
    }
}

#[never_panics]
fn bits_of(operand: Operand) -> Option<u64>
    ensures {
        MatchOption result
          (¬ (IsConstant operand λ _. Unit))
          λ bits. IsConstant operand λ own. own ≡ bits
    }
{
    match operand {
        Operand::Constant(_, bits) => Some(bits),
        _ => None,
    }
}
