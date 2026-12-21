// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Division and remainder.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Cond, Operand as Word, Test-Type as Test };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, Makes };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives, GivesIf };
ghost { use Rattle.to_mid.specs.Internal.Words };
ghost { from RattleLanguage.Options use is_some };

use crate::builder::{Builder, Word, number, test, word};
use crate::operator::integer::is_strict;
use crate::operator::{integer, overflow};
use crate::scalar::Int;
use ids::Class;
use mid::{Cond, DivOp, Inst, Test};
use mir::Mode;

fn divide(out: &mut Builder, op: DivOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. is_some (Words.divided int op (operand regs left) (operand regs right)))
          λ regs. Words.divide int op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let s = int.size();
    let lhs = integer::extend(out, int, s, left);
    let rhs = integer::extend(out, int, s, right);
    let dst = out.next_register();
    let divided = out.define(
        Class::Int,
        Inst::Div {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
    integer::narrow(out, int, word(divided))
}

/// Dividing by -1 can trap, so unless that is undefined anyway, this gives 1 in its place.
fn safe_divisor(out: &mut Builder, mode: Mode, int: Int, divisor: Word) -> Word
    requires { Has out.old divisor }
    ensures value {
        Gives out.old out.new result λ regs. Words.safe_divisor int mode (operand regs divisor)
    }
    ensures exists { Makes out.old out.new result }
{
    if !avoids_trap(mode, int) {
        return divisor;
    }
    out.select(Class::Int, is_minus_one(int, divisor), number(1), divisor)
}

pub(crate) fn quotient(out: &mut Builder, mode: Mode, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs.
            Words.can_divide int
              (Words.quotient_operator int)
              mode
              (operand regs left)
              (operand regs right))
          λ regs. Words.quotient int mode (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let divisor = safe_divisor(out, mode, int, right);
    let quotient = divide(out, quotient_operator(int), int, left, divisor);
    negated_if_minus_one(out, mode, int, left, right, quotient)
}

fn negated_if_minus_one(
    out: &mut Builder,
    mode: Mode,
    int: Int,
    left: Word,
    right: Word,
    quotient: Word,
) -> Word
    requires { Has out.old left × Has out.old right × Has out.old quotient }
    ensures value {
        Gives out.old out.new result λ regs.
          Words.negated_if_minus_one int mode
            (operand regs left)
            (operand regs right)
            (operand regs quotient)
    }
    ensures exists { Makes out.old out.new result }
{
    if !avoids_trap(mode, int) {
        return quotient;
    }

    let negated = overflow::negate(out, mode, int, left);
    out.select(Class::Int, is_minus_one(int, right), negated, quotient)
}

pub(crate) fn remainder(out: &mut Builder, mode: Mode, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs.
            Words.can_divide int
              (Words.remainder_operator int)
              mode
              (operand regs left)
              (operand regs right))
          λ regs. Words.remainder int mode (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let op = if int.signed {
        DivOp::SignedRem
    } else {
        DivOp::Rem
    };
    let divisor = safe_divisor(out, mode, int, right);
    divide(out, op, int, left, divisor)
}

fn avoids_trap(mode: Mode, int: Int) -> bool
    ensures { result ≡ Words.avoids_trap int mode }
{
    int.signed && !is_strict(mode)
}

fn quotient_operator(int: Int) -> DivOp
    ensures { result ≡ Words.quotient_operator int }
{
    if int.signed {
        DivOp::SignedDiv
    } else {
        DivOp::Div
    }
}

fn is_minus_one(int: Int, value: Word) -> Test
    ensures { result ≡ Test.Int Cond.Eq int.width value (Word.Imm (Words.all_ones int.width)) }
{
    test(Cond::Eq, int.width, value, number(int.all_ones()))
}
