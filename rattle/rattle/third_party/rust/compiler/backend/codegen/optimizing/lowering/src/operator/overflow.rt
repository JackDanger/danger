// Modified by Anthropic, 2026-12-14

//! Arithmetic that may overflow.

ghost { from Rattle.machine.types use Size };
ghost { use Rattle.mid.specs.Meaning as Mid };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use Grows, Has, HasTest, IsAfter, Makes, MakesTest
};
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Computes, Gives, GivesIf };
ghost { use Rattle.to_mid.specs.Internal.Words };

use crate::builder::{Builder, Word, number, test};
use crate::operator::integer;
use crate::operator::integer::is_less;
use crate::scalar::{I64, Int, bytes_in};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Test, UnOp};
use mir::Mode;

pub(crate) fn wrapping(out: &mut Builder, op: BinOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.wrapping int op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let result = out.binary(op, int.size(), left, right);
    integer::narrow(out, int, result)
}

pub(crate) fn arithmetic(
    out: &mut Builder,
    op: BinOp,
    mode: Mode,
    int: Int,
    left: Word,
    right: Word,
) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Words.can_compute int op mode (operand regs left) (operand regs right))
          λ regs. Words.arithmetic int op mode (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    match mode {
        Mode::Saturating => saturating(out, op, int, left, right),
        Mode::Strict if !int.signed => exact(out, op, int, left, right),
        _ => wrapping(out, op, int, left, right),
    }
}

pub(crate) fn absolute(out: &mut Builder, mode: Mode, int: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Words.absolute int mode (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let negated = negate(out, mode, int, value);
    out.select(Class::Int, is_less(int, value, number(0)), negated, value)
}

pub(crate) fn negate(out: &mut Builder, mode: Mode, int: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Words.negate int mode (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    match mode {
        Mode::Saturating => saturating(out, BinOp::Sub, int, number(0), value),
        _ => wrapping(out, BinOp::Sub, int, number(0), value),
    }
}

/// Unsigned arithmetic that tells the optimizer that it doesn't overflow.
fn exact(out: &mut Builder, op: BinOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Words.is_exact int op (operand regs left) (operand regs right))
          λ regs. Words.binary op Size.S64 (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let result = out.whole(op, left, right);
    assume_no_less(out, op, int.width, result, left);
    out.assume_fits(int.width, result)
}

fn assume_no_less(out: &mut Builder, op: BinOp, width: Width, sum: Word, left: Word)
    requires { Has out.old sum × Has out.old left }
    ensures value {
        Computes out.old out.new
          (λ regs. Words.is_no_less op width (operand regs sum) (operand regs left))
          λ _. Unit
    }
    ensures exists { Grows out.old out.new }
{
    let (BinOp::Add, Width::W64, mid::Operand::Reg { .. }) = (op, width, left) else {
        return;
    };
    out.assume(test(Cond::Uge, Width::W64, sum, left));
}

/// The wrapped result of a sum, difference or product, and a test for its overflow.
pub(crate) fn overflowing(
    out: &mut Builder,
    op: BinOp,
    int: Int,
    left: Word,
    right: Word,
) -> (Word, Test)
    requires { Has out.old left × Has out.old right }
    ensures value {
        Computes out.old out.new
          (λ _. true)
          λ regs.
            (operand regs result.0
              ≡ Words.truncate int.width
                  (Words.in_a_word int op (operand regs left) (operand regs right)))
            × (Mid.test regs result.1
                ≡ Words.overflows int op (operand regs left) (operand regs right))
    }
    ensures is_new { IsAfter out.old result.0 }
    ensures exists { Grows out.old out.new × Has out.new result.0 × HasTest out.new result.1 }
{
    let whole = in_a_word(out, op, int, left, right);
    let wrapped = out.truncate(int.width, whole);
    if bytes_in(int.width) >= 8 {
        return (
            wrapped,
            word_overflows(out, op, int.signed, left, right, whole),
        );
    }

    let kept = integer::extend(out, int, Size::S64, wrapped);
    (wrapped, test(Cond::Ne, Width::W64, kept, whole))
}

fn in_a_word(out: &mut Builder, op: BinOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.in_a_word int op (operand regs left) (operand regs right)
    }
    ensures is_new { IsAfter out.old result }
    ensures exists { Makes out.old out.new result }
{
    let wide_left = integer::extend(out, int, Size::S64, left);
    let wide_right = integer::extend(out, int, Size::S64, right);
    out.whole(op, wide_left, wide_right)
}

/// For a product, a sum, or else a difference.
fn word_overflows(
    out: &mut Builder,
    op: BinOp,
    signed: bool,
    left: Word,
    right: Word,
    wrapped: Word,
) -> Test
    requires { Has out.old left × Has out.old right × Has out.old wrapped }
    ensures value {
        Computes out.old out.new
          (λ _. true)
          λ regs.
            Mid.test regs result
            ≡ Words.word_overflows op signed
                (operand regs left)
                (operand regs right)
                (operand regs wrapped)
    }
    ensures exists { MakesTest out.old out.new result }
{
    match op {
        BinOp::Mul => {
            let high = high_product(out, signed, left, right);
            let expected = high_word(out, signed, wrapped);
            test(Cond::Ne, Width::W64, high, expected)
        }
        BinOp::Add if signed => is_against_sign(out, wrapped, left, right),
        BinOp::Add => test(Cond::Ult, Width::W64, wrapped, left),
        _ if signed => is_against_sign(out, left, wrapped, right),
        _ => test(Cond::Ult, Width::W64, left, right),
    }
}

/// A sum that fits is below one term just where the other is negative. A difference that fits is
/// above its first term just where the second is negative.
fn is_against_sign(out: &mut Builder, low: Word, high: Word, term: Word) -> Test
    requires { Has out.old low × Has out.old high × Has out.old term }
    ensures value {
        Computes out.old out.new
          (λ _. true)
          λ regs.
            Mid.test regs result
            ≡ Words.is_against_sign (operand regs low) (operand regs high) (operand regs term)
    }
    ensures exists { MakesTest out.old out.new result }
{
    let is_below = out.flag(is_less(I64, low, high));
    let is_negative = out.flag(is_less(I64, term, number(0)));
    test(Cond::Ne, Width::W8, is_below, is_negative)
}

pub(crate) fn high_product(out: &mut Builder, signed: bool, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.high_product signed (operand regs left) (operand regs right)
    }
    ensures is_new { IsAfter out.old result }
    ensures exists { Makes out.old out.new result }
{
    out.whole(
        if signed {
            BinOp::MulHighSigned
        } else {
            BinOp::MulHigh
        },
        left,
        right,
    )
}

/// The word that extends another to 128 bits.
pub(crate) fn high_word(out: &mut Builder, signed: bool, low: Word) -> Word
    requires { Has out.old low }
    ensures value { Gives out.old out.new result λ regs. Words.high_word signed (operand regs low) }
    ensures exists { Makes out.old out.new result }
{
    if signed {
        out.whole(BinOp::Sar, low, number(63))
    } else {
        number(0)
    }
}

fn saturating(out: &mut Builder, op: BinOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.saturating int op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    if is_ordered(op, int) {
        by_order(out, op, int, left, right)
    } else {
        by_range(out, op, int, left, right)
    }
}

/// Whether the order of the wrapped result tells an overflow, as lanes of the width want it.
fn is_ordered(op: BinOp, int: Int) -> bool
    ensures { result ≡ Words.is_ordered op int.width int.signed }
{
    match (op, int.width, int.signed) {
        (BinOp::Add | BinOp::Sub, Width::W8 | Width::W16 | Width::W32, true) => true,
        _ => false,
    }
}

/// A sum that fits is below its first term just where the second is negative, and a difference
/// above it.
fn by_order(out: &mut Builder, op: BinOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.by_order int op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let wrapped = wrapping(out, op, int, left, right);
    let (least, most) = (number(int.smallest()), number(int.largest()));
    let (below, above, if_negative, otherwise) = match op {
        BinOp::Add => (wrapped, left, least, most),
        _ => (left, wrapped, most, least),
    };
    let order = out.flag(is_less(int, below, above));
    let is_negative = is_less(int, right, number(0));
    let sign = out.flag(is_negative);
    let limit = out.select(Class::Int, is_negative, if_negative, otherwise);
    let fits = test(Cond::Eq, Width::W64, order, sign);
    out.select(Class::Int, fits, wrapped, limit)
}

fn by_range(out: &mut Builder, op: BinOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.by_range int op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let (wrapped, overflowed) = overflowing(out, op, int, left, right);
    let passes = passes_range(out, op, int, left, right, wrapped, overflowed);
    let bound = bound(out, op, int, left, right);
    out.select(Class::Int, passes, bound, wrapped)
}

/// The same test as `overflowed`, in the form that is cheaper in lanes.
fn passes_range(
    out: &mut Builder,
    op: BinOp,
    int: Int,
    left: Word,
    right: Word,
    wrapped: Word,
    overflowed: Test,
) -> Test
    requires {
        Has out.old left × Has out.old right × Has out.old wrapped × HasTest out.old overflowed
    }
    ensures value {
        Computes out.old out.new
          (λ _. true)
          λ regs.
            Mid.test regs result
            ≡ Words.passes_range int op
                (operand regs left)
                (operand regs right)
                (operand regs wrapped)
                (Mid.test regs overflowed)
    }
    ensures exists { MakesTest out.old out.new result }
{
    match (op, int.width, int.signed) {
        (BinOp::Add, Width::W64, true) => differs_from_both(out, wrapped, left, right),
        (BinOp::Sub, Width::W64, true) => differs_from_both(out, left, right, wrapped),
        (BinOp::Add, Width::W8 | Width::W16 | Width::W32, false) => {
            let room = out.unary(UnOp::Not, Size::S32, right);
            test(Cond::Ugt, int.width, left, room)
        }
        (BinOp::Sub, Width::W8 | Width::W16 | Width::W32, false) => {
            test(Cond::Ult, int.width, left, right)
        }
        _ => overflowed,
    }
}

/// Whether the first word's sign is unlike the other two's.
pub(crate) fn differs_from_both(out: &mut Builder, first: Word, second: Word, third: Word) -> Test
    requires { Has out.old first × Has out.old second × Has out.old third }
    ensures value {
        Computes out.old out.new
          (λ _. true)
          λ regs.
            Mid.test regs result
            ≡ Words.differs_from_both
                (operand regs first)
                (operand regs second)
                (operand regs third)
    }
    ensures exists { MakesTest out.old out.new result }
{
    let from_second = out.whole(BinOp::Xor, first, second);
    let from_third = out.whole(BinOp::Xor, first, third);
    let both = out.whole(BinOp::And, from_second, from_third);
    is_less(I64, both, number(0))
}

/// The end of the range that the result passes if it overflows.
fn bound(out: &mut Builder, op: BinOp, int: Int, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        Gives out.old out.new result
          λ regs. Words.bound int op (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    match op {
        BinOp::Mul if int.signed => {
            let signs = out.whole(BinOp::Xor, left, right);
            bound_by_sign(out, int, signs)
        }
        _ if int.signed => bound_by_sign(out, int, left),
        BinOp::Sub => number(int.smallest()),
        _ => number(int.largest()),
    }
}

fn bound_by_sign(out: &mut Builder, int: Int, value: Word) -> Word
    requires { Has out.old value }
    ensures value {
        Gives out.old out.new result λ regs. Words.bound_by_sign int (operand regs value)
    }
    ensures exists { Makes out.old out.new result }
{
    let is_negative = is_less(int, value, number(0));
    out.select(
        Class::Int,
        is_negative,
        number(int.smallest()),
        number(int.largest()),
    )
}
