// These functions are released into the public domain, where applicable, or the CC0 license.
//
// libdivide.h - Optimized integer division
// https://libdivide.com
//
// Copyright (C) 2010 - 2019 ridiculous_fish, <libdivide@ridiculousfish.com>
// Copyright (C) 2016 - 2019 Kim Walisch, <kim.walisch@gmail.com>
//
// libdivide is dual-licensed under the Boost or zlib licenses.
// You may use libdivide under the terms of either of these.
// See LICENSE.txt for more details.
// Modified by Anthropic, 2026-12-14

//! Division of integers of 128 bits, as lines with no branch. Two words are divided by one, which
//! is shifted up to its top bit. A known divisor of one word is divided by through its inverse,
//! which is found in digits of 32 bits.

ghost { from Rattle.mid.specs.Meaning use Regs, operand };
ghost { from Rattle.mid.types use BinOp };
ghost { from Rattle.to_mid.specs.Internal.Existing use Has, HasLong, Makes, MakesLong };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Computes, Gives, GivesIf };
ghost { from Rattle.to_mid.specs.Internal.Words use whole };
ghost { use Rattle.to_mid.specs.Internal.Words.Long as Halves };
ghost { from Rattle.to_mid.specs.Internal.Words.Long use GivesHalves, GivesHalvesIf, halves_in };

use super::{Long, folding, long, long_add, long_compare, long_mul, long_sub, reciprocal};
use crate::builder::{Builder, Word, number, test, word};
use crate::operator::integer::is_less;
use crate::operator::{bits, divide, overflow};
use crate::scalar::{I64, U64};
use ids::Class;
use machine::{Size, Width};
use mid::{BinOp, Cond, Inst, ThreeOp, UnOp};
use mir::Mode;

const DIGIT_BITS: u64 = 32;

const LOW_DIGIT: u64 = 0xFFFF_FFFF;

/// `MIN / -1` wraps.
pub(super) fn quotient(out: &mut Builder, signed: bool, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalvesIf out.old out.new result
          (λ regs. Halves.can_divide signed (halves_in regs right))
          λ regs. Halves.quotient signed (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    if !signed {
        return quick_quotient(out, left, right);
    }

    let dividend = negated_by(out, left.high, left);
    let divisor = magnitude(out, right);
    let quotient = quick_quotient(out, dividend, divisor);
    let sign = out.whole(BinOp::Xor, left.high, right.high);
    negated_by(out, sign, quotient)
}

pub(super) fn remainder(out: &mut Builder, signed: bool, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalvesIf out.old out.new result
          (λ regs. Halves.can_divide signed (halves_in regs right))
          λ regs. Halves.remainder signed (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    if !signed {
        return quick_remainder(out, left, right);
    }

    let dividend = negated_by(out, left.high, left);
    let divisor = magnitude(out, right);
    let remainder = quick_remainder(out, dividend, divisor);
    negated_by(out, left.high, remainder)
}

/// Negates the value if `sign` is negative.
pub(super) fn negated_by(out: &mut Builder, sign: Word, value: Long) -> Long
    requires { Has out.old sign × HasLong out.old value }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.negated_by (operand regs sign) (halves_in regs value)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let negated = long_sub(out, long(number(0), number(0)), value);
    let is_negative = is_less(I64, sign, number(0));
    let low = out.select(Class::Int, is_negative, negated.low, value.low);
    long(
        low,
        out.select(Class::Int, is_negative, negated.high, value.high),
    )
}

/// A positive number of two words stays a number, which has a reciprocal. A signed division by one
/// word is no faster through its inverse.
fn magnitude(out: &mut Builder, divisor: Long) -> Long
    requires { HasLong out.old divisor }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.magnitude (halves_in regs divisor)
    }
    ensures exists { MakesLong out.old out.new result }
{
    match divisor.high {
        Word::Imm { bits } if 0 < bits && bits < 1 << 63 => divisor,
        _ => negated_by(out, divisor.high, divisor),
    }
}

/// Whether the divisor is a number with bits in its high word alone, which divides the high word.
fn is_raised(divisor: Long) -> bool
    ensures { result ≡ true → (regs : Regs) → Halves.IsRaised (halves_in regs divisor) }
{
    match (divisor.low, divisor.high) {
        (Word::Imm { bits: low }, Word::Imm { bits: high }) => low == 0 && high != 0,
        _ => false,
    }
}

/// One word divides one word where both high words are 0. `simplify` makes the choice a branch.
fn quick_quotient(out: &mut Builder, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalvesIf out.old out.new result
          (λ regs. Halves.is_long_divisor (halves_in regs right))
          λ regs. Halves.quick_quotient (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    if is_raised(right) {
        return long(over(out, left.high, right.high), number(0));
    }
    if let Some(by) = reciprocal::of(right) {
        return reciprocal::quotient(out, left, right, by);
    }
    let highs = out.whole(BinOp::Or, left.high, right.high);
    let either = out.whole(BinOp::Or, right.low, right.high);
    let short = over(out, left.low, either);
    let full = direct_quotient(out, left, right);
    shortened(out, highs, short, full)
}

fn quick_remainder(out: &mut Builder, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalvesIf out.old out.new result
          (λ regs. Halves.is_long_divisor (halves_in regs right))
          λ regs. Halves.quick_remainder (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    if is_raised(right) {
        let low = out.whole(BinOp::Or, left.low, number(0));
        return long(low, left_over(out, left.high, right.high));
    }
    if let Some(by) = reciprocal::of(right) {
        return reciprocal::remainder(out, left, right, by);
    }
    if let Some(rest) = folding::rest_of(right) {
        let word = folding::folded(out, left, rest);
        return long(left_over(out, word, right.low), number(0));
    }
    let highs = out.whole(BinOp::Or, left.high, right.high);
    let either = out.whole(BinOp::Or, right.low, right.high);
    let rest = left_over(out, left.low, either);
    let full = direct_remainder(out, left, right);
    let below = capped(out, right, full);
    shortened(out, highs, rest, below)
}

/// The same remainder, in a form that shows it to be below a divisor of one word.
fn capped(out: &mut Builder, divisor: Long, rest: Long) -> Long
    requires { HasLong out.old divisor × HasLong out.old rest }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.capped (halves_in regs divisor) (halves_in regs rest)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let last = out.whole(BinOp::Sub, divisor.low, number(1));
    let is_below = is_less(U64, rest.low, divisor.low);
    let least = out.select(Class::Int, is_below, rest.low, last);
    long(if_narrow(out, divisor, least, rest.low), rest.high)
}

fn shortened(out: &mut Builder, highs: Word, short: Word, full: Long) -> Long
    requires { Has out.old highs × Has out.old short × HasLong out.old full }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.shortened (operand regs highs) (operand regs short) (halves_in regs full)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let both = long(number(0), highs);
    let low = if_narrow(out, both, short, full.low);
    long(low, if_narrow(out, both, number(0), full.high))
}

fn direct_remainder(out: &mut Builder, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalvesIf out.old out.new result
          (λ regs. Halves.is_long_divisor (halves_in regs right))
          λ regs. Halves.direct_remainder (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let quotient = direct_quotient(out, left, right);
    let taken = long_mul(out, quotient, right);
    let rest = long_sub(out, left, taken);
    long(rest.low, if_narrow(out, right, number(0), rest.high))
}

/// For a divisor of one word, `upper` and `rough` are the quotient's words. For one of two words,
/// `rough` gives a guess, which `settled` corrects.
fn direct_quotient(out: &mut Builder, left: Long, right: Long) -> Long
    requires { HasLong out.old left × HasLong out.old right }
    ensures value {
        GivesHalvesIf out.old out.new result
          (λ regs. Halves.is_long_divisor (halves_in regs right))
          λ regs. Halves.direct_quotient (halves_in regs left) (halves_in regs right)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let is_known = is_known(right);
    let either = out.whole(BinOp::Or, right.low, right.high);
    let upper = over_if_above(out, left.high, either);

    let leading = leading(out, right);
    let places = out.unary(UnOp::LeadingZeros, Size::S64, leading.high);
    let top = bits::funnel_shift(out, true, U64, leading.high, leading.low, places);
    let shift = Shift { places, top };
    let rough = rough(out, left, right, upper, shift, is_known);
    finished(out, left, right, long(rough, upper), places)
}

fn has_bit(low: u64, high: u64) -> bool
    ensures { result ≡ true → Halves.is_divisor (whole BinOp.Or low high) ≡ true }
{
    low | high != 0
}

/// Whether the divisor is a number other than 0.
fn is_known(divisor: Long) -> bool
    ensures {
        result ≡ true
        → (regs : Regs)
        → Halves.is_divisor (whole BinOp.Or (operand regs divisor.low) (operand regs divisor.high))
          ≡ true
    }
{
    match (divisor.low, divisor.high) {
        (Word::Imm { bits: low }, Word::Imm { bits: high }) => has_bit(low, high),
        _ => false,
    }
}

/// How far the divisor's first word moves up, and its top 64 bits after that.
#[derive(Clone, Copy)]
struct Shift {
    places: Word,
    top: Word,
}

/// The inverse of a known divisor is a number, so that two products take the division's place.
fn rough(out: &mut Builder, left: Long, right: Long, upper: Word, by: Shift, is_known: bool) -> Word
    requires {
        HasLong out.old left
        × HasLong out.old right
        × Has out.old upper
        × Has out.old by.places
        × Has out.old by.top
    }
    ensures value {
        Computes out.old out.new
          (λ regs.
            Halves.has_high_digit (operand regs by.top)
            && Halves.is_under
                (Halves.unshifted (halves_in regs left) (halves_in regs right) (operand regs upper))
                (Halves.if_narrow
                  (halves_in regs right)
                  (operand regs right.low)
                  (operand regs by.top)))
          λ regs.
            Halves.IsRough is_known
              (halves_in regs left)
              (halves_in regs right)
              (operand regs upper)
              (operand regs by.places)
              (operand regs by.top)
              (operand regs result)
    }
    ensures exists { Makes out.old out.new result }
{
    if !is_known {
        let dividend = unshifted(out, left, right, upper);
        let divisor = if_narrow(out, right, right.low, by.top);
        return at_once(out, dividend, divisor);
    }
    let inverse = inverse_of(out, by.top);
    let dividend = dividend(out, left, right, upper, by.places);
    by_inverse(out, dividend, by.top, inverse)
}

/// What `upper` leaves for a divisor of one word, and otherwise half of `left`.
fn unshifted(out: &mut Builder, left: Long, right: Long, upper: Word) -> Long
    requires { HasLong out.old left × HasLong out.old right × Has out.old upper }
    ensures value {
        GivesHalves out.old out.new result
          λ regs. Halves.unshifted (halves_in regs left) (halves_in regs right) (operand regs upper)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let taken = out.whole(BinOp::Mul, upper, right.low);
    let rest = out.whole(BinOp::Sub, left.high, taken);
    let half_low = bits::funnel_shift(out, false, U64, left.high, left.low, number(1));
    let half_high = out.whole(BinOp::Shr, left.high, number(1));
    let low = if_narrow(out, right, left.low, half_low);
    long(low, if_narrow(out, right, rest, half_high))
}

/// The same as `over`. `simplify` makes the choice a branch, which spares the division.
fn over_if_above(out: &mut Builder, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Halves.is_divisor (operand regs right))
          λ regs. Halves.over (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    let quotient = over(out, left, right);
    out.select(Class::Int, is_less(U64, left, right), number(0), quotient)
}

/// Divides two words by one, which is above the high word.
fn at_once(out: &mut Builder, dividend: Long, divisor: Word) -> Word
    requires { HasLong out.old dividend × Has out.old divisor }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Halves.is_under (halves_in regs dividend) (operand regs divisor))
          λ regs. Halves.divided (halves_in regs dividend) (operand regs divisor)
    }
    ensures exists { Makes out.old out.new result }
{
    let a = out.register(Class::Int, dividend.high);
    let b = out.register(Class::Int, dividend.low);
    let c = out.register(Class::Int, divisor);
    let dst = out.next_register();
    let op = ThreeOp::Divide { rest: false };
    word(out.define(Class::Int, Inst::Three { op, dst, a, b, c }))
}

fn finished(out: &mut Builder, left: Long, right: Long, narrow: Long, places: Word) -> Long
    requires {
        HasLong out.old left × HasLong out.old right × HasLong out.old narrow × Has out.old places
    }
    ensures value {
        GivesHalves out.old out.new result λ regs.
          Halves.finished
            (halves_in regs left)
            (halves_in regs right)
            (halves_in regs narrow)
            (operand regs places)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let back = out.whole(BinOp::Xor, places, number(63));
    let near = out.whole(BinOp::Shr, narrow.low, back);
    let settled = settled(out, left, right, near);
    let low = if_narrow(out, right, narrow.low, settled);
    long(low, if_narrow(out, right, narrow.high, number(0)))
}

/// Picks by whether the divisor is one word.
pub(super) fn if_narrow(out: &mut Builder, divisor: Long, narrow: Word, wide: Word) -> Word
    requires { HasLong out.old divisor × Has out.old narrow × Has out.old wide }
    ensures value {
        Gives out.old out.new result λ regs.
          Halves.if_narrow (halves_in regs divisor) (operand regs narrow) (operand regs wide)
    }
    ensures exists { Makes out.old out.new result }
{
    let is_narrow = test(Cond::Eq, Width::W64, divisor.high, number(0));
    out.select(Class::Int, is_narrow, narrow, wide)
}

/// The divisor, with its first word that counts in the high place.
fn leading(out: &mut Builder, divisor: Long) -> Long
    requires { HasLong out.old divisor }
    ensures value {
        GivesHalves out.old out.new result λ regs. Halves.leading (halves_in regs divisor)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let low = if_narrow(out, divisor, number(0), divisor.low);
    long(low, if_narrow(out, divisor, divisor.low, divisor.high))
}

/// What is divided by the divisor's top 64 bits. For a divisor of one word, that is what `upper`
/// leaves, shifted as the divisor is. Otherwise it is half of `left`.
fn dividend(out: &mut Builder, left: Long, right: Long, upper: Word, places: Word) -> Long
    requires {
        HasLong out.old left × HasLong out.old right × Has out.old upper × Has out.old places
    }
    ensures value {
        GivesHalves out.old out.new result λ regs.
          Halves.dividend
            (halves_in regs left)
            (halves_in regs right)
            (operand regs upper)
            (operand regs places)
    }
    ensures exists { MakesLong out.old out.new result }
{
    let taken = out.whole(BinOp::Mul, upper, right.low);
    let rest = out.whole(BinOp::Sub, left.high, taken);
    let rest_low = out.whole(BinOp::Shl, left.low, places);
    let rest_high = bits::funnel_shift(out, true, U64, rest, left.low, places);

    let half_low = bits::funnel_shift(out, false, U64, left.high, left.low, number(1));
    let half_high = out.whole(BinOp::Shr, left.high, number(1));
    let low = if_narrow(out, right, rest_low, half_low);
    long(low, if_narrow(out, right, rest_high, half_high))
}

/// The quotient by a divisor of two words, given that or one more.
fn settled(out: &mut Builder, left: Long, right: Long, near: Word) -> Word
    requires { HasLong out.old left × HasLong out.old right × Has out.old near }
    ensures value {
        Gives out.old out.new result
          λ regs. Halves.settled (halves_in regs left) (halves_in regs right) (operand regs near)
    }
    ensures exists { Makes out.old out.new result }
{
    let is_positive = out.flag(is_less(U64, number(0), near));
    let below = out.whole(BinOp::Sub, near, is_positive);
    let taken = long_mul(out, long(below, number(0)), right);
    let rest = long_sub(out, left, taken);
    let more = long_compare(out, Cond::Ule, Cond::Ule, right, rest);
    out.whole(BinOp::Add, below, more)
}

/// The low word of `(2 ^ 128 - 1) / divisor`, whose high word is 1 if the divisor's top bit is set.
fn inverse_of(out: &mut Builder, divisor: Word) -> Word
    requires { Has out.old divisor }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Halves.has_high_digit (operand regs divisor))
          λ regs. Halves.inverse_of (operand regs divisor)
    }
    ensures exists { Makes out.old out.new result }
{
    let high = out.whole(BinOp::Xor, divisor, number(u64::MAX));
    by_word(out, long(number(u64::MAX), high), divisor)
}

/// What `by_word` gives, by two products.
fn by_inverse(out: &mut Builder, dividend: Long, divisor: Word, inverse: Word) -> Word
    requires { HasLong out.old dividend × Has out.old divisor × Has out.old inverse }
    ensures value {
        Gives out.old out.new result λ regs.
          Halves.by_inverse (halves_in regs dividend) (operand regs divisor) (operand regs inverse)
    }
    ensures exists { Makes out.old out.new result }
{
    let low = out.whole(BinOp::Mul, inverse, dividend.high);
    let high = overflow::high_product(out, false, inverse, dividend.high);
    let estimate = long_add(out, long(low, high), dividend);
    let guess = out.whole(BinOp::Add, estimate.high, number(1));
    let taken = out.whole(BinOp::Mul, guess, divisor);
    let left = out.whole(BinOp::Sub, dividend.low, taken);
    adjusted(out, guess, left, estimate.low, divisor)
}

/// The guess is one too large if what it leaves passes the bound, and seldom one too small.
fn adjusted(out: &mut Builder, guess: Word, left: Word, bound: Word, divisor: Word) -> Word
    requires { Has out.old guess × Has out.old left × Has out.old bound × Has out.old divisor }
    ensures value {
        Gives out.old out.new result λ regs.
          Halves.adjusted
            (operand regs guess)
            (operand regs left)
            (operand regs bound)
            (operand regs divisor)
    }
    ensures exists { Makes out.old out.new result }
{
    let is_large = out.flag(is_less(U64, bound, left));
    let lower = out.whole(BinOp::Sub, guess, is_large);
    let restored = out.whole(BinOp::Add, left, divisor);
    let rest = out.select(Class::Int, is_less(U64, bound, left), restored, left);
    let is_small = out.flag(test(Cond::Uge, Width::W64, rest, divisor));
    out.whole(BinOp::Add, lower, is_small)
}

/// Divides two words by one, which has its top bit set and is above the high word.
fn by_word(out: &mut Builder, dividend: Long, divisor: Word) -> Word
    requires { HasLong out.old dividend × Has out.old divisor }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Halves.has_high_digit (operand regs divisor))
          λ regs. Halves.by_word (halves_in regs dividend) (operand regs divisor)
    }
    ensures exists { Makes out.old out.new result }
{
    let second = out.whole(BinOp::Shr, dividend.low, number(DIGIT_BITS));
    let last = out.whole(BinOp::And, dividend.low, number(LOW_DIGIT));
    let high = digit(out, dividend.high, second, divisor);

    let whole = with_digit(out, dividend.high, second);
    let taken = out.whole(BinOp::Mul, high, divisor);
    let rest = out.whole(BinOp::Sub, whole, taken);
    let low = digit(out, rest, last, divisor);
    with_digit(out, high, low)
}

/// Divides `top` with the digit `next` after it, on the same terms. The guess from the divisor's
/// high digit is at most two too large, and what its low digit is owed tells by how much.
fn digit(out: &mut Builder, top: Word, next: Word, divisor: Word) -> Word
    requires { Has out.old top × Has out.old next × Has out.old divisor }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Halves.has_high_digit (operand regs divisor))
          λ regs. Halves.digit (operand regs top) (operand regs next) (operand regs divisor)
    }
    ensures exists { Makes out.old out.new result }
{
    let high = out.whole(BinOp::Shr, divisor, number(DIGIT_BITS));
    let low = out.whole(BinOp::And, divisor, number(LOW_DIGIT));
    let guess = over(out, top, high);

    let taken = out.whole(BinOp::Mul, guess, high);
    let rest = out.whole(BinOp::Sub, top, taken);
    let left = with_digit(out, rest, next);
    let owed = out.whole(BinOp::Mul, guess, low);
    corrected(out, guess, left, owed, divisor)
}

fn corrected(out: &mut Builder, guess: Word, left: Word, owed: Word, divisor: Word) -> Word
    requires { Has out.old guess × Has out.old left × Has out.old owed × Has out.old divisor }
    ensures value {
        Gives out.old out.new result λ regs.
          Halves.corrected
            (operand regs guess)
            (operand regs left)
            (operand regs owed)
            (operand regs divisor)
    }
    ensures exists { Makes out.old out.new result }
{
    let is_short = out.flag(is_less(U64, left, owed));
    let lacking = out.whole(BinOp::Sub, owed, left);
    let is_far = out.flag(is_less(U64, divisor, lacking));
    let again = out.whole(BinOp::And, is_short, is_far);
    let once = out.whole(BinOp::Sub, guess, is_short);
    out.whole(BinOp::Sub, once, again)
}

fn with_digit(out: &mut Builder, top: Word, next: Word) -> Word
    requires { Has out.old top × Has out.old next }
    ensures value {
        Gives out.old out.new result
          λ regs. Halves.with_digit (operand regs top) (operand regs next)
    }
    ensures exists { Makes out.old out.new result }
{
    let raised = out.whole(BinOp::Shl, top, number(DIGIT_BITS));
    out.whole(BinOp::Or, raised, next)
}

fn left_over(out: &mut Builder, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Halves.is_divisor (operand regs right))
          λ regs. Halves.left_over (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    divide::remainder(out, Mode::Strict, U64, left, right)
}

fn over(out: &mut Builder, left: Word, right: Word) -> Word
    requires { Has out.old left × Has out.old right }
    ensures value {
        GivesIf out.old out.new result
          (λ regs. Halves.is_divisor (operand regs right))
          λ regs. Halves.over (operand regs left) (operand regs right)
    }
    ensures exists { Makes out.old out.new result }
{
    divide::quotient(out, Mode::Strict, U64, left, right)
}
