// Modified by Anthropic, 2026-12-14

//! Arithmetic on words.

ghost {
  from Rattle.flat.specs.Adding use
    Computes, Does, Folds, Has, IsDivisor, class_of, division_width, mapped, shifted_class,
    with_sign
};
ghost { from Rattle.flat.specs.Internal.Existing use GivesExisting, IsIndexed, ValueExists };
ghost {
  from Rattle.flat.specs.Internal.Fine use AreFine, AreWords, IsAlu, IsShift, IsSide, IsWide, Makes
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Operators use alu_of, is_wide, shift_of };
ghost { from Rattle.flat_ir.specs.Program use op_at };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Bits use has_one_bit as is_power_of_two };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use none };

use crate::builder::Builder;
use crate::fold;
use crate::fold::{address, bytes};
use flat_ir::*;

/// With a width of 4, this clears the high half. Any other width is 8.
pub fn alu(b: &mut Builder, operator: u8, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left
        → Has b.old right
        → Does b.old b.new result Kind.Alu width operator left right 0
    }
    ensures fine {
        AreFine b.old
        → AreWords b.old left right × IsAlu operator width
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if operator != SUB && b.at(left).kind == Kind::Constant {
        ordered_alu(b, operator, width, right, left)
    } else {
        ordered_alu(b, operator, width, left, right)
    }
}

#[inline(always)]
fn ordered_alu(b: &mut Builder, operator: u8, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left
        → Has b.old right
        → Does b.old b.new result Kind.Alu width operator left right 0
    }
    ensures fine {
        AreFine b.old
        → AreWords b.old left right × IsAlu operator width
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if let Some(y) = fold::bits(b, right) {
        if let Some(x) = fold::bits(b, left) {
            return fold::constant(b, folded(operator, width, x, y));
        }
        if operator == AND && y == 0 {
            return fold::constant(b, 0);
        }
        if operator == AND && y == 1 && is_test(b, left) {
            return left;
        }
        if width == 8 && (operator == ADD || operator == SUB) {
            let start = address::address(b, left);
            let way = if operator == ADD { y } else { y.wrapping_neg() };
            let sum = address::advance(b, start, way);
            return address::pointer(b, sum);
        }
    }

    let class = width.min(class_for(operator, b.at(left).class, b.at(right).class));
    b.push(op(
        Kind::Alu,
        if class <= 4 { 4 } else { 8 },
        operator,
        class,
        left,
        right,
    ))
}

#[inline(always)]
fn is_test(b: &Builder, value: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IsTrue result → (op_at (program_of b.now) value).kind ≡ Kind.Compare }
{
    matches!(b.at(value).kind, Kind::Compare)
}

#[inline(always)]
pub fn folded(operator: u8, width: u8, x: u64, y: u64) -> u64
    ensures { Folds (alu_of operator) width (x % 256 ^ width) (y % 256 ^ width) result }
{
    let mask = mask(width);
    match operator {
        ADD => x.wrapping_add(y) & mask,
        SUB => x.wrapping_sub(y) & mask,
        AND => x & y & mask,
        OR => (x | y) & mask,
        _ => (x ^ y) & mask,
    }
}

#[inline(always)]
fn class_for(operator: u8, first: u8, second: u8) -> u8
    ensures { result ≡ class_of operator first second }
{
    match operator {
        AND => first.min(second),
        OR | XOR => first.max(second),
        _ => 8,
    }
}

pub fn multiply(b: &mut Builder, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left
        → Has b.old right
        → Does b.old b.new result Kind.Multiply width 0 left right 0
    }
    ensures fine {
        AreFine b.old → AreWords b.old left right × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if b.at(left).kind == Kind::Constant {
        ordered_multiply(b, width, right, left)
    } else {
        ordered_multiply(b, width, left, right)
    }
}

#[inline(always)]
fn ordered_multiply(b: &mut Builder, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left
        → Has b.old right
        → Does b.old b.new result Kind.Multiply width 0 left right 0
    }
    ensures fine {
        AreFine b.old → AreWords b.old left right × IsWide width → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if let Some(y) = fold::bits(b, right) {
        if let Some(x) = fold::bits(b, left) {
            return fold::constant(b, x.wrapping_mul(y) & mask(width));
        } else if y.is_power_of_two() && y <= mask(width) {
            return shift_by(b, SHL, width, left, byte(y.trailing_zeros()));
        }
    }
    b.push(op(Kind::Multiply, width, 0, width, left, right))
}

pub fn shift(b: &mut Builder, operator: u8, width: u8, value: Value, count: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old value × ValueExists b.old count }
    ensures meaning {
        Has b.old value
        → Has b.old count
        → 0 < count
        → Does b.old b.new result Kind.Shift width operator value count 0
    }
    ensures fine {
        AreFine b.old
        → AreWords b.old value count × IsShift operator width
        → Makes b.old b.new false result
    }
    ensures adds { Has b.old value → Computes b.old b.new result λ _ _ _ _. none }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let by = b.at(count);
    if by.kind == Kind::Constant {
        shift_by(b, operator, width, value, count_within(width, by.c as u64))
    } else {
        b.push(op(Kind::Shift, width, operator, width, value, count))
    }
}

#[inline(always)]
fn count_within(width: u8, count: u64) -> u8
    ensures { IsTrue (is_wide width) → result ≡ count % 256 % (8 * width) }
{
    byte(low(count)) & if width == 8 { 63 } else { 31 }
}

/// The count is in `d`, as there is no second operand.
pub fn shift_by(b: &mut Builder, operator: u8, width: u8, value: Value, count: u8) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Does b.old b.new result Kind.Shift width operator value 0 count
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false value × IsShift operator width × (count < 8 * width)
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if count == 0 {
        return bytes::extend(b, value, width, false);
    }
    if operator != SAR
        && let Some(x) = fold::bits(b, value)
    {
        return fold::constant(b, shifted(operator, width, x, count));
    }
    if takes_high_half(b, operator, width, value, count) {
        return bytes::extract(b, value, 4, 4, false);
    }
    push_shift(b, operator, width, value, count)
}

/// Of a word that was put together.
#[inline(always)]
fn takes_high_half(b: &Builder, operator: u8, width: u8, value: Value, count: u8) -> bool
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IsTrue result → ((operator ≡ 5) × (width ≡ 8)) × (count ≡ 32) }
{
    count == 32 && operator == SHR && width == 8 && b.at(value).kind == Kind::Insert
}

#[inline(always)]
pub fn shifted(operator: u8, width: u8, x: u64, count: u8) -> u64
    ensures {
        ¬ (operator ≡ 7)
        → count < 8 * width
        → Folds (shift_of operator) width (x % 256 ^ width) count result
    }
{
    let mask = mask(width);
    if operator == SHL {
        shifted_up(x & mask, count) & mask
    } else {
        shifted_down(x & mask, count) & mask
    }
}

pub fn push_shift(b: &mut Builder, operator: u8, width: u8, value: Value, count: u8) -> Value
    requires { IsIndexed b.old × ValueExists b.old value }
    ensures meaning {
        Has b.old value → Does b.old b.new result Kind.Shift width operator value 0 count
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false value × IsShift operator width
        → (0 < count) × (count < 8 * width)
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let class = shifted_class(operator, width, b.at(value).class, count);
    b.push(Op {
        d: count as u32,
        ..op(Kind::Shift, width, operator, class, value, ANY)
    })
}

#[inline(always)]
fn shifted_class(operator: u8, width: u8, own: u8, count: u8) -> u8
    ensures { result ≡ shifted_class operator width own count }
{
    match operator {
        SHR => own.min(width).saturating_sub(count / 8),
        SHL => (own.min(width) as u32 + (count as u32 + 7) / 8).min(width as u32) as u8,
        _ => width,
    }
}

/// An unsigned dividend has at most `width` bytes.
pub fn divide(b: &mut Builder, how: u8, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left
        → Has b.old right
        → Does b.old b.new result Kind.Divide (division_width how width) how left right 0
    }
    ensures fine {
        AreFine b.old → AreWords b.old left right × (how ≤ 3) → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if how == SIGNED || how == SIGNED + REMAINDER {
        if let Some(divisor) = fold::bits(b, right) {
            if 0 < divisor && divisor < 1 << 63 {
                return by_magnitude(b, how - SIGNED, left, divisor);
            }
        }
    }
    divide_plainly(b, how, width, left, right)
}

/// Divides the magnitude by a positive number, and gives the result the dividend's sign.
fn by_magnitude(b: &mut Builder, how: u8, left: Value, divisor: u64) -> Value
    requires { IsIndexed b.old × ValueExists b.old left }
    ensures meaning {
        Has b.old left
        → ((how ≡ 0) ⊎ (how ≡ 2)) × (0 < divisor)
        → Computes b.old b.new result (mapped left (2 ^ 64) (with_sign how divisor))
    }
    ensures fine {
        AreFine b.old → IsSide b.old false left × (how ≤ 3) → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let sign = shift_by(b, SAR, 8, left, 63);
    let flipped = alu(b, XOR, 8, left, sign);
    let size = alu(b, SUB, 8, flipped, sign);
    let by = fold::constant(b, divisor);
    let part = divide_plainly(b, how, 8, size, by);
    let back = alu(b, XOR, 8, part, sign);
    alu(b, SUB, 8, back, sign)
}

fn divide_plainly(b: &mut Builder, how: u8, width: u8, left: Value, right: Value) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × ValueExists b.old right }
    ensures meaning {
        Has b.old left
        → Has b.old right
        → Does b.old b.new result Kind.Divide (division_width how width) how left right 0
    }
    ensures fine {
        AreFine b.old → AreWords b.old left right × (how ≤ 3) → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let wide = division_width(how, width);
    let divisor = known_divisor(b, how, wide, right);

    if divisor.is_power_of_two() {
        if how == REMAINDER {
            let below = fold::constant(b, divisor.wrapping_sub(1));
            return alu(b, AND, wide, left, below);
        }
        return shift_by(b, SHR, wide, left, byte(divisor.trailing_zeros()));
    }

    let quotient = by_reciprocal(b, left, divisor, wide.wrapping_mul(8));
    if quotient == ANY {
        b.push(op(Kind::Divide, wide, how, wide, left, right))
    } else if how == REMAINDER {
        let whole = multiply(b, wide, quotient, right);
        alu(b, SUB, wide, left, whole)
    } else {
        quotient
    }
}

#[inline(always)]
fn division_width(how: u8, width: u8) -> u8
    ensures value { result ≡ division_width how width }
    ensures wide { (result ≡ 8) ⊎ ((result ≡ 4) × (how % 2 ≡ 0)) }
{
    if width <= 4 && how & SIGNED == 0 {
        4
    } else {
        8
    }
}

/// Zero unless the division is unsigned and by a constant.
#[inline(always)]
fn known_divisor(b: &Builder, how: u8, width: u8, value: Value) -> u64
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures meaning { IsTrue (is_wide width) → 0 < result → IsDivisor b.now how width value result }
    ensures fine { IsTrue (is_wide width) → result < 256 ^ width }
{
    if how & SIGNED != 0 {
        return 0;
    }
    match fold::bits(b, value) {
        Some(bits) => bits & mask(width),
        None => 0,
    }
}

/// Multiplies by a reciprocal, if one is exact for every number of this many bits.
fn by_reciprocal(b: &mut Builder, left: Value, divisor: u64, bits: u8) -> Value
    requires { IsIndexed b.old × ValueExists b.old left }
    ensures meaning {
        Has b.old left
        → ((bits ≡ 32) ⊎ (bits ≡ 64)) × (is_power_of_two divisor ≡ false)
        → ((result ≡ 0) × (b.new ≡ b.old))
          ⊎ ((0 < divisor) × Computes b.old b.new result (mapped left (2 ^ bits) λ n. n / divisor))
    }
    ensures fine {
        AreFine b.old
        → IsSide b.old false left
        → is_power_of_two divisor ≡ false
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if divisor == 0 {
        return ANY;
    }

    let log = byte(divisor.leading_zeros()) ^ 63;
    if bits == 32 && log < 32 {
        let one = shifted_up(1 << 32, log);
        let factor = (one / divisor).wrapping_add(1);
        if factor.wrapping_mul(divisor).wrapping_sub(one) <= shifted_up(1, log) {
            let factor = fold::constant(b, factor);
            let product = multiply(b, 8, left, factor);
            return shift_by(b, SHR, 8, product, log.wrapping_add(32));
        }
        let factor = fold::constant(b, (u64::MAX / divisor).wrapping_add(1));
        return b.push(op(Kind::MultiplyHigh, 8, 0, 4, left, factor));
    }

    let one = (shifted_up(1, log) as u128) << 64;
    let factor = (one / divisor as u128).wrapping_add(1);
    if factor.wrapping_mul(divisor as u128).wrapping_sub(one) > shifted_up(1, log) as u128 {
        if divisor % 2 == 0 {
            return by_halves(b, left, divisor / 2, log.saturating_sub(1), one / 2);
        }
        return by_mean(b, left, divisor, log, one);
    }
    let factor = fold::constant(b, (factor % 0x1_0000_0000_0000_0000) as u64);
    let high = b.push(op(Kind::MultiplyHigh, 8, 0, 8, left, factor));
    shift_by(b, SHR, 8, high, log)
}

/// Divides by twice `half`. Half of the dividend has a bit to spare, so a word holds the factor.
fn by_halves(b: &mut Builder, left: Value, half: u64, log: u8, one: u128) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × (0 < half) }
    ensures meaning {
        (bound : ℕ)
        → Has b.old left
        → (2 ^ log < half) × (half < 2 ^ (log + 1)) × (one ≡ 2 ^ (64 + log)) × (log < 63)
        → Computes b.old b.new result (mapped left bound λ n. n / (2 * half))
    }
    ensures fine {
        AreFine b.old → IsSide b.old false left × (log < 64) → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let factor = (one / half as u128).wrapping_add(1);
    let part = shift_by(b, SHR, 8, left, 1);
    let factor = fold::constant(b, (factor % 0x1_0000_0000_0000_0000) as u64);
    let high = b.push(op(Kind::MultiplyHigh, 8, 0, 8, part, factor));
    shift_by(b, SHR, 8, high, log)
}

/// The factor has 65 bits. Its top bit adds the dividend, and the mean keeps that sum in a word.
fn by_mean(b: &mut Builder, left: Value, divisor: u64, log: u8, one: u128) -> Value
    requires { IsIndexed b.old × ValueExists b.old left × (0 < divisor) }
    ensures meaning {
        (bound : ℕ)
        → Has b.old left
        → (2 ^ log < divisor) × (divisor < 2 ^ (log + 1)) × (one ≡ 2 ^ (64 + log))
        → ((result ≡ 0) × (b.new ≡ b.old))
          ⊎ Computes b.old b.new result (mapped left bound λ n. n / divisor)
    }
    ensures fine { AreFine b.old → IsSide b.old false left → Makes b.old b.new false result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if log >= 63 {
        return ANY;
    }
    let factor = (one.wrapping_mul(2) / divisor as u128).wrapping_add(1);
    let factor = fold::constant(b, (factor % 0x1_0000_0000_0000_0000) as u64);
    let high = b.push(op(Kind::MultiplyHigh, 8, 0, 8, left, factor));
    let rest = alu(b, SUB, 8, left, high);
    let half = shift_by(b, SHR, 8, rest, 1);
    let mean = alu(b, ADD, 8, half, high);
    shift_by(b, SHR, 8, mean, log)
}
