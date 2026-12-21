// Modified by Anthropic, 2026-12-14

//! The parts of a division. Each says what its operands are.

ghost { use Rattle.flat.specs.Internal.Operating.Halves.Division };

use crate::scalars::steps::Step;
use crate::scalars::steps::Step::{Apply, Leading, Number, Over, OverLong, Pick, Test};
use flat_ir::*;
use mid::BinOp::{Add, Mul, MulHigh, Or, Shl, Shr, Sub, Xor};

/// The sign, and the integer that is negated if the sign is negative.
const NEGATED: [Step; 7] = [
    Number(0),
    Apply(Sub, 3, 1),
    Apply(Sub, 3, 2),
    Test(BELOW, 3, 1),
    Apply(Sub, 5, 6),
    Pick(LESS, 0, 3, 4, 1),
    Pick(LESS, 0, 3, 7, 2),
];

/// The high words. The last word has the quotient's sign.
const SIGN: [Step; 1] = [Apply(Xor, 0, 1)];

/// The dividend's high word, and the divisor. It is zero only if `UPPER` is needed.
const SHORT: [Step; 2] = [Test(BELOW, 0, 1), Apply(Or, 2, 3)];

/// A flag and a word, which is kept if the flag is zero.
const UNLESS: [Step; 2] = [Number(0), Pick(EQUAL, 0, 2, 1, 2)];

/// Both integers. It gives the quotient's high word, for a divisor of one word.
const UPPER: [Step; 1] = [Over(1, 2)];

/// The dividend, a divisor of one word and that high word. It gives the low one.
const NARROW: [Step; 3] = [Apply(Mul, 3, 2), Apply(Sub, 1, 4), OverLong(5, 0, 2)];

/// The divisor's high word.
const IS_NARROW: [Step; 2] = [Number(0), Test(EQUAL, 0, 1)];

/// Both integers, for a divisor of two words. Half of the dividend over the divisor's top 64 bits
/// gives a guess, which is corrected.
const WIDE: [Step; 33] = [
    Leading(3),
    Apply(Shl, 3, 4),
    Number(1),
    Apply(Shr, 2, 6),
    Number(63),
    Apply(Xor, 4, 8),
    Apply(Shr, 7, 9),
    Apply(Or, 5, 10),
    Apply(Shr, 0, 6),
    Apply(Shl, 1, 6),
    Number(62),
    Apply(Shl, 13, 14),
    Apply(Or, 12, 15),
    Apply(Shr, 1, 6),
    OverLong(17, 16, 11),
    Apply(Shr, 18, 9),
    Number(0),
    Test(BELOW, 20, 19),
    Apply(Sub, 19, 21),
    Apply(MulHigh, 22, 2),
    Apply(Mul, 22, 2),
    Apply(Mul, 22, 3),
    Apply(Mul, 20, 2),
    Apply(Add, 25, 26),
    Apply(Add, 23, 27),
    Apply(Sub, 0, 24),
    Apply(Sub, 1, 28),
    Test(BELOW, 0, 24),
    Apply(Sub, 30, 31),
    Test(BELOW_OR_EQUAL, 2, 29),
    Test(BELOW_OR_EQUAL, 3, 32),
    Pick(EQUAL, 3, 32, 33, 34),
    Apply(Add, 22, 35),
];

/// The divisor's high word, the low word of each way, and the high word of the first.
const FINISHED: [Step; 3] = [Number(0), Pick(EQUAL, 0, 4, 1, 2), Pick(EQUAL, 0, 4, 3, 4)];

/// Both integers and their quotient. It gives the remainder.
const LEFT: [Step; 12] = [
    Apply(MulHigh, 4, 2),
    Apply(Mul, 4, 2),
    Apply(Mul, 4, 3),
    Apply(Mul, 5, 2),
    Apply(Add, 8, 9),
    Apply(Add, 6, 10),
    Apply(Sub, 1, 11),
    Test(BELOW, 0, 7),
    Apply(Sub, 12, 13),
    Number(0),
    Apply(Sub, 0, 7),
    Pick(EQUAL, 3, 15, 15, 14),
];

#[total]
pub fn negated() -> &'static [Step]
    ensures { result.now ≡ Division.negated }
{
    &NEGATED
}

#[total]
pub fn sign() -> &'static [Step]
    ensures { result.now ≡ Division.sign }
{
    &SIGN
}

#[total]
pub fn upper() -> &'static [Step]
    ensures { result.now ≡ Division.upper }
{
    &UPPER
}

#[total]
pub fn short() -> &'static [Step]
    ensures { result.now ≡ Division.short }
{
    &SHORT
}

#[total]
pub fn unless() -> &'static [Step]
    ensures { result.now ≡ Division.kept_unless }
{
    &UNLESS
}

#[total]
pub fn narrow() -> &'static [Step]
    ensures { result.now ≡ Division.narrow }
{
    &NARROW
}

#[total]
pub fn is_narrow() -> &'static [Step]
    ensures { result.now ≡ Division.is_narrow }
{
    &IS_NARROW
}

#[total]
pub fn wide() -> &'static [Step]
    ensures { result.now ≡ Division.wide }
{
    &WIDE
}

#[total]
pub fn finished() -> &'static [Step]
    ensures { result.now ≡ Division.finished }
{
    &FINISHED
}

#[total]
pub fn left() -> &'static [Step]
    ensures { result.now ≡ Division.left }
{
    &LEFT
}
