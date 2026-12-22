// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Integers of 128 bits, which are kept as two words.

ghost { from Rattle.flat.specs.Internal.Aggregates use TestsKey };
ghost { from Rattle.flat.specs.Internal.Existing use LabelExists, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow, KeepsFlowIf, MayJump };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    ArgumentsExist, DatumExists, IsBacked, SpendsExisting, StaysListed, ValuesExist, YieldsExisting
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Halves use
    Ends, HasSign, HasSigns, IsOffTheWords, KeepsBits, Lists, OperatesOnWords, Pairs, is_integer,
    shifts, sign_of
};
ghost { from Rattle.flat.specs.Internal.Operating.Halves.Checked use chooses };
ghost { from Rattle.flat.specs.Internal.Operating.Halves.Division use AllExist };
ghost {
  from Rattle.flat.specs.Internal.Operating.Numbers use
    CastsTo, OperatesOnOne, OperatesOnTwo, WritesNumber
};
ghost { from Rattle.flat.specs.Internal.Operating.Programs use can_run };
ghost { from Rattle.flat.specs.Internal.Operating.Vectors use two_words };
ghost { from Rattle.flat.specs.Internal.Operating.Wide use AreTwoLongs, FindsTwo };
ghost { from Rattle.flat.specs.Internal.Types use HasWidth, IsPair, IsType };
ghost { from Rattle.mir.specs.Meaning use binary_op_of, unary_op_of };
ghost { from Rattle.mir.types use operator-Mode as Mode };
ghost { use Rattle.o3_words.specs.Long };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

mod bits;
mod checked;
mod division;
pub mod floats;
mod programs;

use super::steps::{self, Step};
use super::{condition, from_word, is_in_word};
use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, Form, Lowerer, ORDERING, Type, WORD};
use crate::fold;
use division::Pair;
use flat_ir::*;
use mid::BinOp;
use mir::{BinaryOp, IntTy, Mode, Ty, UnaryOp, WideOp};

const BOOL: Type = Type {
    form: Form::Bool,
    size: 1,
};

/// Whether it is signed, if it has 128 bits.
#[inline(always)]
#[total]
pub fn sign_of(ty: Ty) -> Option<bool>
    ensures { result ≡ sign_of ty }
{
    match ty {
        Ty::Int(IntTy::U128) => Some(false),
        Ty::Int(IntTy::I128) => Some(true),
        _ => None,
    }
}

/// Of the two types of a cast, as `sign_of` gives them.
#[derive(Clone, Copy)]
pub struct Signs {
    pub from: Option<bool>,
    pub to: Option<bool>,
}

pub fn literal<level l>(l: &mut Lowerer, low: u64, high: u64) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures ty { result.ty ≡ two_words }
    ensures meaning { WritesNumber l.old l.new (low + 2 ^ 64 * high) result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    both(l, &programs::numbers(low, high), &[])
}

/// An exact or a truncating cast, from or to an integer of 128 bits.
pub fn cast<level l>(l: &mut Lowerer, signs: Signs, value: Datum, to: Type) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value × IsType to }
    ensures meaning { CastsTo l.old l.new to value result (HasSigns signs KeepsBits) }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if value.ty.is_float() || to.is_float() {
        floats::cast(l, signs, value, to)
    } else {
        between_integers(l, value, to)
    }
}

/// It keeps the low bits.
fn between_integers<level l>(l: &mut Lowerer, value: Datum, to: Type) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value × IsType to }
    ensures meaning { CastsTo l.old l.new to value result KeepsBits }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if value.ty != TWO_WORDS {
        if to == TWO_WORDS && is_in_word(value.ty) {
            return both(l, &programs::widening(value.ty.is_signed()), &[value.at]);
        }
    } else if to == TWO_WORDS {
        return value;
    } else if is_integer(to) {
        let low = l.word(value, 0);
        return to.at(from_word(l, to, low));
    }
    WORD.at(l.decline())
}

pub fn unary<level l>(l: &mut Lowerer, operator: UnaryOp, value: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value }
    ensures meaning { OperatesOnOne l.old l.new (unary_op_of operator) value result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if value.ty != TWO_WORDS {
        return WORD.at(l.decline());
    }
    let words = [l.word(value, 0), l.word(value, 1)];
    if let Some(steps) = bits::program(operator) {
        return both(l, steps, &words);
    }
    match operator {
        UnaryOp::Neg => both(l, programs::negation(), &words),
        UnaryOp::Not => both(l, programs::complement(), &words),
        UnaryOp::Abs(mode) if wraps(mode) => {
            let (low, high) = division::negated_by(&mut l.b, words[1], (words[0], words[1]));
            paired(l, low, high)
        }
        _ => WORD.at(l.decline()),
    }
}

/// Goes to `next` unless the integer is this key, or to `taken` if it is and more keys follow.
pub fn test_key<level l>(
    l: &mut Lowerer,
    tested: Datum,
    key: u128,
    is_last: bool,
    taken: Label,
    next: Label,
)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × (DatumExists l.old tested × IsPair tested.ty)
        × LabelExists l.old.b taken
        × LabelExists l.old.b next
    }
    ensures meaning { TestsKey l.old l.new tested key is_last taken next }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlowIf l.old.b l.new.b λ flow. MayJump flow taken × MayJump flow next }
{
    let words = [l.word(tested, 0), l.word(tested, 1)];
    let (low, high) = ((key % (1 << 64)) as u64, (key / (1 << 64)) as u64);
    let (distance, zero) = steps::run(&mut l.b, WORD, &programs::distance(low, high), &words);
    let (condition, label) = if is_last {
        (NOT_EQUAL, next)
    } else {
        (EQUAL, taken)
    };
    l.b.branch(condition, 8, distance, zero, label);
}

/// The first operand has this sign, if it is known to have 128 bits.
pub fn binary<level l>(
    l: &mut Lowerer,
    operator: BinaryOp,
    sign: Option<bool>,
    first: Datum,
    second: Datum,
) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old first × DatumExists l.old second }
    ensures meaning {
        OperatesOnTwo l.old l.new (HasSign sign) (binary_op_of operator) first second result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let Some(is_signed) = sign else {
        return WORD.at(l.decline());
    };
    if first.ty != TWO_WORDS {
        return WORD.at(l.decline());
    }
    let (low, high) = (l.word(first, 0), l.word(first, 1));
    if second.ty == TWO_WORDS {
        let words = [low, high, l.word(second, 0), l.word(second, 1)];
        on_words(l, operator, is_signed, words)
    } else if is_shift(operator) && is_integer(second.ty) {
        on_words(l, operator, is_signed, [low, high, second.at, second.at])
    } else {
        WORD.at(l.decline())
    }
}

fn on_words<level l>(
    l: &mut Lowerer,
    operator: BinaryOp,
    is_signed: bool,
    words: [Value; 4],
) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValuesExist l.old words }
    ensures meaning { OperatesOnWords l.old l.new operator is_signed words result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if checked::chooses(operator) {
        return choosing(l, operator, is_signed, words);
    }
    let less = condition(BinaryOp::Lt, is_signed);
    let greater = condition(BinaryOp::Gt, is_signed);
    match operator {
        BinaryOp::Add(mode) if wraps(mode) => both(l, programs::sum(), &words),
        BinaryOp::Sub(mode) if wraps(mode) => both(l, programs::difference(), &words),
        BinaryOp::Mul(mode) if wraps(mode) => both(l, programs::product(), &words),
        BinaryOp::Div(mode) if wraps(mode) => {
            let (x, y) = ((words[0], words[1]), (words[2], words[3]));
            let (low, high) = division::quotient(&mut l.b, is_signed, x, y);
            paired(l, low, high)
        }
        BinaryOp::Rem(mode) if wraps(mode) => {
            let (x, y) = ((words[0], words[1]), (words[2], words[3]));
            let (low, high) = division::remainder(&mut l.b, is_signed, x, y);
            paired(l, low, high)
        }
        BinaryOp::BitAnd => both(l, &programs::on_each(BinOp::And), &words),
        BinaryOp::BitOr => both(l, &programs::on_each(BinOp::Or), &words),
        BinaryOp::BitXor => both(l, &programs::on_each(BinOp::Xor), &words),
        BinaryOp::Shl(_) => {
            let at_once = is_off_the_words(l, words[2]);
            both(l, &programs::to_left(at_once), &words)
        }
        BinaryOp::Shr(_) => {
            let at_once = is_off_the_words(l, words[2]);
            both(l, &programs::to_right(at_once, is_signed), &words)
        }
        BinaryOp::RotateLeft => both(l, &programs::turned(true), &words),
        BinaryOp::RotateRight => both(l, &programs::turned(false), &words),
        BinaryOp::ThreeWay => last(l, ORDERING, &programs::ordering(greater, less), &words),
        BinaryOp::Eq => last(l, BOOL, &programs::equality(EQUAL), &words),
        BinaryOp::Ne => last(l, BOOL, &programs::equality(NOT_EQUAL), &words),
        BinaryOp::Lt => last(l, BOOL, &programs::order(less, BELOW), &words),
        BinaryOp::Le => last(l, BOOL, &programs::order(less, BELOW_OR_EQUAL), &words),
        BinaryOp::Gt => last(l, BOOL, &programs::order(greater, ABOVE), &words),
        BinaryOp::Ge => last(l, BOOL, &programs::order(greater, ABOVE_OR_EQUAL), &words),
        _ => WORD.at(l.decline()),
    }
}

fn choosing<level l>(
    l: &mut Lowerer,
    operator: BinaryOp,
    is_signed: bool,
    words: [Value; 4],
) -> Datum
where
    l >= 1,
    logic l
    requires given { IsTrue (chooses operator) }
    requires exist { IsBacked l.old × ValuesExist l.old words }
    ensures meaning { OperatesOnWords l.old l.new operator is_signed words result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (x, y) = ((words[0], words[1]), (words[2], words[3]));
    let (low, high) = checked::choose(&mut l.b, operator, is_signed, x, y);
    paired(l, low, high)
}

/// Takes the `arguments`, and gives the wrapped result and the flag.
pub fn overflowing<level l>(l: &mut Lowerer, operator: WideOp, is_signed: bool) -> (Datum, Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old }
    ensures meaning { FindsTwo l.old l.new operator (Some is_signed) result.0 result.1 }
    ensures exists {
        SpendsExisting l.old l.new × DatumExists l.new result.0 × DatumExists l.new result.1
    }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(op) = checked::flagged(operator)
        && let Some((x, y)) = two_arguments(l)
    {
        l.arguments.clear();
        let (wrapped, flag) = checked::overflowing(&mut l.b, op, is_signed, x, y);
        return (paired(l, wrapped.0, wrapped.1), BOOL.at(flag));
    }
    let nothing = WORD.at(l.decline());
    (nothing, nothing)
}

/// Their words, if there are two and each has two words.
fn two_arguments(l: &Lowerer) -> Option<(Pair, Pair)>
    requires { IsBacked l.now × ArgumentsExist l.now }
    ensures meaning { IfSome result λ it. AreTwoLongs l.now it.0 it.1 }
    ensures exists { IfSome result λ it. AllExist l.now.b [ it.0.0, it.0.1, it.1.0, it.1.1 ] }
{
    if l.arguments.len() != 2 {
        return None;
    }
    let (first, second) = (l.arguments.item(0).0, l.arguments.item(1).0);
    if first.ty != TWO_WORDS || second.ty != TWO_WORDS {
        return None;
    }
    let x = (l.word(first, 0), l.word(first, 1));
    Some((x, (l.word(second, 0), l.word(second, 1))))
}

#[inline(always)]
#[total]
fn wraps(mode: Mode) -> bool
    ensures plainly { IsTrue result → ¬ (mode ≡ Mode.Saturating) }
    ensures value { result ≡ Long.wraps mode }
{
    matches!(mode, Mode::Strict | Mode::Wrapping)
}

/// The last result of a program, as a scalar.
fn last(l: &mut Lowerer, ty: Type, steps: &[Step], operands: &[Value]) -> Datum
    requires given { IsTrue (can_run (length operands.now) steps.now) × HasWidth ty }
    requires exist { IsBacked l.old × ValuesExist l.old operands.now }
    ensures meaning { Ends l.old l.new ty steps.now operands.now result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    ty.at(steps::run(&mut l.b, WORD, steps, operands).1)
}

/// The last two results of a program, as an integer.
fn both(l: &mut Lowerer, steps: &[Step], operands: &[Value]) -> Datum
    requires given { IsTrue (can_run (length operands.now) steps.now) }
    requires exist { IsBacked l.old × ValuesExist l.old operands.now }
    ensures meaning { Pairs l.old l.new steps.now operands.now result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (low, high) = steps::run(&mut l.b, WORD, steps, operands);
    paired(l, low, high)
}

fn paired(l: &mut Lowerer, low: Value, high: Value) -> Datum
    requires { IsBacked l.old × ValueExists l.old.b low × ValueExists l.old.b high }
    ensures meaning { Lists l.old l.new low high result }
    ensures exists { YieldsExisting l.old l.new result }
{
    let first = l.words.push(low);
    l.words.push(high);
    TWO_WORDS.at(first)
}

/// Whether a count is known not to be a multiple of 64.
fn is_off_the_words(l: &Lowerer, count: Value) -> bool
    requires { IsBacked l.now × ValueExists l.now.b count }
    ensures { IsTrue result → IsOffTheWords l.now.b count }
{
    match fold::bits(&l.b, count) {
        Some(bits) => bits % 64 != 0,
        None => false,
    }
}

#[inline(always)]
#[total]
fn is_shift(operator: BinaryOp) -> bool
    ensures { result ≡ shifts operator }
{
    matches!(
        operator,
        BinaryOp::Shl(_) | BinaryOp::Shr(_) | BinaryOp::RotateLeft | BinaryOp::RotateRight
    )
}

#[inline(always)]
#[total]
fn is_integer(ty: Type) -> bool
    ensures { result ≡ is_integer ty.form }
{
    matches!(ty.form, Form::Unsigned | Form::Signed)
}
