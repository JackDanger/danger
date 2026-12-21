// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators on scalars.

ghost { from Rattle.flat.specs.Adding use Has };
ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Fine use AreFine, AreWords, IsSide, IsThere, Makes };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, StaysListedWith, YieldsExisting
};
ghost {
  from Rattle.flat.specs.Internal.Operating use
    WritesBinary, WritesBitCast, WritesConversion, WritesFromWord, WritesLiteral, WritesSaturation,
    WritesSymbol, WritesTruncation, WritesUnary
};
ghost {
  from Rattle.flat.specs.Internal.Scalars use
    Calculates, Converts, IsBinary, IsBinaryAs, IsInMode, IsLiteral, IsOperand, IsReady, IsUnary,
    IsWordType, MayBeOperand, OnWords, Reinterprets, Saturates, Truncates, Widens, all_bits,
    answer_type, condition_of, is_bool, is_comparison, is_large, is_test, ordering_type, span,
    widened
};
ghost { from Rattle.flat.specs.Internal.Types use HasWidth, IsType, is_float, is_scalar };
ghost { from Rattle.flat_ir.specs.Operators use is_width };
ghost { from Rattle.mir.types use operator-BinaryOp as BinaryOp };
ghost { from RattleLemmas.Tests use IsTrue };

mod clamping;
mod comparing;
mod composed;
mod counts;
pub mod floats;
pub mod intrinsics;
pub mod long;
mod retrying;
mod rotations;
pub mod steps;
pub mod wide;

use crate::data::{Datum, Form, Lowerer, Type, WORD};
use crate::fold;
use crate::fold::arithmetic::{alu, divide, multiply, shift};
use crate::fold::bytes::{compare, extend, to_float, to_word};
use flat_ir::*;
use mir::{BinaryOp, Mode, UnaryOp};
use object::Symbol;

/// A constant that isn't a scalar is uninitialized.
#[inline]
pub fn literal<level l>(l: &mut Lowerer, ty: Type, bits: u64) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IsType ty }
    ensures ty { result.ty ≡ ty }
    ensures blank { is_scalar ty.form ≡ false → (result.at ≡ 0xFFFF_FFFF) × (l.new ≡ l.old) }
    ensures scalar {
        Has l.old.b 0
        → IsTrue (is_scalar ty.form)
        → Calculates l.old l.new result.at (IsLiteral l.old.b l.new.b result.at ty bits)
    }
    ensures fine {
        AreFine l.old.b
        → IsType ty × IsTrue (is_scalar ty.form)
        → Makes l.old.b l.new.b (is_float ty.form) result.at
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures lowers { WritesLiteral l.old l.new ty bits result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !ty.is_scalar() {
        return ty.at(NONE);
    }
    let word = fold::constant(&mut l.b, with_sign(ty, bits));
    if ty.is_float() {
        ty.at(to_float(&mut l.b, word, ty.width()))
    } else {
        ty.at(word)
    }
}

#[inline(always)]
#[total]
fn with_sign(ty: Type, bits: u64) -> u64
    requires { IsType ty }
    ensures { IsTrue (is_width ty.size) → bits < 256 ^ ty.size → result ≡ widened ty bits }
{
    if ty.is_signed() {
        extended(bits, ty.width(), true)
    } else {
        bits
    }
}

/// A scalar, from a word with its bits at the bottom.
#[inline]
pub fn from_word<level l>(l: &mut Lowerer, ty: Type, word: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b word }
    requires sized { IsType ty }
    ensures meaning {
        Has l.old.b word → Calculates l.old l.new result (Widens l.old.b l.new.b result ty word)
    }
    ensures fine {
        AreFine l.old.b
        → IsType ty × IsThere l.old.b word × (is_float ty.form ≡ false → IsSide l.old.b false word)
        → Makes l.old.b l.new.b (is_float ty.form) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures lowers { WritesFromWord l.old l.new ty word result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match ty.form {
        Form::Float => to_float(&mut l.b, word, ty.width()),
        Form::Bool | Form::Unsigned | Form::Signed => {
            extend(&mut l.b, word, ty.width(), ty.is_signed())
        }
        _ => l.decline(),
    }
}

pub fn symbol<level l>(l: &mut Lowerer, symbol: Symbol, is_local: u8) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { WritesSymbol l.old l.new symbol is_local result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if is_local != 0 {
        l.b.push(marker(Kind::Barrier, 0, 0));
    }
    let index = l.b.name(symbol);
    l.b.push(Op {
        x: is_local,
        ..marker(Kind::Symbol, index, 0)
    })
}

pub fn binary<level l>(l: &mut Lowerer, operator: BinaryOp, first: Datum, second: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old first × DatumExists l.old second }
    ensures meaning { WritesBinary l.old l.new operator first second result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let BinaryOp::ThreeWay = operator {
        let value = order(l, first, second);
        return ORDERING.at(value);
    } else if !first.ty.is_scalar() {
        return WORD.at(l.decline());
    } else if matches!(operator, BinaryOp::Rem(_)) && first.ty.is_float() {
        let left = floats::remainder(l, first, second);
        return first.ty.at(left);
    }
    let value = on_two(l, operator, first, second);
    answer_type(condition(operator, false) < 16, first.ty).at(value)
}

const ORDERING: Type = Type {
    form: Form::Signed,
    size: 1,
};

fn order(l: &mut Lowerer, first: Datum, second: Datum) -> Value
    requires { IsBacked l.old × DatumExists l.old first × DatumExists l.old second }
    ensures meaning {
        Has l.old.b 0
        → IsReady l.old first × IsReady l.old second
        → Calculates l.old l.new result
            (IsBinaryAs l.old.b l.new.b result ordering_type BinaryOp.ThreeWay first second)
    }
    ensures fine {
        AreFine l.old.b
        → MayBeOperand l.old.b first × MayBeOperand l.old.b second
        → Makes l.old.b l.new.b false result
    }
    ensures supported {
        IsTrue l.new.is_supported
        → IsTrue l.old.is_supported
          × IsTrue (is_scalar first.ty.form)
          × IsTrue (is_scalar second.ty.form)
    }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !is_in_word(first.ty) {
        l.decline()
    } else if !is_in_word(second.ty) {
        l.decline()
    } else {
        composed::run(l, first.ty, composed::ordering(), first.at, second.at)
    }
}

#[inline(always)]
#[total]
fn is_in_word(ty: Type) -> bool
    ensures { result ≡ is_scalar ty.form && not (is_float ty.form) }
{
    ty.is_scalar() && !ty.is_float()
}

#[inline(always)]
#[total]
fn answer_type(is_test: bool, ty: Type) -> Type
    ensures { result ≡ answer_type is_test ty }
{
    if is_test {
        Type {
            form: Form::Bool,
            size: 1,
        }
    } else {
        ty
    }
}

#[inline(always)]
fn on_two(l: &mut Lowerer, operator: BinaryOp, first: Datum, second: Datum) -> Value
    requires given { IsTrue (is_scalar first.ty.form) }
    requires exist { IsBacked l.old × DatumExists l.old first × DatumExists l.old second }
    ensures meaning {
        Has l.old.b 0
        → IsReady l.old first × IsReady l.old second
        → Calculates l.old l.new result (IsBinary l.old.b l.new.b result operator first second)
    }
    ensures fine {
        AreFine l.old.b
        → MayBeOperand l.old.b first × MayBeOperand l.old.b second
        → Makes l.old.b l.new.b (is_float first.ty.form && not (is_comparison operator)) result
    }
    ensures supported {
        IsTrue l.new.is_supported
        → IsTrue l.old.is_supported
          × IsTrue (is_scalar first.ty.form)
          × IsTrue (is_scalar second.ty.form)
    }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (ty, left, right) = (first.ty, first.at, second.at);
    if !second.ty.is_scalar() {
        l.decline()
    } else if ty.is_float() != second.ty.is_float() {
        l.decline()
    } else if ty.is_float() {
        floats::binary(l, operator, ty.width(), left, right)
    } else if let Some(steps) = composed::program(operator, ty) {
        let turn = rotations::known_turn(&l.b, operator, ty, right);
        if turn > 0 {
            rotations::rotate(l, ty, left, turn)
        } else if rotations::turns_wide(operator, ty) {
            rotations::rotate_by(l, operator, ty, left, right)
        } else {
            composed::run(l, ty, steps, left, right)
        }
    } else {
        on_words(l, operator, ty, left, right)
    }
}

#[inline(always)]
fn on_words(l: &mut Lowerer, operator: BinaryOp, ty: Type, left: Value, right: Value) -> Value
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth ty }
    ensures meaning {
        Has l.old.b left × Has l.old.b right
        → Calculates l.old l.new result (OnWords l.old.b l.new.b result ty operator left right)
    }
    ensures fine {
        AreFine l.old.b
        → IsWordType ty × AreWords l.old.b left right
        → Makes l.old.b l.new.b false result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (is_signed, width) = (ty.is_signed(), span(ty));
    let b = &mut l.b;
    match operator {
        BinaryOp::Add(mode) => {
            let value = alu(b, ADD, width, left, right);
            in_mode(l, ty, mode, value)
        }
        BinaryOp::Sub(mode) => {
            let value = alu(b, SUB, width, left, right);
            in_mode(l, ty, mode, value)
        }
        BinaryOp::Mul(mode) => {
            let value = multiply(b, width, left, right);
            in_mode(l, ty, mode, value)
        }
        BinaryOp::Shl(Mode::Strict) => {
            let value = shift(b, SHL, width, left, right);
            in_mode(l, ty, Mode::Wrapping, value)
        }
        BinaryOp::Shr(Mode::Strict) => shift(b, right_shift(is_signed), width, left, right),
        BinaryOp::Div(Mode::Strict) => divide(b, division(is_signed, 0), width, left, right),
        BinaryOp::Rem(Mode::Strict) => divide(
            b,
            division(is_signed, REMAINDER),
            width,
            left,
            right,
        ),
        BinaryOp::BitAnd => alu(b, AND, width, left, right),
        BinaryOp::BitOr => alu(b, OR, width, left, right),
        BinaryOp::BitXor => alu(b, XOR, width, left, right),
        _ => {
            let condition = condition(operator, is_signed);
            if condition < 16 {
                compare(b, condition, ty.width().max(4), left, right)
            } else {
                l.decline()
            }
        }
    }
}

/// The width of the operations that compute it.
#[inline(always)]
#[total]
fn span(ty: Type) -> u8
    ensures { result ≡ span ty }
{
    if ty.size <= 4 && !ty.is_signed() {
        4
    } else {
        8
    }
}

#[inline(always)]
#[total]
fn right_shift(is_signed: bool) -> u8
    ensures { result ≡ cond is_signed 7 5 }
{
    if is_signed { SAR } else { SHR }
}

#[inline(always)]
#[total]
fn division(is_signed: bool, how: u8) -> u8
    requires { how < 255 }
    ensures { result ≡ how + cond is_signed 1 0 }
{
    how + is_signed as u8
}

/// It is 16 if the operator doesn't compare.
#[inline(always)]
#[total]
fn condition(operator: BinaryOp, is_signed: bool) -> u8
    ensures { result ≡ condition_of operator is_signed }
{
    match operator {
        BinaryOp::Eq => EQUAL,
        BinaryOp::Ne => NOT_EQUAL,
        BinaryOp::Lt => { if is_signed { LESS } else { BELOW } }
        BinaryOp::Ge => {
            if is_signed {
                GREATER_OR_EQUAL
            } else {
                ABOVE_OR_EQUAL
            }
        }
        BinaryOp::Gt => { if is_signed { GREATER } else { ABOVE } }
        BinaryOp::Le => {
            if is_signed {
                LESS_OR_EQUAL
            } else {
                BELOW_OR_EQUAL
            }
        }
        _ => 16,
    }
}

#[inline(always)]
fn in_mode(l: &mut Lowerer, ty: Type, mode: Mode, value: Value) -> Value
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { IsType ty }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (IsInMode l.old.b l.new.b result ty mode value)
    }
    ensures fine {
        AreFine l.old.b
        → IsWordType ty × IsSide l.old.b false value
        → Makes l.old.b l.new.b false result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match mode {
        Mode::Strict => value,
        Mode::Wrapping => from_word(l, ty, value),
        _ => l.decline(),
    }
}

pub fn unary<level l>(l: &mut Lowerer, operator: UnaryOp, ty: Type, value: Value) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b value × (is_scalar ty.form ≡ true) × IsType ty }
    ensures meaning { WritesUnary l.old l.new operator ty value result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let value = on_one(l, operator, ty, value);
    answer_type(is_test(operator), ty).at(value)
}

#[inline(always)]
#[total]
fn is_test(operator: UnaryOp) -> bool
    ensures { result ≡ is_test operator }
{
    matches!(operator, UnaryOp::IsNan)
}

#[inline(always)]
fn on_one(l: &mut Lowerer, operator: UnaryOp, ty: Type, value: Value) -> Value
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { HasWidth ty }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (IsUnary l.old.b l.new.b result operator ty value)
    }
    ensures fine {
        AreFine l.old.b
        → IsOperand l.old.b ty value
        → Makes l.old.b l.new.b (is_float ty.form && not (is_test operator)) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if ty.is_float() {
        return floats::unary(l, operator, ty.width(), value);
    }
    match operator {
        UnaryOp::Neg => {
            let zero = fold::constant(&mut l.b, 0);
            alu(&mut l.b, SUB, 8, zero, value)
        }
        UnaryOp::Not if is_bool(ty) => {
            let zero = fold::constant(&mut l.b, 0);
            compare(&mut l.b, EQUAL, 4, value, zero)
        }
        UnaryOp::Not => {
            let bits = fold::constant(&mut l.b, all_bits(ty));
            alu(&mut l.b, XOR, 8, value, bits)
        }
        UnaryOp::Abs(mode) if ty.is_signed() => {
            composed::run(l, ty, composed::absolute(mode), value, value)
        }
        UnaryOp::SwapBytes => composed::run(l, ty, composed::swapping_bytes(), value, value),
        UnaryOp::ReverseBits => composed::run(l, ty, composed::reversing_bits(), value, value),
        UnaryOp::CountOnes => counts::ones(&mut l.b, ty.width(), value),
        UnaryOp::LeadingZeros => counts::leading_zeros(&mut l.b, ty.width(), value),
        UnaryOp::TrailingZeros => counts::trailing_zeros(&mut l.b, ty.width(), value),
        _ => l.decline(),
    }
}

#[inline(always)]
#[total]
fn is_bool(ty: Type) -> bool
    ensures { result ≡ is_bool ty.form }
{
    matches!(ty.form, Form::Bool)
}

#[inline(always)]
#[total]
fn all_bits(ty: Type) -> u64
    requires { HasWidth ty }
    ensures { result ≡ all_bits ty }
{
    if ty.is_signed() {
        u64::MAX
    } else {
        mask(ty.width())
    }
}

/// For a cast that is exact or rounds.
pub fn convert<level l>(l: &mut Lowerer, from: Type, to: Type, value: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { IsType from × IsType to }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (Converts l.old.b l.new.b result from to value)
    }
    ensures fine {
        AreFine l.old.b
        → IsOperand l.old.b from value × IsType to
        → Makes l.old.b l.new.b (is_float to.form) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures lowers { WritesConversion l.old l.new from to value result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let b = &mut l.b;
    match (from.is_float(), to.is_float()) {
        (true, true) if from.size != to.size => floats::other_format(b, from.width(), value),
        (false, true) if is_large(from) => floats::large_to_float(b, to.width(), value),
        (false, true) => floats::signed_to_float(b, to.width(), value),
        (true, false) if is_large(to) => floats::float_to_large(b, from.width(), value),
        (true, false) => floats::float_to_signed(b, from.width(), value),
        _ => value,
    }
}

#[inline(always)]
#[total]
fn is_large(ty: Type) -> bool
    ensures { result ≡ is_large ty }
{
    matches!(ty.form, Form::Unsigned) && ty.size == 8
}

#[inline]
pub fn truncate<level l>(l: &mut Lowerer, from: Type, to: Type, value: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { IsType from × IsType to }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (Truncates l.old.b l.new.b result from to value)
    }
    ensures fine {
        AreFine l.old.b
        → IsOperand l.old.b from value × IsType to
        → Makes l.old.b l.new.b (is_float to.form) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures lowers { WritesTruncation l.old l.new from to value result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let word = convert(l, from, to, value);
    from_word(l, to, word)
}

/// To an integer, as near as it has one.
pub fn saturate<level l>(l: &mut Lowerer, from: Type, to: Type, value: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { IsType from × IsType to }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (Saturates l.old.b l.new.b result from to value)
    }
    ensures fine {
        AreFine l.old.b
        → IsOperand l.old.b from value × IsType to
        → Makes l.old.b l.new.b (is_float to.form) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures lowers { WritesSaturation l.old l.new from to value result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !is_in_word(to) {
        l.decline()
    } else if from.is_float() {
        let word = clamping::of_float(&mut l.b, from.width(), to, value);
        from_word(l, to, word)
    } else {
        clamping::of_integer(&mut l.b, from, to, value)
    }
}

/// Between a float and its bits.
#[inline]
pub fn reinterpret<level l>(l: &mut Lowerer, from: Type, to: Type, value: Value) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { IsType from × IsType to }
    ensures meaning {
        Has l.old.b value
        → Calculates l.old l.new result (Reinterprets l.old.b l.new.b result from to value)
    }
    ensures fine {
        AreFine l.old.b
        → IsOperand l.old.b from value × IsType to
        → Makes l.old.b l.new.b (is_float to.form) result
    }
    ensures supported { IsTrue l.new.is_supported → IsTrue l.old.is_supported }
    ensures lowers { WritesBitCast l.old l.new from to value result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if from.is_float() {
        let word = to_word(&mut l.b, value, from.width());
        from_word(l, to, word)
    } else {
        from_word(l, to, value)
    }
}
