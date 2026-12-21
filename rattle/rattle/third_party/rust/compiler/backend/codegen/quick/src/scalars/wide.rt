//===-- TargetLowering.cpp - Implement the TargetLowering class -----------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The operators on integers that have two results.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    ArgumentsExist, DatumExists, IsBacked, SpendsExisting, ValuesExist
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Wide use
    FindsTwo, IsFirstSign, IsOfFirst, IsPair, TakesWords, WritesPair, by_type, first_type,
    if_unsigned, program_for, second_type
};
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLemmas.Options use IfSome };

use super::steps::Step::{Again, Apply, Bits, Number, Test, Wrap};
use super::steps::{Step, run};
use super::{answer_type, is_in_word, long};
use crate::data::{Datum, EMPTY, Form, Lowerer, Type, WORD, parts};
use flat_ir::*;
use layout::{Layouts, Shape, ShapeId};
use mid::BinOp::{Add, Mul, MulHigh, MulHighSigned, Sar, Shr, Sub};
use mir::WideOp;

/// For at most 32 bits, the exact result fits in a word.
const NARROW_SUM: [Step; 3] = [Apply(Add, 0, 1), Wrap(2), Test(NOT_EQUAL, 2, 3)];

const NARROW_DIFFERENCE: [Step; 3] = [Apply(Sub, 0, 1), Wrap(2), Test(NOT_EQUAL, 2, 3)];

const UNSIGNED_SUM: [Step; 2] = [Apply(Add, 0, 1), Test(BELOW, 2, 0)];

const UNSIGNED_DIFFERENCE: [Step; 2] = [Apply(Sub, 0, 1), Test(BELOW, 0, 1)];

/// The sum fits if it is less than the first operand just when the second is negative.
const SIGNED_SUM: [Step; 6] = [
    Apply(Add, 0, 1),
    Test(LESS, 2, 0),
    Number(0),
    Test(LESS, 1, 4),
    Again(2),
    Test(NOT_EQUAL, 3, 5),
];

const SIGNED_DIFFERENCE: [Step; 6] = [
    Apply(Sub, 0, 1),
    Test(LESS, 0, 2),
    Number(0),
    Test(LESS, 1, 4),
    Again(2),
    Test(NOT_EQUAL, 3, 5),
];

/// At most one of the two steps carries.
const CARRYING_SUM: [Step; 6] = [
    Apply(Add, 0, 1),
    Test(BELOW, 3, 0),
    Apply(Add, 3, 2),
    Test(BELOW, 5, 3),
    Again(5),
    Apply(Add, 4, 6),
];

const BORROWING_DIFFERENCE: [Step; 6] = [
    Apply(Sub, 0, 1),
    Test(BELOW, 0, 1),
    Apply(Sub, 3, 2),
    Test(BELOW, 3, 2),
    Again(5),
    Apply(Add, 4, 6),
];

const NARROW_HALVES: [Step; 6] = [
    Apply(Mul, 0, 1),
    Apply(Add, 4, 2),
    Apply(Add, 5, 3),
    Bits,
    Wrap(6),
    Apply(Shr, 6, 7),
];

/// Each sum may carry into the high word.
const WHOLE_HALVES: [Step; 9] = [
    Apply(MulHigh, 0, 1),
    Apply(Mul, 0, 1),
    Apply(Add, 5, 2),
    Test(BELOW, 6, 2),
    Apply(Add, 6, 3),
    Test(BELOW, 8, 3),
    Apply(Add, 4, 7),
    Again(8),
    Apply(Add, 10, 9),
];

const NARROW_PRODUCT: [Step; 3] = [Apply(Mul, 0, 1), Wrap(2), Test(NOT_EQUAL, 2, 3)];

const UNSIGNED_PRODUCT: [Step; 4] = [
    Apply(MulHigh, 0, 1),
    Number(0),
    Apply(Mul, 0, 1),
    Test(NOT_EQUAL, 2, 3),
];

/// The product fits if its high word only repeats the sign of the low one.
const SIGNED_PRODUCT: [Step; 6] = [
    Apply(MulHighSigned, 0, 1),
    Apply(Mul, 0, 1),
    Number(63),
    Apply(Sar, 3, 4),
    Again(3),
    Test(NOT_EQUAL, 2, 5),
];

/// Where the fields are in a struct that has two, and no tag.
pub fn places(shape: &Shape) -> Option<(u32, u32)>
    ensures { IfSome result (IsPair shape.now) }
{
    if shape.tag().size() != 0 {
        return None;
    }
    Some((low(shape.offset(0, 0)?), low(shape.offset(0, 1)?)))
}

/// Whether the first field is signed, if it is an integer of 128 bits.
pub fn first_sign(layouts: &Layouts<'_>, shape: ShapeId) -> Option<bool>
    requires { IsCurrent layouts.now shape }
    ensures { IfSome result (IsFirstSign layouts.now shape) }
{
    match layouts.kind(layouts.field(shape, 0, 0)?) {
        layout::Kind::Scalar(ty) => long::sign_of(ty),
        _ => None,
    }
}

/// Takes the `arguments`, and puts the results at these offsets. The first has this sign, if it
/// has 128 bits.
pub fn pair<level l>(
    l: &mut Lowerer,
    operator: WideOp,
    ty: Type,
    places: (u32, u32),
    sign: Option<bool>,
) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old × IsType ty }
    ensures meaning { WritesPair l.old l.new operator ty places sign result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (first, second) = results(l, operator, sign);
    l.is_supported &= ty.form == Form::Words;
    if !l.is_supported {
        return EMPTY.at(NONE);
    }
    parts::add_field(l, places.0, first);
    parts::add_field(l, places.1, second);
    parts::construct(l, ty, ANY)
}

fn results<level l>(l: &mut Lowerer, operator: WideOp, sign: Option<bool>) -> (Datum, Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ArgumentsExist l.old }
    ensures meaning { FindsTwo l.old l.new operator sign result.0 result.1 }
    ensures exists {
        SpendsExisting l.old l.new × DatumExists l.new result.0 × DatumExists l.new result.1
    }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(is_signed) = sign {
        return long::overflowing(l, operator, is_signed);
    }
    let ty = operand_type(l);
    let words = words(l);
    match program(operator, ty, words.len()) {
        Some(steps) if l.is_supported => {
            let (first, second) = run(&mut l.b, ty, steps, &words);
            (
                first_type(operator, ty).at(first),
                second_type(operator, ty).at(second),
            )
        }
        _ => {
            let nothing = WORD.at(l.decline());
            (nothing, nothing)
        }
    }
}

fn operand_type(l: &Lowerer) -> Type
    requires { ArgumentsExist l.now }
    ensures { IsType result × IsOfFirst l.now result }
{
    if l.arguments.len() == 0 {
        EMPTY
    } else {
        l.arguments.item(0).0.ty
    }
}

/// Takes the `arguments`, which have to be words.
fn words(l: &mut Lowerer) -> Vec<Value>
    requires { IsBacked l.old × ArgumentsExist l.old }
    ensures meaning { TakesWords l.old l.new result }
    ensures exists { SpendsExisting l.old l.new × ValuesExist l.new result }
{
    let mut words = Vec::with_capacity(4);
    for index in 0..l.arguments.len() {
        let operand = l.arguments.item(index).0;
        if !is_in_word(operand.ty) {
            l.is_supported = false;
            break;
        }
        words.push(operand.at);
    }
    l.arguments.clear();
    words
}

#[total]
fn program(operator: WideOp, ty: Type, count: usize) -> Option<&'static [Step]>
    ensures { option_copied result ≡ program_for operator ty count }
{
    match (operator, count) {
        (WideOp::OverflowingAdd, 2) => by_type(ty, &NARROW_SUM, &UNSIGNED_SUM, &SIGNED_SUM),
        (WideOp::OverflowingSub, 2) => by_type(
            ty,
            &NARROW_DIFFERENCE,
            &UNSIGNED_DIFFERENCE,
            &SIGNED_DIFFERENCE,
        ),
        (WideOp::OverflowingMul, 2) => {
            by_type(ty, &NARROW_PRODUCT, &UNSIGNED_PRODUCT, &SIGNED_PRODUCT)
        }
        (WideOp::OverflowingAdd, 3) if ty.size == 8 => if_unsigned(ty, &CARRYING_SUM),
        (WideOp::OverflowingSub, 3) if ty.size == 8 => if_unsigned(ty, &BORROWING_DIFFERENCE),
        (WideOp::WideningMul, 4) if ty.size <= 4 => if_unsigned(ty, &NARROW_HALVES),
        (WideOp::WideningMul, 4) => if_unsigned(ty, &WHOLE_HALVES),
        _ => None,
    }
}

#[total]
fn by_type(
    ty: Type,
    narrow: &'static [Step],
    unsigned: &'static [Step],
    signed: &'static [Step],
) -> Option<&'static [Step]>
    ensures { option_copied result ≡ by_type ty.form ty.size narrow.now unsigned.now signed.now }
{
    match ty.form {
        Form::Unsigned => Some(if ty.size <= 4 { narrow } else { unsigned }),
        Form::Signed => Some(if ty.size <= 4 { narrow } else { signed }),
        _ => None,
    }
}

#[total]
fn if_unsigned(ty: Type, steps: &'static [Step]) -> Option<&'static [Step]>
    ensures { option_copied result ≡ if_unsigned ty.form steps.now }
{
    match ty.form {
        Form::Unsigned => Some(steps),
        _ => None,
    }
}

#[total]
fn first_type(operator: WideOp, ty: Type) -> Type
    ensures { result ≡ first_type operator ty }
{
    match operator {
        WideOp::WideningMul | WideOp::WideningCarrylessMul => Type {
            form: Form::Unsigned,
            size: ty.size,
        },
        _ => ty,
    }
}

#[total]
fn second_type(operator: WideOp, ty: Type) -> Type
    ensures { result ≡ second_type operator ty }
{
    match operator {
        WideOp::WideningMul | WideOp::WideningCarrylessMul => ty,
        _ => answer_type(true, ty),
    }
}
