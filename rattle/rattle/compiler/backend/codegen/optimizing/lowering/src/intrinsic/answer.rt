// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operands as words, and a word as the result.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from Rattle.o3_words.types use Int };
ghost {
  from Rattle.to_mid.specs.Internal.Builtins.Intrinsics use
    AreWordOperands, IsApartFrom, IsInteger, IsWordOperand, SetsAnswer
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, HasRegister, HasValue, IsSet as IsSet_, Knows, Stays, greatest, named_by, needed_by
};
ghost { from Rattle.to_mid.specs.Internal.Moves use IsInPieces, is_part_of };
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized, IsSized };
ghost { from Rattle.to_mid.specs.Internal.Slots use word_for };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::builder::{Builder, Word};
use crate::function::{Lowering, is_general, is_unit, word_for};
use crate::scalar::{Int, Scalar};
use crate::value::{Source, Value};
use crate::{Declined, value};
use layout::Kind;
use mid::Reg;
use mir::{List, Local, Operand, Ty};

/// The scalar type that it has, if a general register holds it.
fn word_type(pass: &Lowering<'_>, operand: Operand) -> Option<Ty>
    requires { IsSet_ pass.now × Knows pass.now (named_by operand) × IsSized pass.now operand }
    ensures {
        (own : Ty) → result ≡ Some own → (it : IsWordOperand pass.now operand) × (it.own ≡ own)
    }
{
    let Kind::Scalar(own) = pass.layouts.kind(pass.shape_of(operand)) else {
        return None;
    };
    if is_general(own) & !is_unit(own) {
        return Some(own);
    }
    None
}

pub(crate) fn are_words(pass: &Lowering<'_>, mut operands: List<'_, Operand>) -> bool
    requires {
        IsSet_ pass.now × Knows pass.now (greatest named_by operands) × AreSized pass.now operands
    }
    ensures { IsTrue result → AreWordOperands pass.now operands }
{
    while let Some(operand) = operands.next() {
        if word_type(pass, operand).is_none() {
            return false;
        }
    }
    true
}

/// Its type, if it is an integer of up to 64 bits.
pub(crate) fn integer_type(pass: &Lowering<'_>, operand: Operand) -> Option<Int>
    requires { IsSet_ pass.now × Knows pass.now (named_by operand) × IsSized pass.now operand }
    ensures { (int : Int) → result ≡ Some int → IsInteger pass.now operand int }
{
    let Some(own) = word_type(pass, operand) else {
        return None;
    };
    match Scalar::of(own) {
        Some(Scalar::Int(int)) => Some(int),
        _ => None,
    }
}

pub(crate) fn words_of(mut operands: List<'_, Operand>) -> Vec<Word>
    ensures value { result ≡ map word_for operands }
    ensures exists { greatest needed_by result ≡ greatest named_by operands }
{
    let mut words = Vec::new();
    while let Some(operand) = operands.next() {
        words.push(word_for(operand));
    }
    words
}

/// Takes as many of the word's bytes as the local has.
pub(crate) fn set<level l>(pass: &mut Lowering<'_>, local: Local, answer: Word)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Has pass.old.out answer × Knows pass.old (suc local) }
    ensures value { SetsAnswer pass.old pass.new local answer }
    ensures exists { Stays pass.old pass.new }
{
    let home = pass.home(local);
    if home.size > 8 {
        pass.out.decline(Declined::Operator);
        return;
    }

    let value = value::from_words(&mut pass.out, &[answer], home.size);
    if !is_apart(&pass.out, home, value) {
        pass.out.decline(Declined::Operator);
        return;
    }
    pass.set(local, value);
}

/// Only MIR that faults has a result in one of the words that hold the local's old value.
fn is_apart(out: &Builder, home: Value, value: Value) -> bool
    requires exist { HasValue out.now home × HasValue out.now value }
    requires given { IsInPieces home.size value }
    ensures { IsTrue result → IsApartFrom out.now home value }
{
    let Source::Pieces(run) = value.source else {
        unreachable!()
    };
    for index in 0..run.len {
        if !is_unused(out, home, value::piece(out, run, index).reg) {
            return false;
        }
    }
    true
}

fn is_unused(out: &Builder, home: Value, register: Reg) -> bool
    requires { HasValue out.now home × HasRegister out.now register }
    ensures { IsTrue result → is_part_of home out.now.pieces register.id ≡ false }
{
    let Source::Pieces(run) = home.source else {
        return true;
    };
    for index in 0..run.len {
        if value::piece(out, run, index).reg.id == register.id {
            return false;
        }
    }
    true
}
