// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns values and operands into a call's arguments.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost {
  from Rattle.to_mid.specs.Internal.Calls use
    HandsFloat, HandsOver, IsListed, KeepsLowHalf, in_words, passing_for
};
ghost {
  from Rattle.to_mid.specs.Internal.Calls.Invoking use
    AddsPointer, AllSuit, IsPassedTo, IsReturnedBy, PassesClosed, PassesFirst, PassesOperand, Suits,
    SuitsOperand
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, HasAnyWord, HasRegister, HasValue, HasWords, IsSet as IsSet_, Knows, Makes,
    MakesRegister, Stays, greatest, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized, IsSized };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { from Rattle.x64_refinement.specs.Convention use by_address, in_float, in_two_words };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::builder::{Builder, Word, word};
use crate::call::arguments::Arguments;
use crate::call::convention;
use crate::call::convention::DESCRIPTOR;
use crate::function::Lowering;
use crate::place::address;
use crate::value;
use crate::value::Value;
use ids::Class;
use machine::Width;
use mid::{Inst, LaneOp, Reg, VectorOp};
use mir::{List, Local, Operand};
use o3_graph::Target;
use x64_backend::Passing;

pub(crate) fn plain_arguments(words: &[Word]) -> Arguments
    ensures lists { IsListed result.slots result.locations (in_words words.now) }
    ensures words { result.words ≡ words.now }
{
    let mut arguments = Arguments::new();
    for &each in words {
        arguments.add(Class::Int, each);
    }
    arguments
}

pub(crate) fn pass_value(
    out: &mut Builder,
    arguments: &mut Arguments,
    passing: Passing,
    value: Value,
)
    requires { HasValue out.old value × HasWords out.old arguments.old.words }
    ensures value {
        HandsOver out.old out.new arguments.old arguments.new (passing_from passing) value
    }
    ensures exists { Grows out.old out.new × HasWords out.new arguments.new.words }
{
    match passing {
        Passing::Nothing => {}
        Passing::Word => pass_word(out, arguments, Class::Int, value),
        Passing::Float => pass_float(out, arguments, value),
        Passing::TwoWords => pass_two_words(out, arguments, value),
        Passing::ManyWords(_) => pass_word(out, arguments, Class::Int, value),
        Passing::Address => pass_address(out, arguments, value),
    }
}

fn pass_word(out: &mut Builder, arguments: &mut Arguments, class: Class, value: Value)
    requires { HasValue out.old value × HasWords out.old arguments.old.words }
    ensures value {
        HandsOver out.old out.new arguments.old arguments.new (passing_for class) value
    }
    ensures exists { Grows out.old out.new × HasWords out.new arguments.new.words }
{
    let word = value::read(out, value, class);
    arguments.add(class, word);
}

fn pass_float(out: &mut Builder, arguments: &mut Arguments, value: Value)
    requires { HasValue out.old value × HasWords out.old arguments.old.words }
    ensures value { HandsOver out.old out.new arguments.old arguments.new in_float value }
    ensures exists { Grows out.old out.new × HasWords out.new arguments.new.words }
{
    let sent = float_word(out, value);
    arguments.add(Class::Float, sent);
}

/// The word that passes or returns a float.
pub(crate) fn float_word(out: &mut Builder, value: Value) -> Word
    requires { HasValue out.old value }
    ensures value { HandsFloat out.old out.new value result }
    ensures exists { Makes out.old out.new result }
{
    let read = value::read(out, value, Class::Float);
    if value.size != 4 {
        return read;
    }
    let low = out.register(Class::Float, read);
    word(under_any(out, low))
}

/// The low half of the register, under a half that may hold anything. Its reader takes no more of a
/// float of four bytes, so `simplify` need not clear what lies above it.
fn under_any(out: &mut Builder, low: Reg) -> Reg
    requires { HasRegister out.old low }
    ensures value { KeepsLowHalf out.old out.new low result }
    ensures exists { MakesRegister out.old out.new result }
{
    let any = out.fresh(Class::Float);
    out.push(Inst::Havoc { dst: any });
    let dst = out.fresh(Class::Float);
    out.push(Inst::Lanes {
        op: LaneOp::Vector {
            op: VectorOp::ZipLow,
        },
        w: Width::W32,
        dst,
        lhs: word(low),
        rhs: word(any),
    });
    dst
}

fn pass_two_words(out: &mut Builder, arguments: &mut Arguments, value: Value)
    requires { HasValue out.old value × HasWords out.old arguments.old.words }
    ensures value { HandsOver out.old out.new arguments.old arguments.new in_two_words value }
    ensures exists { Grows out.old out.new × HasWords out.new arguments.new.words }
{
    let both = value::read_long(out, value);
    arguments.add(Class::Int, both.low);
    arguments.add(Class::Int, both.high);
}

fn pass_address(out: &mut Builder, arguments: &mut Arguments, value: Value)
    requires { HasValue out.old value × HasWords out.old arguments.old.words }
    ensures value { HandsOver out.old out.new arguments.old arguments.new by_address value }
    ensures exists { Grows out.old out.new × HasWords out.new arguments.new.words }
{
    let address = value::spill(out, value);
    let pointer = address::pointer(out, address);
    arguments.add(Class::Int, pointer);
}

pub(crate) fn passing_to(pass: &Lowering<'_>, target: Target, operand: Operand) -> Passing
    requires { IsSet_ pass.now × Knows pass.now (named_by operand) × IsSized pass.now operand }
    ensures { IsPassedTo pass.now target operand (passing_from result) }
{
    let shape = pass.shape_of(operand);
    match target {
        Target::Descriptor => convention::indirect(pass, shape),
        _ => convention::direct(pass, shape),
    }
}

pub(crate) fn returning_from(pass: &Lowering<'_>, target: Target, local: Local) -> Passing
    requires { IsSet_ pass.now × Knows pass.now (suc local) × IsSized pass.now (Operand.Copy local) }
    ensures { IsReturnedBy pass.now target local (passing_from result) }
{
    let shape = pass.shape_of(Operand::Copy(local));
    match target {
        Target::Descriptor => convention::by_size(pass, shape),
        _ => convention::direct_result(pass, shape),
    }
}

pub(crate) fn suits(passing: Passing, size: u64) -> bool
    ensures { IsTrue result → Suits (passing_from passing) size }
{
    match passing {
        Passing::Word | Passing::Float | Passing::ManyWords(_) => size <= 8,
        Passing::TwoWords => size <= 16,
        Passing::Nothing | Passing::Address => true,
    }
}

pub(crate) fn pass_operand<level l>(
    pass: &mut Lowering<'_>,
    arguments: &mut Arguments,
    passing: Passing,
    operand: Operand,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HasWords pass.old.out arguments.old.words
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    requires suits { SuitsOperand pass.old (passing_from passing) operand }
    ensures value {
        PassesOperand pass.old pass.new arguments.old arguments.new (passing_from passing) operand
    }
    ensures exists { Stays pass.old pass.new × HasWords pass.new.out arguments.new.words }
{
    let value = pass.value(operand);
    pass_value(&mut pass.out, arguments, passing, value);
}

/// The caller's own types say how values are passed.
pub(crate) fn pass_closed<level l>(
    pass: &mut Lowering<'_>,
    target: Target,
    mut operands: List<'_, Operand>,
) -> Arguments
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old × Knows pass.old (greatest named_by operands) × AreSized pass.old operands
    }
    ensures value { PassesClosed pass.old pass.new target operands result }
    ensures exists { Stays pass.old pass.new × HasWords pass.new.out result.words }
{
    let mut arguments = Arguments::new();
    while let Some(operand) = operands.next() {
        let passing = passing_to(pass, target, operand);
        pass_operand(pass, &mut arguments, passing, operand);
    }
    arguments
}

/// A generic callee's signature says how a value travels, whatever the caller's type for it is.
pub(crate) fn are_enough(
    pass: &Lowering<'_>,
    parameters: &[Passing],
    operands: List<'_, Operand>,
) -> bool
    requires { Knows pass.now (greatest named_by operands) }
    ensures count { IsTrue result → length parameters.now ≤ length operands }
    ensures suit {
        IsTrue result → AllSuit pass.now (map passing_from parameters.now) operands
    }
{
    parameters.len() <= operands.len() && all_suit(pass, parameters, operands)
}

fn all_suit(pass: &Lowering<'_>, parameters: &[Passing], mut operands: List<'_, Operand>) -> bool
    requires exist { Knows pass.now (greatest named_by operands) }
    requires given { length parameters.now ≤ length operands }
    ensures { IsTrue result → AllSuit pass.now (map passing_from parameters.now) operands }
{
    for &passing in parameters {
        let Some(operand) = operands.next() else {
            unreachable!()
        };
        if !suits_operand(pass, passing, operand) {
            return false;
        }
    }
    true
}

fn suits_operand(pass: &Lowering<'_>, passing: Passing, operand: Operand) -> bool
    requires { Knows pass.now (named_by operand) }
    ensures { IsTrue result → SuitsOperand pass.now (passing_from passing) operand }
{
    match pass.layouts.shape(pass.type_of(operand)) {
        Some(shape) => suits(passing, pass.layouts.layout(shape).size()),
        None => true,
    }
}

pub(crate) fn pass_declared<level l>(
    pass: &mut Lowering<'_>,
    parameters: &[Passing],
    mut operands: List<'_, Operand>,
) -> Arguments
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old × Knows pass.old (greatest named_by operands) × AreSized pass.old operands
    }
    requires given { length parameters.now ≤ length operands }
    requires suit { AllSuit pass.old (map passing_from parameters.now) operands }
    ensures value {
        PassesFirst pass.old pass.new (map passing_from parameters.now) operands result
    }
    ensures exists { Stays pass.old pass.new × HasWords pass.new.out result.words }
{
    let mut arguments = Arguments::new();
    for &passing in parameters {
        let Some(operand) = operands.next() else {
            unreachable!()
        };
        pass_operand(pass, &mut arguments, passing, operand);
    }
    arguments
}

pub(crate) fn add_pointer(arguments: &mut Arguments, through: Option<Word>)
    ensures value { AddsPointer arguments.old arguments.new through }
    ensures exists {
        (out : _)
        → HasAnyWord out through × HasWords out arguments.old.words
        → HasWords out arguments.new.words
    }
{
    if let Some(pointer) = through {
        arguments.add_at(DESCRIPTOR, pointer);
    }
}
