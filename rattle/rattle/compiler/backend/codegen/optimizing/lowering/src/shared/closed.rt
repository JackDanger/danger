// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether code that knows only the compiler's layouts may read these operands.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost {
  from Rattle.mir.specs.Meaning use
    function_ref_of, generic_arg_of, intrinsic_of, operand_of, place_of, rvalue_of
};
ghost {
  from Rattle.o3_tracking.specs.Admitting use
    IsUninitTerm, argument_is_closed, flag_is_closed, inputs_are_closed, is_closed, name_is_closed,
    place_is_closed, reads_are_closed, rvalue_is_closed, words_are_closed
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasFrame, Knows, greatest, named_by, named_by_argument, named_by_callee, named_by_leaf,
    named_by_place, named_by_rvalue, named_by_step
};
ghost {
  from Rattle.to_mid.specs.Internal.Shaped use AreSized, IsSized, NamesSized, ReadsSized, is_direct
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Closing use
    Closes, ClosesWhole, is_uninit_in, step_is_closed
};
ghost { from RattleLanguage.Options use all };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use super::{Shared, leaves, spots};
use crate::Declined;
use crate::function::{Lowering, inputs};
use mir::{
    FunctionRef, GenericArg, Generics, Intrinsic, List, Local, Operand, Place, Projection, Rvalue,
    Statement, Term, TermIndex,
};

pub(super) fn operand<level l>(pass: &Lowering<'_>, shared: &Shared, operand: Operand) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by operand) }
    ensures value {
        Closes pass.now shared.now result λ is_open. is_closed is_open (operand_of operand)
    }
    ensures sized { IsTrue result → IsSized pass.now operand }
{
    if shared.is_generic {
        return leaves::is_closed(pass, shared, operand);
    }
    match operand {
        Operand::Copy(local) => spots::is_kept(pass, local),
        _ => leaves::is_closed(pass, shared, operand),
    }
}

fn target<level l>(pass: &Lowering<'_>, shared: &Shared, local: Local) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (suc local) }
    ensures { ClosesWhole pass.now shared.now result (Mir.return (Mir.copy local)) }
{
    !shared.is_generic || leaves::is_closed(pass, shared, Operand::Copy(local))
}

pub(super) fn operands<level l>(
    pass: &Lowering<'_>,
    shared: &Shared,
    mut operands: List<'_, Operand>,
) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (greatest named_by operands) }
    ensures value {
        Closes pass.now shared.now result
          λ is_open. all (is_closed is_open) (map operand_of operands)
    }
    ensures sized { IsTrue result → AreSized pass.now operands }
{
    while let Some(next) = operands.next() {
        if !operand(pass, shared, next) {
            return false;
        }
    }
    true
}

fn step<level l>(pass: &Lowering<'_>, shared: &Shared, step: Projection) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_step step) }
    ensures { Closes pass.now shared.now result λ is_open. step_is_closed is_open step }
{
    match step {
        Projection::Element(count) | Projection::Further(count) => operand(pass, shared, count),
        _ => true,
    }
}

fn steps<level l>(pass: &Lowering<'_>, shared: &Shared, mut steps: List<'_, Projection>) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (greatest named_by_step steps) }
    ensures {
        Closes pass.now shared.now result λ is_open. all (step_is_closed is_open) steps
    }
{
    while let Some(next) = steps.next() {
        if !step(pass, shared, next) {
            return false;
        }
    }
    true
}

/// Its pointer and its indices.
pub(super) fn place<level l>(pass: &Lowering<'_>, shared: &Shared, place: &Place<'_>) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_place place.now) }
    ensures {
        Closes pass.now shared.now result λ is_open. place_is_closed is_open (place_of place.now)
    }
{
    operand(pass, shared, place.pointer) & steps(pass, shared, place.projections.clone())
}

pub(super) fn argument<level l>(pass: &Lowering<'_>, shared: &Shared, argument: GenericArg) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_argument argument) }
    ensures {
        Closes pass.now shared.now result
          λ is_open. argument_is_closed is_open (generic_arg_of argument)
    }
{
    match argument {
        GenericArg::Known(_) => true,
        GenericArg::FromTable(pointer) | GenericArg::TablePart(pointer, _) => {
            operand(pass, shared, pointer)
        }
    }
}

fn arguments<level l>(
    pass: &Lowering<'_>,
    shared: &Shared,
    mut arguments: List<'_, GenericArg>,
) -> bool
where
    l >= 1,
    logic l
    requires {
        HasFrame pass.now shared.now × Knows pass.now (greatest named_by_argument arguments)
    }
    ensures {
        Closes pass.now shared.now result
          λ is_open. all (argument_is_closed is_open) (map generic_arg_of arguments)
    }
{
    while let Some(next) = arguments.next() {
        if !argument(pass, shared, next) {
            return false;
        }
    }
    true
}

pub(super) fn name<level l>(pass: &Lowering<'_>, shared: &Shared, name: &FunctionRef<'_>) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_callee name.now) }
    ensures {
        Closes pass.now shared.now result
          λ is_open. name_is_closed is_open (function_ref_of name.now)
    }
{
    match name {
        FunctionRef::Function(_, given) => arguments(pass, shared, given.clone()),
        FunctionRef::Method(witness, _, _, given) => argument(pass, shared, *witness)
            & arguments(pass, shared, given.clone()),
        FunctionRef::Indirect(pointer) | FunctionRef::IndirectC(pointer) => operand(
            pass, shared, *pointer,
        ),
    }
}

pub(super) fn rvalue<level l>(pass: &Lowering<'_>, shared: &Shared, rvalue: &Rvalue<'_>) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_rvalue rvalue.now) }
    ensures value {
        Closes pass.now shared.now result λ is_open. rvalue_is_closed is_open (rvalue_of rvalue.now)
    }
    ensures sized { IsTrue result → ReadsSized pass.now rvalue.now }
{
    match rvalue {
        Rvalue::Operand(source)
        | Rvalue::Unary(_, _, source)
        | Rvalue::Cast(_, _, source)
        | Rvalue::TruncatingCast(_, _, source)
        | Rvalue::SaturatingCast(_, _, source)
        | Rvalue::BitCast(_, _, source)
        | Rvalue::RoundingCast(_, _, _, source)
        | Rvalue::ChooseBits(_, source)
        | Rvalue::Extract(source, _, _)
        | Rvalue::VariantOf(source) => operand(pass, shared, *source),
        Rvalue::Binary(_, _, left, right) => {
            operand(pass, shared, *left) & operand(pass, shared, *right)
        }
        Rvalue::MulAdd(_, _, first, second, third) => {
            operand(pass, shared, *first)
                & operand(pass, shared, *second)
                & operand(pass, shared, *third)
        }
        Rvalue::Construct(_, _, sources) | Rvalue::Intrinsic(_, sources) => {
            operands(pass, shared, sources.clone())
        }
        Rvalue::Load(at) | Rvalue::AddressOf(at) | Rvalue::VariantAt(at) => place(pass, shared, at),
        Rvalue::SizeFrom(given) | Rvalue::AlignFrom(given) => argument(pass, shared, *given),
        Rvalue::IsSame(left, right) => {
            argument(pass, shared, *left) & argument(pass, shared, *right)
        }
        Rvalue::FunctionPointer(function) => name(pass, shared, function),
        _ => true,
    }
}

/// False for a statement that has a body.
pub(super) fn statement<level l>(
    pass: &Lowering<'_>,
    shared: &Shared,
    statement: &Statement<'_>,
) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_leaf statement.now) }
    ensures value {
        Closes pass.now shared.now result
          λ is_open. reads_are_closed is_open (statement_of statement.now)
    }
    ensures whole { ClosesWhole pass.now shared.now result (statement_of statement.now) }
    ensures sized { IsTrue result → NamesSized pass.now statement.now }
    ensures kind { IsTrue result → is_direct statement.now ≡ true }
{
    match statement {
        Statement::Assign(local, value) => {
            target(pass, shared, *local) & rvalue(pass, shared, value)
        }
        Statement::Store(at, source) => place(pass, shared, at) & operand(pass, shared, *source),
        Statement::Bulk(local, _, sources) => {
            operand(pass, shared, Operand::Copy(*local)) & operands(pass, shared, sources.clone())
        }
        Statement::Call(local, function, sources) => {
            target(pass, shared, *local)
                & name(pass, shared, function)
                & operands(pass, shared, sources.clone())
        }
        Statement::Return(source) => operand(pass, shared, *source),
        Statement::Vector(local, op) => {
            let (first, second, third) = inputs::of_vector(*local, op);
            operand(pass, shared, Operand::Copy(*local))
                & operand(pass, shared, first)
                & operand(pass, shared, second)
                & operand(pass, shared, third)
        }
        Statement::Abort(_) | Statement::Unreachable => true,
        _ => false,
    }
}

/// Why `statement` gave false. Only these operands may be constants of any size.
pub(super) fn fault(pass: &Lowering<'_>, statement: &Statement<'_>) -> Declined {
    let is_too_large = match statement {
        Statement::Assign(_, Rvalue::Operand(source))
        | Statement::Store(_, source)
        | Statement::Return(source) => pass.is_too_large(*source),
        Statement::Assign(_, Rvalue::Construct(_, _, sources) | Rvalue::Intrinsic(_, sources))
        | Statement::Bulk(_, _, sources)
        | Statement::Call(_, _, sources) => is_any_too_large(pass, sources.clone()),
        _ => false,
    };
    if is_too_large {
        Declined::TooLarge
    } else {
        Declined::Generic
    }
}

fn is_any_too_large(pass: &Lowering<'_>, operands: List<'_, Operand>) -> bool {
    for operand in operands {
        if pass.is_too_large(operand) {
            return true;
        }
    }
    false
}

fn flag<level l>(
    pass: &Lowering<'_>,
    shared: &Shared,
    intrinsic: &Intrinsic<'_>,
    mut operands: List<'_, Operand>,
) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (greatest named_by operands) }
    ensures {
        Closes pass.now shared.now result λ is_open.
          flag_is_closed is_open (intrinsic_of intrinsic.now) (map operand_of operands)
    }
{
    let Intrinsic::Select(_) = intrinsic else {
        return true;
    };
    match operands.next() {
        Some(flag) => operand(pass, shared, flag),
        None => true,
    }
}

fn inputs<level l>(pass: &Lowering<'_>, shared: &Shared, rvalue: &Rvalue<'_>) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_rvalue rvalue.now) }
    ensures {
        Closes pass.now shared.now result
          λ is_open. inputs_are_closed is_open (rvalue_of rvalue.now)
    }
{
    match rvalue {
        Rvalue::Load(at) | Rvalue::AddressOf(at) | Rvalue::VariantAt(at) => place(pass, shared, at),
        Rvalue::Intrinsic(which, sources) => flag(pass, shared, which, sources.clone()),
        _ => true,
    }
}

/// What the code for open types reads as words.
pub(super) fn words<level l>(
    pass: &Lowering<'_>,
    shared: &Shared,
    statement: &Statement<'_>,
) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (named_by_leaf statement.now) }
    ensures {
        Closes pass.now shared.now result
          λ is_open. words_are_closed is_open (statement_of statement.now)
    }
{
    match statement {
        Statement::Assign(_, value) => inputs(pass, shared, value),
        Statement::Store(at, _) => place(pass, shared, at),
        Statement::Call(_, function, _) => name(pass, shared, function),
        _ => true,
    }
}

/// Whether a constant of this type is uninitialized, whatever the generic arguments are.
pub(super) fn is_uninit_term(generics: &Generics<'_>, term: TermIndex) -> bool
    ensures { IsTrue result → IsUninitTerm (generics_of generics.now) term }
{
    if term < generics.parameter_count {
        return false;
    }
    is_uninit_at(generics.terms.clone(), term - generics.parameter_count)
}

fn is_uninit_at(terms: List<'_, Term<'_>>, index: u32) -> bool
    ensures { result ≡ is_uninit_in terms index }
{
    let mut ahead = index;
    for term in terms {
        if ahead == 0 {
            return is_maybe_uninit(term);
        }
        ahead -= 1;
    }
    false
}

fn is_maybe_uninit(term: Term<'_>) -> bool
    ensures { result ≡ is_uninit_in [ term ] 0 }
{
    matches!(term, Term::MaybeUninit(_))
}
