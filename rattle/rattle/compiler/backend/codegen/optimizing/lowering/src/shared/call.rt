// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls that pass a value of an open type.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, generic_arg_of };
ghost { from Rattle.mir.types use rvalue-FunctionRef as FunctionRef_variants_ };
ghost { from Rattle.to_mid.specs.Internal.Calls use IsInOrder };
ghost { from Rattle.to_mid.specs.Internal.Calls.Invoking use AllSuit, Checks, SuitsOperand };
ghost { from Rattle.to_mid.specs.Internal.Code use Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Calls, Grows, Has, HasAddress, HasAnyRoom, HasWords, HoldsFrame, IsSet as IsSet_, IsSound,
    Knows, Stays, borrowers, greatest, named_by, named_by_argument, named_by_callee
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Calls use
    CallsFrom, FindsRoom, ForgetsLent, HandsAll, HandsFirst, HandsOne, LandsDirectly, LandsThrough,
    place_in
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loans_of };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Orders use
    CallsInto, TellsScalar, TellsSmall, in_one_word
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use IsRoomFor, MayBorrow, SameLocals };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { from Rattle.x64_refinement.specs.Convention use by_address };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

use super::{Shared, assign, copy, leaves, room, scalar};
use crate::builder::{Builder, Word};
use crate::call::arguments::Arguments;
use crate::call::convention::{DESCRIPTOR, RESULT_ADDRESS, result_locations};
use crate::call::{handing, words};
use crate::function::Lowering;
use crate::loans::{Loan, Need, Source};
use crate::place::address;
use crate::{Declined, call, generic, loans};
use base::ItemId;
use ids::Class;
use mid::Addr;
use mir::{FunctionRef, GenericArg, List, Local, Operand, Statement, TermIndex};
use o3_graph::Target;
use object::Symbol;
use x64_backend::Passing;

pub(super) fn call<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    callee: FunctionRef<'_>,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_callee callee)
        × Knows pass.old (greatest named_by operands)
    }
    requires begun { MayBorrow pass.old shared.old local }
    ensures value {
        CallsFrom pass.old pass.new shared.old shared.new local
          (function_ref_of callee)
          operands
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !shared.is_open(pass, Operand::Copy(local))
        && !assign::any_is_open(pass, shared, operands.clone())
    {
        return leaves::lower_closed(pass, shared, Statement::Call(local, callee, operands));
    }

    match callee {
        FunctionRef::Function(id, generic_args) => {
            call_generic(pass, shared, local, id, generic_args, operands)
        }
        FunctionRef::IndirectC(_) => pass.out.declined = Some(Declined::Generic),
        other => call_through(pass, shared, local, other, operands),
    }
}

fn call_generic<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    id: ItemId,
    generic_args: List<'_, GenericArg>,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by_argument generic_args)
        × Knows pass.old (greatest named_by operands)
    }
    requires begun { MayBorrow pass.old shared.old local }
    ensures value {
        CallsFrom pass.old pass.new shared.old shared.new local
          (Mir.function id (map generic_arg_of generic_args))
          operands
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    // Such a callee's type can be open only by being too large.
    if generic_args.len() == 0 {
        return pass.out.declined = Some(Declined::TooLarge);
    }

    let Some(signature) = pass.signatures.get(id) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    if !handing::are_enough(pass, signature.parameters(), operands.clone()) {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    let room = room_for(pass, shared, local);
    let descriptor = generic::site(pass, id, generic_args);
    let arguments = pass_declared(pass, shared, signature.parameters(), operands);
    land_directly(
        pass,
        shared,
        local,
        room,
        id,
        descriptor,
        arguments,
        signature.result(),
    );
}

/// Through a descriptor, a scalar argument travels as itself and any other by its address.
fn call_through<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    callee: FunctionRef<'_>,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_callee callee)
        × Knows pass.old (greatest named_by operands)
    }
    requires given { (pointer : _) → ¬ (callee ≡ FunctionRef_variants_.IndirectC pointer) }
    requires begun { MayBorrow pass.old shared.old local }
    ensures value {
        ((id : _) → ¬ (function_ref_of callee ≡ Mir.function id []))
        → CallsFrom pass.old pass.new shared.old shared.new local
            (function_ref_of callee)
            operands
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let room = room_for(pass, shared, local);
    let descriptor = generic::descriptor(pass, callee);
    let arguments = pass_words(pass, shared, operands);
    land_through(pass, shared, local, room, descriptor, arguments);
}

/// Where the callee is to write an open local's value.
fn room_for<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
) -> Option<(Addr, Source)>
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (suc local) }
    requires begun { MayBorrow pass.old shared.old local }
    ensures value { FindsRoom pass.old pass.new shared.old shared.new local (place_in result) }
    ensures exists {
        Stays pass.old pass.new × HoldsFrame pass.new shared.new × HasAnyRoom pass.new.out result
    }
    ensures suits { IsRoomFor pass.old shared.old local result × SameLocals shared.old shared.new }
{
    if !shared.is_open(pass, Operand::Copy(local)) {
        return None;
    }
    Some(room::room_for(pass, shared, local))
}

fn pass_declared<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    parameters: &[Passing],
    mut operands: List<'_, Operand>,
) -> Arguments
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (greatest named_by operands)
    }
    requires given { length parameters.now ≤ length operands }
    requires suit { AllSuit pass.old (map passing_from parameters.now) operands }
    ensures value {
        HandsFirst pass.old pass.new shared.old shared.new result
          (map passing_from parameters.now)
          operands
    }
    ensures exists {
        Stays pass.old pass.new
        × HoldsFrame pass.new shared.new
        × HasWords pass.new.out result.words
    }
    ensures locals { SameLocals shared.old shared.new }
{
    let mut arguments = Arguments::new();
    for &passing in parameters {
        let Some(operand) = operands.next() else {
            unreachable!()
        };
        pass_operand(pass, shared, &mut arguments, passing, operand);
    }
    arguments
}

fn pass_operand<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    arguments: &mut Arguments,
    passing: Passing,
    operand: Operand,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasWords pass.old.out arguments.old.words
        × Knows pass.old (named_by operand)
    }
    requires suits { SuitsOperand pass.old (passing_from passing) operand }
    ensures value {
        HandsOne pass.old pass.new shared.old shared.new arguments.old arguments.new
          (λ _. passing_from passing)
          operand
    }
    ensures exists {
        Stays pass.old pass.new
        × HoldsFrame pass.new shared.new
        × HasWords pass.new.out arguments.new.words
    }
    ensures locals { SameLocals shared.old shared.new }
{
    if !shared.is_open(pass, operand) {
        if pass.is_too_large(operand) {
            return pass.out.declined = Some(Declined::TooLarge);
        }
        return handing::pass_operand(pass, arguments, passing, operand);
    }

    let (start, _) = copy::open_source(pass, shared, operand, Need::Argument);
    let pointer = address::pointer(&mut pass.out, start);
    arguments.add(Class::Int, pointer);
    expect_address(&mut pass.out, passing);
}

fn pass_words<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    mut operands: List<'_, Operand>,
) -> Arguments
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (greatest named_by operands)
    }
    ensures value {
        HandsAll pass.old pass.new shared.old shared.new result
          (map (λ _. in_one_word) operands)
          operands
    }
    ensures exists {
        Stays pass.old pass.new
        × HoldsFrame pass.new shared.new
        × HasWords pass.new.out result.words
    }
    ensures locals { SameLocals shared.old shared.new }
{
    let mut arguments = Arguments::new();
    while let Some(operand) = operands.next() {
        pass_word(pass, shared, &mut arguments, operand);
    }
    arguments
}

fn pass_word<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    arguments: &mut Arguments,
    operand: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasWords pass.old.out arguments.old.words
        × Knows pass.old (named_by operand)
    }
    ensures value {
        HandsOne pass.old pass.new shared.old shared.new arguments.old arguments.new in_one_word
          operand
    }
    ensures exists {
        Stays pass.old pass.new
        × HoldsFrame pass.new shared.new
        × HasWords pass.new.out arguments.new.words
    }
    ensures locals { SameLocals shared.old shared.new }
{
    let Some(term) = shared.open_type(pass, operand) else {
        if pass.is_too_large(operand) {
            return pass.out.declined = Some(Declined::TooLarge);
        }
        let passing = handing::passing_to(pass, Target::Descriptor, operand);
        return handing::pass_operand(pass, arguments, passing, operand);
    };

    let is_scalar = is_scalar(pass, term);
    let (start, _) = copy::open_source(pass, shared, operand, Need::Argument);
    let passed = scalar::word_or_address(&mut pass.out, is_scalar, start);
    arguments.add(Class::Int, passed);
}

fn is_scalar<level l>(pass: &mut Lowering<'_>, term: TermIndex) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { TellsScalar pass.old pass.new term result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let table = generic::term_table(pass, term);
    scalar::is_scalar(&mut pass.out, table)
}

fn small_size<level l>(pass: &mut Lowering<'_>, term: TermIndex) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { TellsSmall pass.old pass.new term result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let table = generic::term_table(pass, term);
    scalar::small_size(&mut pass.out, table)
}

fn expect_address(out: &mut Builder, passing: Passing)
    ensures value { Writes out.old out.new (Checks (passing_from passing ≡ by_address)) }
    ensures exists { Grows out.old out.new }
{
    if passing != Passing::Address {
        out.decline(Declined::Generic);
    }
}

/// An argument may be in the room, since the callee reads it first.
fn forget_lent(lent: &mut Vec<Loan>, local: Local, room: Option<(Addr, Source)>)
    ensures value {
        ForgetsLent (loans_of lent.old) (loans_of lent.new) local (place_in room)
    }
    ensures named { borrowers lent.new ≤ borrowers lent.old }
{
    loans::forget(lent, Source::Memory);
    if let Some((_, within)) = room {
        loans::forget(lent, within);
    }
    loans::forget(lent, Source::Buffer(local));
}

fn land_directly<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    room: Option<(Addr, Source)>,
    id: ItemId,
    descriptor: Word,
    arguments: Arguments,
    returned: Passing,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Has pass.old.out descriptor
        × HasAnyRoom pass.old.out room
        × HasWords pass.old.out arguments.words
        × Knows pass.old (suc local)
    }
    requires order { IsInOrder arguments.slots arguments.locations }
    requires suits { IsRoomFor pass.old shared.old local room }
    ensures value {
        LandsDirectly pass.old pass.new shared.old shared.new local room id descriptor arguments
          (passing_from returned)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    forget_lent(&mut pass.loans, local, room);
    let target = Target::Symbol(Symbol::Function(id));
    let Some((room, within)) = room else {
        return call::finish_declared(pass, local, returned, target, Some(descriptor), arguments);
    };

    expect_address(&mut pass.out, returned);
    call_into(
        &mut pass.out,
        room,
        target,
        descriptor,
        arguments,
        Passing::Address,
    );
    room::leave_room(pass, shared, local, room, within);
}

fn land_through<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    room: Option<(Addr, Source)>,
    descriptor: Word,
    arguments: Arguments,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Has pass.old.out descriptor
        × HasAnyRoom pass.old.out room
        × HasWords pass.old.out arguments.words
        × Knows pass.old (suc local)
    }
    requires order { IsInOrder arguments.slots arguments.locations }
    requires suits { IsRoomFor pass.old shared.old local room }
    ensures value {
        LandsThrough pass.old pass.new shared.old shared.new local room descriptor arguments
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    forget_lent(&mut pass.loans, local, room);
    let target = Target::Descriptor;
    let Some((room, within)) = room else {
        let passing = handing::returning_from(pass, target, local);
        return call::finish_call(pass, local, passing, target, Some(descriptor), arguments);
    };
    let Some(term) = shared.open_type(pass, Operand::Copy(local)) else {
        unreachable!()
    };

    // A result of up to seven words comes back in registers.
    let size = small_size(pass, term);
    let returned = call_into(
        &mut pass.out,
        room,
        target,
        descriptor,
        arguments,
        Passing::ManyWords(7),
    );
    scalar::store_words(&mut pass.out, size, room, &returned);
    room::leave_room(pass, shared, local, room, within);
}

/// Gives the words that come back in registers.
fn call_into<level l>(
    out: &mut Builder,
    room: Addr,
    target: Target,
    descriptor: Word,
    mut arguments: Arguments,
    returned: Passing,
) -> Vec<Word>
where
    l >= 1,
    logic l
    requires exist {
        HasAddress out.old room
        × Has out.old descriptor
        × HasWords out.old arguments.words
        × IsSound out.old
    }
    requires order { IsInOrder arguments.slots arguments.locations }
    ensures value {
        CallsInto out.old out.new room target descriptor arguments
          (passing_from returned)
          result
    }
    ensures exists { Calls out.old out.new × HasWords out.new result }
{
    arguments.add_at(RESULT_ADDRESS, address::pointer(out, room));
    arguments.add_at(DESCRIPTOR, descriptor);
    words::call(out, target, &arguments, &result_locations(returned))
}
