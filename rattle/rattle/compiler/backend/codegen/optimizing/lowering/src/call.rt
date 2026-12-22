// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls, parameters and returns, under the same ABI as the one-pass backend's.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, generic_arg_of, operand_of };
ghost { from Rattle.to_mid.specs.Internal.Calls use IsInOrder };
ghost { from Rattle.to_mid.specs.Internal.Calls.Invoking use CallsClosed, CanTake, FinishesCall };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasAnyWord, HasWords, IsSet as IsSet_, Knows, Stays, greatest, named_by, named_by_argument,
    named_by_callee
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

pub(crate) mod arguments;
pub(crate) mod callees;
pub(crate) mod convention;
pub(crate) mod handing;
pub(crate) mod parameters;
pub(crate) mod plain;
pub(crate) mod results;
pub(crate) mod words;

use crate::builder::Word;
use crate::call::arguments::Arguments;
use crate::call::convention::result_locations;
use crate::function::Lowering;
use crate::{Declined, generic};
use base::ItemId;
use mir::{FunctionRef, GenericArg, List, Local, Operand};
use o3_graph::Target;
use object::Symbol;
use x64_backend::Passing;

fn call_directly<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    id: ItemId,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by operands)
        × AreSized pass.old operands
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.call local (Mir.function id []) (map operand_of operands))
    }
    ensures exists { Stays pass.old pass.new }
{
    if !plain::call(pass, local, id, operands.clone()) {
        call_closed(
            pass,
            local,
            Target::Symbol(Symbol::Function(id)),
            None,
            operands,
        );
    }
}

pub(crate) fn call<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    callee: FunctionRef<'_>,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_callee callee)
        × Knows pass.old (greatest named_by operands)
        × AreSized pass.old operands
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.call local (function_ref_of callee) (map operand_of operands))
    }
    ensures exists { Stays pass.old pass.new }
{
    match callee {
        FunctionRef::Function(id, generic_args) => {
            if generic_args.len() > 0 {
                return call_generic(pass, local, id, generic_args, operands);
            }
            call_directly(pass, local, id, operands);
        }
        FunctionRef::IndirectC(pointer) => {
            let code = generic::pointer_in(pass, pointer);
            call_closed(pass, local, Target::Code, Some(code), operands);
        }
        other => {
            let descriptor = generic::descriptor(pass, other);
            call_closed(pass, local, Target::Descriptor, Some(descriptor), operands);
        }
    }
}

/// A call in which the caller's own types say how values are passed.
fn call_closed<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    target: Target,
    through: Option<Word>,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasAnyWord pass.old.out through
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by operands)
        × AreSized pass.old operands
    }
    ensures value { CallsClosed pass.old pass.new local target through operands }
    ensures exists { Stays pass.old pass.new }
{
    let returned = handing::returning_from(pass, target, local);
    let arguments = handing::pass_closed(pass, target, operands);
    finish_call(pass, local, returned, target, through, arguments);
}

fn call_generic<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    id: ItemId,
    generic_args: List<'_, GenericArg>,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by_argument generic_args)
        × Knows pass.old (greatest named_by operands)
        × AreSized pass.old operands
    }
    ensures value {
        0 < length generic_args
        → LowersStatement pass.old pass.new (
            Mir.call local
              (Mir.function id (map generic_arg_of generic_args))
              (map operand_of operands))
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(signature) = pass.signatures.get(id) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    if !handing::are_enough(pass, signature.parameters(), operands.clone()) {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    let descriptor = generic::site(pass, id, generic_args);
    let arguments = handing::pass_declared(pass, signature.parameters(), operands);
    finish_declared(
        pass,
        local,
        signature.result(),
        Target::Symbol(Symbol::Function(id)),
        Some(descriptor),
        arguments,
    );
}

/// The callee's signature says how the result travels, whatever the local's type is.
pub(crate) fn finish_declared<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    passing: Passing,
    target: Target,
    through: Option<Word>,
    arguments: Arguments,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HasAnyWord pass.old.out through
        × HasWords pass.old.out arguments.words
        × Knows pass.old (suc local)
    }
    requires order { IsInOrder arguments.slots arguments.locations }
    ensures value {
        FinishesCall pass.old pass.new local target through (passing_from passing) arguments
    }
    ensures exists { Stays pass.old pass.new }
{
    if !results::suits(passing, pass.home(local).size) {
        return pass.out.declined = Some(Declined::Generic);
    }
    finish_call(pass, local, passing, target, through, arguments);
}

pub(crate) fn finish_call<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    passing: Passing,
    target: Target,
    through: Option<Word>,
    mut arguments: Arguments,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HasAnyWord pass.old.out through
        × HasWords pass.old.out arguments.words
        × Knows pass.old (suc local)
    }
    requires order { IsInOrder arguments.slots arguments.locations }
    requires suits { CanTake pass.old local target (passing_from passing) }
    ensures value {
        FinishesCall pass.old pass.new local target through (passing_from passing) arguments
    }
    ensures exists { Stays pass.old pass.new }
{
    let home = pass.home(local);
    let room = results::lend(&mut pass.out, &mut arguments, passing, home);
    handing::add_pointer(&mut arguments, through);

    let words = words::call(
        &mut pass.out,
        target,
        &arguments,
        &result_locations(passing),
    );
    results::take(pass, local, room, &words);
}
