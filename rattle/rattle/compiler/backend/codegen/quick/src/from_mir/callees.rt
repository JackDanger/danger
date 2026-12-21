// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls, and the tables that say whom to call.

ghost {
  from Rattle.flat.specs.Internal.Callees use
    AreTerms, ChoosesWays, ReadsCallee, ReadsDescriptor, ReadsMethod, ReadsOwnWord, ReadsPart,
    ReadsPointerIn, ReadsSameness, ReadsSite, ReadsSlot, ReadsWitness, TakesSignature
};
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use CalleeExists, CanGo, ValuesExist };
ghost { from Rattle.flat.specs.Internal.Locals use GoesOn, GoesOnTo, GoesOnWith, HoldsExisting };
ghost { from Rattle.flat.specs.Internal.Mir use ComputesValue, ReadsStatement };
ghost { from Rattle.flat.specs.Internal.Mir.Listing use ReadsDynMethod, ReadsTables };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, generic_arg_of, operand_of };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleTables.Requests use term_request, vtable_request };
ghost { from std.List use map };

use crate::calls;
use crate::calls::{Callee, by_size, lookups, returning, suits, suits_result};
use crate::data::doubles::NO_DOUBLES;
use crate::data::{Datum, EMPTY, Type};
use crate::from_mir::Reader;
use base::ItemId;
use flat_ir::*;
use mir::{FunctionRef, GenericArg, List, Local, Operand, TermIndex};
use x64_backend::Passing;

pub fn call<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    function: FunctionRef<'_>,
    arguments: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning {
        ReadsStatement r.old r.new
          (Mir.call local (function_ref_of function) (map operand_of arguments))
    }
    ensures exists { GoesOn r.old r.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let value = result(r, local, function, arguments);
    r.keep(local, value);
}

/// MIR finds the callee before it reads the arguments, and may abort there.
#[inline(always)]
fn result<level l>(
    r: &mut Reader<'_, '_>,
    local: Local,
    function: FunctionRef<'_>,
    arguments: List<'_, Operand>,
) -> Datum
where
    l >= 1,
    logic l
    requires given { local < length r.old.homes }
    requires exist { HoldsExisting r.old }
    ensures meaning {
        ComputesValue r.old r.new local
          (Mir.call local (function_ref_of function) (map operand_of arguments))
          result
    }
    ensures exists { GoesOnTo r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let ty = r.home(local).ty;
    let callee = callee(r, function);
    r.list(arguments);

    let way = choose_ways(r, callee, ty);
    if !r.l.is_supported {
        return EMPTY.at(NONE);
    }
    let room = r.room(local);
    calls::call(&mut r.l, callee, ty, way, room, NO_DOUBLES)
}

#[inline(always)]
fn callee<level l>(r: &mut Reader<'_, '_>, function: FunctionRef<'_>) -> Callee
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsCallee r.old r.new (function_ref_of function) result }
    ensures exists { GoesOn r.old r.new × CalleeExists r.new.l result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match function {
        FunctionRef::Function(id, arguments) => if arguments.len() == 0 {
            Callee::Function(id, ANY)
        } else {
            Callee::Function(id, site(r, id, arguments))
        },
        FunctionRef::IndirectC(code) => Callee::Code(pointer_in(r, code)),
        other => Callee::Descriptor(descriptor(r, other)),
    }
}

/// Gives the way in which the result is passed.
#[inline(always)]
fn choose_ways<level l>(r: &mut Reader<'_, '_>, callee: Callee, ty: Type) -> Passing
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old × IsType ty }
    ensures meaning { ChoosesWays r.old r.new callee ty result }
    ensures exists { GoesOn r.old r.new × (r.new.l.is_supported ≡ true → CanGo result ty) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match callee {
        Callee::Function(id, descriptor) => if descriptor == ANY {
            returning(ty)
        } else {
            take_signature(r, id, ty)
        },
        Callee::Code(_) => returning(ty),
        Callee::Descriptor(_) => by_size(ty),
    }
}

fn take_signature(r: &mut Reader<'_, '_>, id: ItemId, ty: Type) -> Passing
    requires { HoldsExisting r.old × IsType ty }
    ensures meaning { TakesSignature r.old r.new id ty result }
    ensures exists { GoesOn r.old r.new × (r.new.l.is_supported ≡ true → CanGo result ty) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Some(signature) = r.signatures.get(id) else {
        r.l.is_supported = false;
        return Passing::Nothing;
    };
    let parameters = signature.parameters();
    if parameters.len() != r.l.arguments.len() as usize {
        r.l.is_supported = false;
        return Passing::Nothing;
    }
    for index in 0..r.l.arguments.len() {
        let argument = r.l.arguments.item(index).0;
        let own = parameters[index as usize];
        if !suits(own, argument.ty) {
            r.l.is_supported = false;
            return Passing::Nothing;
        }
        r.l.arguments.put(index, (argument, own));
    }
    let way = signature.result();
    r.l.is_supported &= suits_result(way, ty);
    way
}

/// Reads the slot that a request gave.
fn own_word<level l>(r: &mut Reader<'_, '_>, slot: Result<i32, tables::Error>) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsOwnWord r.old r.new slot result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let Ok(offset) = slot else {
        return r.l.decline();
    };
    let Some(id) = r.started else {
        r.wants_table |= r.l.is_supported;
        return r.l.decline();
    };
    lookups::slot(&mut r.l, id, offset)
}

pub fn vtable<level l>(r: &mut Reader<'_, '_>, witness: TermIndex) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsSlot r.old r.new (vtable_request witness) result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let slot = r.slots.vtable(witness);
    own_word(r, slot)
}

fn site<level l>(r: &mut Reader<'_, '_>, id: ItemId, arguments: List<'_, GenericArg>) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsSite r.old r.new id (map generic_arg_of arguments) result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let slot = r.slots.callee(id, arguments);
    own_word(r, slot)
}

/// A pointer to a table or a function.
#[inline(always)]
fn pointer_in<level l>(r: &mut Reader<'_, '_>, operand: Operand) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsPointerIn r.old r.new (operand_of operand) result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    r.word(operand)
}

/// The table of a type that is part of a witness.
pub fn part<level l>(r: &mut Reader<'_, '_>, pointer: Operand, index: u32) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsPart r.old r.new (operand_of pointer) index result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let whole = pointer_in(r, pointer);
    lookups::table_part(&mut r.l, whole, index)
}

/// Whether two `dyn`s have one witness.
pub fn is_same<level l>(r: &mut Reader<'_, '_>, left: Operand, right: Operand) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsSameness r.old r.new (operand_of left) (operand_of right) result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let first = witness(r, left);
    let second = witness(r, right);
    lookups::are_equal(&mut r.l, first, second)
}

fn witness<level l>(r: &mut Reader<'_, '_>, pointer: Operand) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsWitness r.old r.new (operand_of pointer) result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let vtable = pointer_in(r, pointer);
    lookups::witness_in(&mut r.l, vtable)
}

pub fn descriptor<level l>(r: &mut Reader<'_, '_>, function: FunctionRef<'_>) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsDescriptor r.old r.new (function_ref_of function) result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match function {
        FunctionRef::Function(id, arguments) => if arguments.len() == 0 {
            lookups::plain_descriptor(&mut r.l, id)
        } else {
            site(r, id, arguments)
        },
        FunctionRef::Indirect(pointer) => pointer_in(r, pointer),
        FunctionRef::Method(witness, _, index, more) => method(r, witness, index, more),
        _ => r.l.decline(),
    }
}

fn method<level l>(
    r: &mut Reader<'_, '_>,
    witness: GenericArg,
    index: u32,
    more: List<'_, GenericArg>,
) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ReadsMethod r.old r.new
          (generic_arg_of witness)
          index
          (map generic_arg_of more)
          result
    }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match witness {
        GenericArg::Known(term) => method_in_slot(r, term, index, more),
        GenericArg::FromTable(pointer) => {
            let vtable = pointer_in(r, pointer);
            dyn_method(r, vtable, index, more)
        }
        GenericArg::TablePart(pointer, part) => {
            let whole = pointer_in(r, pointer);
            let vtable = lookups::table_part(&mut r.l, whole, part);
            dyn_method(r, vtable, index, more)
        }
    }
}

fn dyn_method<level l>(
    r: &mut Reader<'_, '_>,
    vtable: Value,
    index: u32,
    more: List<'_, GenericArg>,
) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old × ValueExists r.old.l.b vtable }
    ensures meaning {
        ReadsDynMethod r.old r.new vtable index (map generic_arg_of more) result
    }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if more.len() == 0 {
        return lookups::method(&mut r.l, vtable, index);
    }
    let tables = tables_of(r, more);
    lookups::generic_method(&mut r.l, vtable, index, tables.as_slice())
}

fn tables_of<level l>(r: &mut Reader<'_, '_>, arguments: List<'_, GenericArg>) -> Vec<Value>
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsTables r.old r.new arguments result }
    ensures exists { GoesOn r.old r.new × ValuesExist r.new.l result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let (mut tables, count) = (Vec::new(), r.function.generics.terms.len());
    for argument in arguments {
        match argument {
            GenericArg::Known(term) if (term as usize) < count => tables.push(term_table(r, term)),
            _ => {
                r.l.is_supported = false;
                return tables;
            }
        }
    }
    tables
}

fn term_table<level l>(r: &mut Reader<'_, '_>, term: TermIndex) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning { ReadsSlot r.old r.new (term_request term) result }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let slot = r.slots.term(term);
    own_word(r, slot)
}

fn method_in_slot<level l>(
    r: &mut Reader<'_, '_>,
    witness: TermIndex,
    index: u32,
    more: List<'_, GenericArg>,
) -> Value
where
    l >= 1,
    logic l
    requires { HoldsExisting r.old }
    ensures meaning {
        ReadsMethod r.old r.new (Mir.known witness) index (map generic_arg_of more) result
    }
    ensures exists { GoesOnWith r.old r.new result }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    r.l.is_supported &= are_terms(more.clone(), r.function.generics.terms.len());
    let slot = r.slots.method(witness, index, more);
    own_word(r, slot)
}

/// Whether each term is one of the function's. The slot of a method says nothing otherwise.
fn are_terms(arguments: List<'_, GenericArg>, count: usize) -> bool
    ensures { result ≡ true → AreTerms count arguments }
{
    for argument in arguments {
        if let GenericArg::Known(term) = argument {
            if term as usize >= count {
                return false;
            }
        }
    }
    true
}
