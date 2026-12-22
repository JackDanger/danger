// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that a function receives.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.to_mid.specs.Internal.Calls use HasFirstRow, IsInOrder, passing_for };
ghost {
  from Rattle.to_mid.specs.Internal.Calls.Parameters use
    Adds, Declares, IsReturnedAs, IsShaped, Receives, ReceivesFirst, ReceivesOrLends, ReceivesValue
};
ghost { from Rattle.to_mid.specs.Internal.Calls.Usable use CanSend };
ghost { from Rattle.to_mid.specs.Internal.Code use Instructions, Nothing, Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Calls, Grows, HasRegister, IsSet as IsSet_, IsSound, Knows, MakesRegister, MakesValue,
    OnlyMoves, Stays, largest_value
};
ghost { from Rattle.to_mid.specs.Internal.Functions use cutting };
ghost { from Rattle.to_mid.specs.Internal.Shaped use HasLayout };
ghost { from Rattle.to_mid.specs.Internal.Slots use is_from_own, stays_in };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use count };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { from std.Option use some };

use crate::builder::{Builder, word};
use crate::call::arguments::Parameters;
use crate::call::convention::{Locations, RESULT_ADDRESS, Slots};
use crate::call::{callees, convention, results};
use crate::function::{Lowering, is_unit};
use crate::pair::{is_slot, register_width, words_in};
use crate::value::{Source, Value};
use crate::{pair, value};
use base::ItemId;
use ids::{At, Class};
use machine::Width;
use mid::{Addr, Base, Index, Inst, Reg};
use mir::{Local, Ty};
use x64_backend::Passing;

pub(crate) fn cut(out: &mut Builder, from: Width, own: Reg)
    requires { HasRegister out.old own }
    ensures value { Writes out.old out.new (Instructions (cutting from own)) }
    ensures exists { Grows out.old out.new }
{
    if !matches!(from, Width::W64) {
        out.push(Inst::Zext {
            from,
            dst: own,
            src: own,
        });
    }
}

fn take(out: &mut Builder, parameters: &mut Parameters, class: Class) -> Reg
    ensures adds { Adds parameters.old parameters.new (passing_for class) [ result ] }
    ensures writes { Writes out.old out.new Nothing }
    ensures is_next { (result.id ≡ count out.old) × (count out.new ≡ count out.old + 1) }
    ensures exists { MakesRegister out.old out.new result }
{
    let register = out.fresh(class);
    parameters.add(class, register);
    register
}

fn receive_value(
    out: &mut Builder,
    parameters: &mut Parameters,
    passing: Passing,
    size: u32,
) -> Value
    requires { IsSound out.old × (size ≤ largest_value) }
    ensures value {
        ReceivesValue out.old out.new parameters.old parameters.new
          (passing_from passing)
          size result
    }
    ensures exists { MakesValue out.old out.new result }
{
    match passing {
        Passing::Nothing => Value::uninit(size),
        Passing::Address => {
            let address = Addr {
                base: Base::Reg {
                    reg: take(out, parameters, Class::Int),
                },
                index: Index::None,
                disp: 0,
            };
            Value::new(Source::Memory(address), size)
        }
        Passing::TwoWords => {
            let low = take(out, parameters, Class::Int);
            let high = take(out, parameters, Class::Int);
            value::from_words(out, &[word(low), word(high)], size)
        }
        Passing::Word => {
            let only = take(out, parameters, Class::Int);
            value::from_words(out, &[word(only)], size)
        }
        Passing::Float => {
            let only = take(out, parameters, Class::Float);
            value::from_words(out, &[word(only)], size)
        }
        // No signature has such a parameter. The convention gives it one word.
        Passing::ManyWords(_) => {
            let first = take(out, parameters, Class::Int);
            value::from_words(out, &[word(first)], size)
        }
    }
}

pub(crate) fn receive_parameters(pass: &mut Lowering<'_>, count: u32) -> Parameters
    requires { IsSet_ pass.old × Knows pass.old count }
    ensures value { ReceivesFirst pass.old count pass.new result }
    ensures exists { OnlyMoves pass.old pass.new }
{
    let mut parameters = Parameters {
        slots: Slots::new(),
        locations: Locations::new(),
        registers: Vec::new(),
    };
    let mut local = 0;
    while local < count {
        receive_or_keep(pass, &mut parameters, local);
        local += 1;
    }
    parameters
}

/// A parameter that stays where its argument is has the address in its own register.
fn receive_or_keep(pass: &mut Lowering<'_>, parameters: &mut Parameters, local: Local)
    requires { IsSet_ pass.old × Knows pass.old (suc local) }
    ensures value {
        ReceivesOrLends
          (stays_in pass.old.homes)
          pass.old pass.new parameters.old parameters.new local
    }
    ensures exists { OnlyMoves pass.old pass.new }
{
    if stays(pass.home(local), local) {
        return parameters.add(Class::Int, Reg { id: local });
    }
    receive(pass, parameters, local);
}

pub(crate) fn stays(home: Value, local: Local) -> bool
    ensures { result ≡ is_from_own local (some home) }
{
    match home.source {
        Source::Memory(
            Addr {
                base: Base::Reg { reg },
                ..
            },
        ) => reg.id == local,
        _ => false,
    }
}

pub(crate) fn receive(pass: &mut Lowering<'_>, parameters: &mut Parameters, local: Local)
    requires { IsSet_ pass.old × Knows pass.old (suc local) }
    ensures value { Receives pass.old pass.new parameters.old parameters.new local }
    ensures exists { OnlyMoves pass.old pass.new }
{
    let ty = pass.local_type(local);
    let is_other = !is_slot(pass.layouts, ty) | is_unit(ty);
    if is_other {
        return receive_any(pass, parameters, local);
    }

    let _ = pass.home(local);
    let (own, from) = (Reg { id: local }, register_width(ty));
    parameters.add_words(
        words_in(pass.layouts, ty),
        own,
        pair::second_register(pass, local),
    );
    pass.out.push(Inst::Zext {
        from,
        dst: own,
        src: own,
    });
}

fn receive_any(pass: &mut Lowering<'_>, parameters: &mut Parameters, local: Local)
    requires { IsSet_ pass.old × Knows pass.old (suc local) }
    ensures value { Receives pass.old pass.new parameters.old parameters.new local }
    ensures exists { OnlyMoves pass.old pass.new }
{
    let passing = convention::direct(pass, pass.shape(pass.local_type(local)));
    let size = pass.home(local).size;
    let value = receive_value(&mut pass.out, parameters, passing, size);
    pass.set(local, value);
}

fn add_rows(out: &mut Builder, id: ItemId, locations: &[At], passing: Passing)
    requires first { out.old.graph.callees ≡ [] }
    requires sound { IsSound out.old }
    requires places { CanSend locations.now }
    ensures value { Writes out.old out.new (HasFirstRow id locations.now passing) }
    ensures exists { Calls out.old out.new }
{
    callees::add_first_callee(out, id, locations, passing);
}

pub(crate) fn own_result(pass: &Lowering<'_>, returns: Ty) -> Passing
    requires { HasLayout pass.now.layouts.now returns }
    ensures passed { IsReturnedAs pass.now.layouts.now returns (passing_from result) }
    ensures shaped { IsShaped pass.now.layouts.now returns }
{
    let _ = pass.shape(returns);
    results::returning(pass, returns)
}

/// Makes the function its own first callee, and gives its parameters' registers.
pub(crate) fn declare(
    pass: &mut Lowering<'_>,
    id: ItemId,
    parameters: Parameters,
    returns: Ty,
) -> Vec<Reg>
    requires exist {
        IsSet_ pass.old
        × HasLayout pass.old.layouts.now returns
        × (pass.old.out.graph.callees ≡ [])
    }
    requires order { IsInOrder parameters.slots parameters.locations }
    ensures value { Declares pass.old pass.new id parameters returns result }
    ensures exists { Stays pass.old pass.new }
{
    let Parameters {
        mut locations,
        mut registers,
        ..
    } = parameters;
    let passing = own_result(pass, returns);
    if let Passing::Address = passing {
        let address = pass.out.fresh(Class::Int);
        locations.push(RESULT_ADDRESS);
        registers.push(address);
        pass.result_address = Some(address);
        add_rows(&mut pass.out, id, locations.as_slice(), passing);
        return registers;
    }
    add_rows(&mut pass.out, id, locations.as_slice(), passing);
    registers
}
