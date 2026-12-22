// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a function returns.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Base, Operand as Word };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost { from Rattle.o3_tracking.specs.Arguments use result_places };
ghost { from Rattle.to_mid.specs.Internal.Calls use GivesBack };
ghost {
  from Rattle.to_mid.specs.Internal.Calls.Invoking use IsRoom, Lends, SuitsResult, TakesResult
};
ghost { from Rattle.to_mid.specs.Internal.Calls.Parameters use IsReturnedAs };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, HasAnyAddress, HasRegister, HasValue, HasWords, IsSet as IsSet_, Knows, MakesAddress,
    Stays, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Locals use at_base };
ghost { from Rattle.to_mid.specs.Internal.Moves use AddressesIn };
ghost { from Rattle.to_mid.specs.Internal.Places use is_based };
ghost { from Rattle.to_mid.specs.Internal.Shaped use HasLayout, IsSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use IsAtAnchor, LowersStatement };
ghost { from Rattle.to_mid.specs.Internal.Words.Kinds use covers_slot };
ghost { from Rattle.to_mid.types use value-Source as Source };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { from Rattle.x64_backend.types use signature-Passing as Passing };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::{Builder, Word, word};
use crate::call::arguments::Arguments;
use crate::call::convention::{RESULT_ADDRESS, passing_in, result_locations};
use crate::call::{convention, handing, plain, words};
use crate::function::Lowering;
use crate::pair::{is_slot, words_in};
use crate::place::address;
use crate::place::pieces::Zone;
use crate::value::{Source, Value};
use crate::{Declined, value};
use ids::Class;
use mid::{Addr, Base, Index, Reg, Term};
use mir::{Local, Operand, Ty};
use x64_backend::Passing;

/// Where a callee is to write a local's value.
pub(crate) fn room_for(out: &mut Builder, home: Value) -> Addr
    requires { HasValue out.old home }
    ensures value { IsRoom out.old out.new home result }
    ensures exists { MakesAddress out.old out.new result }
{
    match home.source {
        Source::Memory(address) => address,
        _ => out.allocate(home.size.max(1) as u64),
    }
}

pub(crate) fn lend(
    out: &mut Builder,
    arguments: &mut Arguments,
    passing: Passing,
    home: Value,
) -> Option<Addr>
    requires { HasValue out.old home × HasWords out.old arguments.old.words }
    ensures value {
        Lends out.old out.new arguments.old arguments.new (passing_from passing) home result
    }
    ensures exists {
        Grows out.old out.new
        × HasWords out.new arguments.new.words
        × HasAnyAddress out.new result
    }
{
    let Passing::Address = passing else {
        return None;
    };
    let address = room_for(out, home);
    let pointer = address::pointer(out, address);
    arguments.add_at(RESULT_ADDRESS, pointer);
    Some(address)
}

pub(crate) fn take(pass: &mut Lowering<'_>, local: Local, room: Option<Addr>, words: &[Word])
    requires {
        IsSet_ pass.old
        × HasWords pass.old.out words.now
        × HasAnyAddress pass.old.out room
        × Knows pass.old (suc local)
        × (length words.now ≤ 7)
    }
    ensures value { TakesResult pass.old pass.new local room words.now }
    ensures exists { Stays pass.old pass.new }
{
    let Some(address) = room else {
        return pass.set_words(local, words);
    };
    let home = pass.home(local);
    if let Source::Memory(_) = home.source {
        return;
    }
    pass.set(local, Value::new(Source::Memory(address), home.size));
}

pub(crate) fn suits(passing: Passing, size: u32) -> bool
    ensures { IsTrue result → SuitsResult (passing_from passing) size }
{
    match passing {
        Passing::Nothing => size == 0,
        Passing::ManyWords(count) => size <= 8 * count.min(7) as u32,
        _ => handing::suits(passing, size as u64),
    }
}

pub(crate) fn returning(pass: &Lowering<'_>, ty: Ty) -> Passing
    requires { HasLayout pass.now.layouts.now ty }
    ensures slot { covers_slot pass.now.layouts.now (ty_of ty) ≡ true → result ≢ Passing.Address }
    ensures passed { IsReturnedAs pass.now.layouts.now ty (passing_from result) }
{
    if is_slot(pass.layouts, ty) {
        return passing_in(words_in(pass.layouts, ty));
    }
    convention::direct_result(pass, pass.shape(ty))
}

pub(crate) fn return_value<level l>(pass: &mut Lowering<'_>, operand: Operand)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (named_by operand) × IsSized pass.old operand }
    ensures value { LowersStatement pass.old pass.new (Mir.return (operand_of operand)) }
    ensures exists { Stays pass.old pass.new }
{
    if !plain::return_value(pass, operand) {
        return_any(pass, operand);
    }
}

fn return_any<level l>(pass: &mut Lowering<'_>, operand: Operand)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (named_by operand) × IsSized pass.old operand }
    ensures value { LowersStatement pass.old pass.new (Mir.return (operand_of operand)) }
    ensures exists { Stays pass.old pass.new }
{
    match pass.result_address {
        Some(address) => return_by_address(pass, address, operand),
        None => return_in_registers(pass, operand),
    }
}

fn return_by_address<level l>(pass: &mut Lowering<'_>, address: Reg, operand: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasRegister pass.old.out address
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    ensures value {
        pass.old.result_address ≡ Some address
        → LowersStatement pass.old pass.new (Mir.return (operand_of operand))
    }
    ensures exists { Stays pass.old pass.new }
{
    let value = pass.value(operand);
    let to = place_for(pass, address, value);
    value::write(&mut pass.out, to, value);
    let values = pass.out.list_words(&[]);
    pass.out.end(Term::Return { values });
}

/// A value that is in the result's place names it as its home does, so that nothing is copied.
fn place_for(pass: &mut Lowering<'_>, address: Reg, value: Value) -> Addr
    requires { IsSet_ pass.old × HasRegister pass.old.out address × HasValue pass.old.out value }
    ensures value {
        AddressesIn pass.old.out pass.new.out result (λ _ regs. operand regs (Word.Reg address))
        ⊎ ((pass.new.out ≡ pass.old.out) × IsAtAnchor pass.old value result)
    }
    ensures based { is_based result ≡ true }
    ensures same { pass.new ≡ record pass.old { out = pass.new.out } }
    ensures exists { MakesAddress pass.old.out pass.new.out result }
{
    match at_anchor(pass.zone, value) {
        Some(home) => home,
        None => address::at(&mut pass.out, word(address)),
    }
}

fn at_anchor(zone: Zone, value: Value) -> Option<Addr>
    ensures {
        IfSome result λ home.
          (0 < zone.room)
          × (home ≡ at_base (Base.Reg zone.anchor) 0)
          × (value.source ≡ Source.Memory home)
    }
{
    let Source::Memory(home) = value.source else {
        return None;
    };
    match (home.base, home.index) {
        (Base::Reg { reg }, Index::None)
            if zone.room > 0 && reg.id == zone.anchor.id && home.disp == 0 => { Some(home) }
        _ => None,
    }
}

fn give_back(out: &mut Builder, passing: Passing, value: Value) -> Vec<Word>
    requires { HasValue out.old value × (passing ≢ Passing.Address) }
    ensures value { GivesBack out.old out.new (passing_from passing) value result }
    ensures count { length result ≡ length (result_places (passing_from passing)) }
    ensures exists { Grows out.old out.new × HasWords out.new result }
{
    match passing {
        Passing::Nothing => Vec::new(),
        Passing::Word => vec![value::read(out, value, Class::Int)],
        Passing::Float => vec![handing::float_word(out, value)],
        Passing::TwoWords => {
            let both = value::read_long(out, value);
            vec![both.low, both.high]
        }
        Passing::ManyWords(count) => value::read_words(out, value, count.min(7) as u32),
        Passing::Address => unreachable!(),
    }
}

fn return_in_registers<level l>(pass: &mut Lowering<'_>, operand: Operand)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (named_by operand) × IsSized pass.old operand }
    ensures value {
        pass.old.result_address ≡ None
        → LowersStatement pass.old pass.new (Mir.return (operand_of operand))
    }
    ensures exists { Stays pass.old pass.new }
{
    let passing = convention::direct_result(pass, pass.shape_of(operand));
    if let Passing::Address = passing {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    let value = pass.value(operand);
    let results = give_back(&mut pass.out, passing, value);
    let values = words::list_operands(&mut pass.out, &result_locations(passing), &results);
    pass.out.end(Term::Return { values });
}
