// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads and stores.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, ty_of };
ghost { from Rattle.to_mid.specs.Internal.Code use Instructions, Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, HasAddress, HasRegister, HasValue, IsSet as IsSet_, Knows, MakesAddress, Stays, named_by,
    named_by_place
};
ghost { from Rattle.to_mid.specs.Internal.Moves use mentions };
ghost { from Rattle.to_mid.specs.Internal.Operands use StoresOperand };
ghost { from Rattle.to_mid.specs.Internal.Places use Addresses, is_based, loading, pausing };
ghost { from Rattle.to_mid.specs.Internal.Places.Accesses use IsClearOf, LoadsAny, LoadsApart };
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement, is_open };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use address_in };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::{Builder, Word, number};
use crate::function::Lowering;
use crate::place::address;
use crate::place::tag::width_of_size;
use crate::value::{Source, Value};
use crate::{Declined, value};
use layout::{Layouts, ShapeId};
use machine::Width;
use mid::{Addr, Base, Index, Inst, Reg};
use mir::{Local, Operand, Place, Ty};

pub(crate) fn load<level l>(pass: &mut Lowering<'_>, local: Local, place: Place<'_>)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc local) × Knows pass.old (named_by_place place) }
    ensures value {
        LowersStatement pass.old pass.new (Mir.assign local (Mir.load (place_of place)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    load_apart(pass, local, found.0);
}

pub(crate) fn load_any(pass: &mut Lowering<'_>, local: Local, address: Addr)
    requires { IsSet_ pass.old × HasAddress pass.old.out address × Knows pass.old (suc local) }
    ensures value { LoadsAny pass.old pass.new local address }
    ensures exists { Stays pass.old pass.new }
{
    let home = pass.home(local);
    let from = clear_of(&mut pass.out, home, address);
    pass.set(local, Value::new(Source::Memory(from), home.size));
}

/// No pointer reaches a local's home.
fn load_apart(pass: &mut Lowering<'_>, local: Local, address: Addr)
    requires { IsSet_ pass.old × HasAddress pass.old.out address × Knows pass.old (suc local) }
    ensures value { LoadsApart pass.old pass.new local address }
    ensures exists { Stays pass.old pass.new }
{
    let home = pass.home(local);
    let from = clear_of(&mut pass.out, home, address);
    let loaded = Value::new(Source::Memory(from), home.size);
    value::assign_apart(&mut pass.out, home, loaded);
}

/// The same address, said without the home's registers.
fn clear_of(out: &mut Builder, home: Value, address: Addr) -> Addr
    requires { HasValue out.old home × HasAddress out.old address }
    ensures clear { IsClearOf out.new home result }
    ensures same {
        is_based address ≡ true → Addresses out.old out.new result λ regs. address_in regs address
    }
    ensures exists { MakesAddress out.old out.new result }
{
    if is_clear_of(out, home, address) {
        return address;
    }

    let pointer = address::pointer(out, address);
    address::at(out, pointer)
}

fn is_clear_of(out: &Builder, home: Value, address: Addr) -> bool
    requires { HasValue out.now home × HasAddress out.now address }
    ensures { IsTrue result → IsClearOf out.now home address }
{
    let Source::Pieces(run) = home.source else {
        return true;
    };
    for index in 0..run.len {
        if mentions(address, value::piece(out, run, index).reg) {
            return false;
        }
    }
    true
}

pub(crate) fn store<level l>(pass: &mut Lowering<'_>, place: Place<'_>, operand: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (named_by_place place)
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    ensures value {
        LowersStatement pass.old pass.new (Mir.store (place_of place) (operand_of operand))
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    store_any(pass, found.0, operand);
}

fn store_any(pass: &mut Lowering<'_>, address: Addr, operand: Operand)
    requires {
        IsSet_ pass.old
        × HasAddress pass.old.out address
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    ensures value { StoresOperand pass.old pass.new address operand }
    ensures exists { Stays pass.old pass.new }
{
    let value = pass.value(operand);
    value::write_apart(&mut pass.out, address, value);
}

pub(crate) fn address_of<level l>(pass: &mut Lowering<'_>, local: Local, place: Place<'_>)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc local) × Knows pass.old (named_by_place place) }
    ensures value {
        LowersStatement pass.old pass.new (Mir.assign local (Mir.address_of (place_of place)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };
    pass.out.push(Inst::Lea {
        dst: Reg { id: local },
        addr: found.0,
    });
}

/// MIR takes a step before it uses a place of such a type, and the proof needs Mid to keep up.
pub(crate) fn pause_for(out: &mut Builder, root: Ty)
    ensures value { Writes out.old out.new (Instructions (pausing (is_open (ty_of root)))) }
    ensures exists { Grows out.old out.new }
{
    if let Ty::Term(_) = root {
        out.push(Inst::Nop);
    }
}

pub(crate) fn load_into(out: &mut Builder, dst: Reg, width: Option<Width>, addr: Addr)
    requires { HasRegister out.old dst × HasAddress out.old addr }
    ensures value { Writes out.old out.new (Instructions [ loading dst width addr ]) }
    ensures exists { Grows out.old out.new }
{
    out.push(loading(dst, width, addr));
}

fn mentions(address: Addr, own: Reg) -> bool
    ensures { result ≡ mentions address own.id }
{
    let in_base = match address.base {
        Base::Reg { reg } => reg.id == own.id,
        Base::Area => false,
    };
    match address.index {
        Index::Scaled { reg, .. } => in_base || reg.id == own.id,
        Index::None => in_base,
    }
}

fn loading(dst: Reg, width: Option<Width>, addr: Addr) -> Inst
    ensures { result ≡ loading dst width addr }
{
    match width {
        Some(w) => Inst::Load { w, dst, addr },
        None => Inst::Move {
            dst,
            src: number(0),
        },
    }
}
