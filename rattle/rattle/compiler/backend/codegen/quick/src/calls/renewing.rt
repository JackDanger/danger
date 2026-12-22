// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of arguments, as they go out.

ghost { from Rattle.flat.specs.Adding use IsBits };
ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use CanPass, DatumExists, IsBacked, StaysListedWith
};
ghost { from Rattle.flat.specs.Internal.Invoking use ChangesSide, FindsSecond, Renews };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::data::{Datum, Form, Lowerer, Type};
use crate::fold::{self, bytes};
use flat_ir::*;
use x64_backend::Passing;

/// How many operations back a symbol's address or a number is worth using.
const NEARBY: u32 = 4;

#[inline(always)]
pub(super) fn second_word<level l>(l: &mut Lowerer, way: Passing, argument: Datum) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old argument × CanPass way argument.ty }
    ensures meaning { FindsSecond l.old l.new way argument result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if way == Passing::TwoWords {
        let second = l.word(argument, 1);
        renewed(l, second)
    } else {
        ANY
    }
}

/// A float that finds no register of its kind goes as a word.
#[inline(always)]
pub(super) fn on_side<level l>(l: &mut Lowerer, value: Value, ty: Type, suits: bool) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b value }
    requires sized { IsType ty }
    ensures meaning { ChangesSide l.old l.new value ty suits result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if ty.form == Form::Float && !suits {
        bytes::to_word(&mut l.b, value, ty.width())
    } else if !suits {
        renewed(l, value)
    } else {
        value
    }
}

/// A symbol or a number is made again, so that no way to the call has to pass the first one.
#[inline(always)]
fn renewed<level l>(l: &mut Lowerer, value: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b value }
    ensures meaning { Renews l.old l.new value result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if is_distant_symbol(&l.b, value) {
        let symbol = l.b.at(value).c;
        l.b.push(marker(Kind::Symbol, symbol, 0))
    } else if let Some(number) = distant_number(&l.b, value) {
        fold::constant(&mut l.b, number)
    } else {
        value
    }
}

#[inline(always)]
fn distant_number(b: &Builder, value: Value) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IfSome result λ number. IsBits b.now value number × (0 < value) }
{
    if value != ANY && b.position() - value > NEARBY {
        fold::bits(b, value)
    } else {
        None
    }
}

/// Its address costs less to make again than to keep until here.
#[inline(always)]
fn is_distant_symbol(b: &Builder, value: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures {
        let op = op_at (program_of b.now) value in
        IsTrue result → (op.kind ≡ Kinds.Symbol) × (op.x ≡ 0)
    }
{
    let op = b.at(value);
    op.kind == Kind::Symbol && op.x == 0 && b.position() - value > NEARBY
}
