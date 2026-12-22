// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Results of more than two words that come back in registers.

ghost {
  from Rattle.flat.specs.Internal.Calls use
    Settles, StoresBehind, Unpacks, ops_from, result_key, word_in, word_out
};
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, PartsExist, StaysListed
};
ghost { from Rattle.flat.specs.Internal.Lines use Pushed };
ghost { from Rattle.flat.specs.Internal.Types use IsType };
ghost { from Rattle.flat.specs.Open use count as count_of };
ghost { from Rattle.flat.types use data-Form as Form };

use crate::data::doubles::NO_DOUBLES;
use crate::data::{Datum, Form, Lowerer, Type, memory};
use crate::fold::address;
use flat_ir::*;

#[total]
fn register(index: u32) -> u8
    ensures { result ≡ result_key index }
{
    match index {
        0 => RAX,
        1 => RDX,
        2 => RCX,
        3 => RSI,
        4 => 7,
        5 => 8,
        _ => 9,
    }
}

/// Loads the value if it is in memory.
pub fn as_words<level l>(l: &mut Lowerer, value: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value × (16 < value.ty.size) }
    ensures meaning { Unpacks l.old l.new value result }
    ensures in_words { (result.ty.form ≡ Form.Words) × (result.ty.size ≡ value.ty.size) }
    ensures exists { StaysListed l.old l.new × PartsExist l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let in_words = value.ty.in_words();
    if value.ty.form != Form::Memory || value.at == NONE {
        return in_words.at(value.at);
    }
    let from = address::address(&l.b, value.at);
    in_words.at(memory::load_words(l, value.ty.size, from, NO_DOUBLES))
}

pub fn send(l: &mut Lowerer, value: Datum, count: u32)
    requires {
        IsBacked l.old
        × PartsExist l.old value
        × (value.ty.form ≡ Form.Words)
        × (count ≡ (value.ty.size + 7) / 8)
    }
    ensures pushes { Pushed l.old l.new (ops_from (word_out l.old value) 0 count) [] }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    for index in 0..count {
        let word = l.word(value, index);
        l.b.push(op(Kind::Outgoing, 8, register(index), 8, word, ANY));
    }
}

/// Gives the first of them.
pub fn take(l: &mut Lowerer, count: u32) -> Value
    requires { IsBacked l.old }
    ensures pushes { Pushed l.old l.new (ops_from word_in 0 count) [] }
    ensures first { (result ≡ count_of l.old.b) × (result + count ≤ 2 ^ 32) }
    ensures exists { StaysListed l.old l.new × (result + count ≤ length l.new.b.ops) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = l.b.position();
    for index in 0..count {
        l.b.push(op(Kind::Incoming, 8, register(index), 8, ANY, ANY));
    }
    first
}

/// Stores the words in the room, or in a new one.
pub fn settle<level l>(l: &mut Lowerer, ty: Type, words: Datum, room: Value) -> Datum
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × IsType ty
        × (ty.form ≡ Form.Memory)
        × (words.ty.form ≡ Form.Words)
        × PartsExist l.old words
        × ValueExists l.old.b room
    }
    ensures meaning { Settles l.old l.new ty words room result }
    ensures in_room { ¬ (room ≡ 0) → result.at ≡ room }
    ensures exists { StaysListed l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let place = if room == ANY { l.room(ty.size) } else { room };
    store_behind(l, place, words);
    ty.at(place)
}

fn store_behind<level l>(l: &mut Lowerer, pointer: Value, words: Datum)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b pointer
        × (words.ty.form ≡ Form.Words)
        × PartsExist l.old words
    }
    ensures meaning { StoresBehind l.old l.new pointer words }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let to = address::address(&l.b, pointer);
    memory::store_words(l, to, words);
}
