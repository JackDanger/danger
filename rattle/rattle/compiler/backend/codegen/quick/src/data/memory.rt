// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads, stores and copies of values.

ghost { from Rattle.flat.specs.Adding use IsBits };
ghost {
  from Rattle.flat.specs.Internal.Data use
    Copies, CopiesInPlace, IsFit, Loads, LoadsWord, LoadsWords, MovesPiece, SameLists, StoresAt,
    StoresInPlace, StoresWords, Transfers
};
ghost {
  from Rattle.flat.specs.Internal.Existing use AddressExists, GivesExisting, IsIndexed, ValueExists
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    DatumExists, IsBacked, IsInPlace, PartsExist, StaysListed, YieldsExisting
};
ghost { from Rattle.flat.specs.Internal.Types use IsType, is_scalar };
ghost { from Rattle.flat.types use data-Form as Form, data-Lowerer as Lowerer };
ghost { from Rattle.flat_ir.specs.TheConstants use NONE };
ghost { from Rattle.mir.types use operator-BulkOp as BulkOp };
ghost { from RattleLemmas.Tests use IsFalse };

use crate::builder::Builder;
use crate::data::doubles::{Doubles, NO_DOUBLES};
use crate::data::{Datum, Form, Lowerer, Type};
use crate::fold::{Address, address, bytes, vectors};
use crate::{calls, fold};
use flat_ir::*;
use limits::MAX_FLAT_PROMOTED_BYTES;
use object::{Runtime, Symbol};

pub const LONGEST_UNROLLED: u32 = 256;

/// With one side in the frame. With both, it is the largest object that may become variables.
const LONGEST_IN_PIECES: u64 = 128;

const LONGEST_AT_ONCE: u64 = 64;

#[inline(always)]
#[total]
pub fn in_memory(pointer: Value) -> Datum
    ensures { result ≡ record { ty = record { form = Form.Memory; size = 0 }; at = pointer } }
{
    Type {
        form: Form::Memory,
        size: 0,
    }
    .at(pointer)
}

/// Memory isn't copied.
#[inline(always)]
pub fn load<level l>(l: &mut Lowerer, ty: Type, from: Address, doubles: Doubles) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IsType ty × AddressExists l.old.b from }
    ensures loads { Loads l.old l.new ty from result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result × (result.ty ≡ ty) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    ty.at(match ty.form {
        Form::Float => address::load_float(&mut l.b, from, ty.width()),
        Form::Memory => address::pointer(&mut l.b, from),
        Form::Words => load_words(l, ty.size, from, doubles),
        _ => address::load(&mut l.b, from, ty.width(), ty.form == Form::Signed),
    })
}

pub fn load_words<level l>(l: &mut Lowerer, size: u32, from: Address, doubles: Doubles) -> u32
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b from }
    ensures lists { SameLists l.old l.new }
    ensures loads { LoadsWords l.old l.new size from result }
    ensures exists { StaysListed l.old l.new × (result + (size + 7) / 8 ≤ length l.new.words) }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = l.words.len();
    for index in 0..size / 8 {
        let at = address::advance(&mut l.b, from, (index * 8) as u64);
        let word = load_word(&mut l.b, at, has(doubles as u32, index));
        l.words.push(word);
    }

    let (mut word, mut done) = (ANY, size / 8 * 8);
    for _turn in 0..(size % 8).count_ones() {
        let width = widest(size - done);
        let at = address::advance(&mut l.b, from, done as u64);
        let part = address::load(&mut l.b, at, width, false);
        word = bytes::insert(&mut l.b, word, (done % 8) as u8, width, part, true);
        done += width as u32;
    }
    if size % 8 != 0 {
        l.words.push(word);
    }
    first
}

/// What reads the word as a float then finds it in a register for floats.
#[inline(always)]
fn load_word<level l>(b: &mut Builder, from: Address, is_double: bool) -> Value
where
    l >= 1,
    logic l
    requires { IsIndexed b.old × AddressExists b.old from }
    ensures loads {
        (it : Lowerer) → LoadsWord (record it { b = b.old }) (record it { b = b.new }) from result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_double {
        let float = address::load_float(b, from, 8);
        return bytes::to_word(b, float, 8);
    }
    address::load(b, from, 8, false)
}

#[inline(always)]
pub fn store<level l>(l: &mut Lowerer, to: Address, value: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value }
    ensures stores { StoresAt l.old l.new to value }
    ensures objects { StoresInPlace l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if value.ty.is_scalar() {
        address::store(&mut l.b, to, value.ty.width(), value.at);
    } else if value.at != NONE {
        store_bytes(l, to, value);
    }
}

fn store_bytes<level l>(l: &mut Lowerer, to: Address, value: Datum)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old × AddressExists l.old.b to × DatumExists l.old value × IsInPlace value
    }
    ensures stores {
        is_scalar value.ty.form ≡ false → ¬ (value.at ≡ NONE) → StoresAt l.old l.new to value
    }
    ensures objects {
        is_scalar value.ty.form ≡ false → ¬ (value.at ≡ NONE) → StoresInPlace l.old l.new to value
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let size = value.ty.size;
    if value.ty.form == Form::Memory {
        let from = address::address(&l.b, value.at);
        if (to.base, to.index, to.scale, to.offset)
            != (from.base, from.index, from.scale, from.offset)
        {
            let to = address::pointer(&mut l.b, to);
            let count = fold::constant(&mut l.b, size as u64);
            copy(l, to, value.at, count);
        }
        return;
    }
    store_words(l, to, value);
}

pub fn store_words<level l>(l: &mut Lowerer, to: Address, value: Datum)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × AddressExists l.old.b to
        × (value.ty.form ≡ Form.Words)
        × PartsExist l.old value
    }
    ensures stores { StoresWords l.old l.new to value }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let size = value.ty.size;
    for index in 0..size / 8 {
        let at = address::advance(&mut l.b, to, (index * 8) as u64);
        let word = l.word(value, index);
        address::store(&mut l.b, at, 8, word);
    }
    let mut done = size / 8 * 8;
    for _turn in 0..(size % 8).count_ones() {
        let width = widest(size - done);
        let word = l.word(value, size / 8);
        let part = bytes::extract(&mut l.b, word, (done % 8) as u8, width, false);
        let at = address::advance(&mut l.b, to, done as u64);
        address::store(&mut l.b, at, width, part);
        done += width as u32;
    }
}

pub fn copy<level l>(l: &mut Lowerer, to: Value, from: Value, count: Value)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b to
        × ValueExists l.old.b from
        × ValueExists l.old.b count
    }
    ensures copies { Copies l.old l.new to from count }
    ensures objects { IsFit l.old.b → CopiesInPlace l.old l.new to from count }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let Some(size) = fold::bits(&l.b, count) else {
        return shift(l, to, from, count);
    };
    if size > LONGEST_UNROLLED as u64 {
        shift(l, to, from, count);
    } else if goes_in_pieces(&l.b, to, from, size) {
        move_bytes(l, to, from, count, size as u32);
    } else {
        l.b.push(Op {
            d: size as u32,
            ..op(Kind::Copy, 16, 0, 8, to, from)
        });
    }
}

/// A `Copy` would keep an object in the frame from becoming variables.
fn goes_in_pieces(b: &Builder, to: Value, from: Value, size: u64) -> bool
    requires { IsIndexed b.now × ValueExists b.now to × ValueExists b.now from }
    ensures { IsFalse result → 16 ≤ size }
{
    let (one, other) = (is_in_frame(b, to), is_in_frame(b, from));
    size < 16
        || size <= LONGEST_IN_PIECES && (one || other)
        || size <= MAX_FLAT_PROMOTED_BYTES as u64 && one && other
}

fn is_in_frame(b: &Builder, pointer: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now pointer }
{
    let place = address::address(b, pointer);
    place.index == ANY && b.at(place.base).kind == Kind::Frame
}

fn move_bytes<level l>(l: &mut Lowerer, to: Value, from: Value, _count: Value, size: u32)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old × ValueExists l.old.b to × ValueExists l.old.b from × (size < 2 ^ 31)
    }
    ensures copies { IsBits l.old.b _count size → Copies l.old l.new to from _count }
    ensures objects { IsFit l.old.b → CopiesInPlace l.old l.new to from _count }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (target, source) = (address::address(&l.b, to), address::address(&l.b, from));
    let mut done = 0;
    while done < size {
        let width = (size - done).min(VECTOR_BYTES as u32);
        let from = address::advance(&mut l.b, source, done as u64);
        let to = address::advance(&mut l.b, target, done as u64);
        move_piece(l, to, from, width);
        done += width;
    }
}

fn move_piece<level l>(l: &mut Lowerer, to: Address, from: Address, size: u32)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × AddressExists l.old.b to × AddressExists l.old.b from }
    ensures moves { MovesPiece l.old l.new to from size }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if size == VECTOR_BYTES as u32 {
        let vector = vectors::load(&mut l.b, from);
        vectors::store(&mut l.b, to, vector);
    } else {
        let (first, form) = (load_words(l, size, from, NO_DOUBLES), Form::Words);
        store_words(l, to, Type { form, size }.at(first));
    }
}

/// The two ranges may overlap.
pub fn copy_over<level l>(l: &mut Lowerer, to: Value, from: Value, count: Value)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b to
        × ValueExists l.old.b from
        × ValueExists l.old.b count
    }
    ensures shifts { Transfers l.old l.new BulkOp.CopyBytes to from count }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let Some(size) = fold::bits(&l.b, count) else {
        return shift(l, to, from, count);
    };
    if size > LONGEST_AT_ONCE {
        shift(l, to, from, count);
    } else {
        move_at_once(l, to, from, count, size as u32);
    }
}

fn move_at_once<level l>(l: &mut Lowerer, to: Value, from: Value, _count: Value, size: u32)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b to × ValueExists l.old.b from }
    ensures shifts {
        IsBits l.old.b _count size → Transfers l.old l.new BulkOp.CopyBytes to from _count
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (target, source) = (address::address(&l.b, to), address::address(&l.b, from));
    move_piece(l, target, source, size);
}

/// The same, by a call.
pub fn shift<level l>(l: &mut Lowerer, to: Value, from: Value, count: Value)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b to
        × ValueExists l.old.b from
        × ValueExists l.old.b count
    }
    ensures shifts { Transfers l.old l.new BulkOp.CopyBytes to from count }
    ensures objects { CopiesInPlace l.old l.new to from count }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    calls::routine(l, Symbol::Runtime(Runtime::Copy), &[to, from, count], 0);
}

pub fn fill<level l>(l: &mut Lowerer, to: Value, byte: Value, count: Value)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b to
        × ValueExists l.old.b byte
        × ValueExists l.old.b count
    }
    ensures fills { Transfers l.old l.new BulkOp.FillBytes to byte count }
    ensures objects { CopiesInPlace l.old l.new to byte count }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    calls::routine(l, Symbol::Runtime(Runtime::Fill), &[to, byte, count], 0);
}

#[inline(always)]
#[total]
fn widest(left: u32) -> u8
    ensures { result ≡ cond (leb 4 left) 4 (min left 2) }
{
    if left >= 4 { 4 } else { left.min(2) as u8 }
}
