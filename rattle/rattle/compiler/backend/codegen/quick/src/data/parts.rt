// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields, variants and elements of values.

ghost {
  from Rattle.flat.specs.Internal.Aggregates use
    AddsField, AddsTag, Constructs, Decodes, IsOnlyByte, Nests, Puts, Gathers, Repeats, Rereads,
    Spreads, SpreadsKnown, TakesBytes, TakesPart, TestsKey, WidensIf, variant_for
};
ghost { from Rattle.flat.specs.Internal.Existing use LabelExists, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow, KeepsFlowIf, MayJump };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    BytesExist, DatumExists, IsBacked, ScalarExists, StaysListed, StaysListedWith, WholeExists,
    YieldsExisting
};
ghost { from Rattle.flat.specs.Internal.Types use FindsStride, IsType, is_scalar };
ghost { from Rattle.flat.types use data-Form as Form };
ghost { from Rattle.flat_ir.specs.Operators use is_width };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use some };

use super::LARGEST_VECTOR;
use crate::data::chains::is_too_long;
use crate::data::counting::{count_tags, run_of};
use crate::data::doubles::{Doubles, NO_DOUBLES};
use crate::data::vectors::TWO_WORDS;
use crate::data::{Datum, EMPTY, Form, Lowerer, Type, WORD, memory};
use crate::fold;
use crate::fold::{address, bytes, choices};
use crate::scalars::long;
use flat_ir::*;
use layout::{Layouts, Shape, ShapeId, Tag};

/// Whether a field of this type fits at this offset. Only memory has memory in it.
#[inline(always)]
#[total]
fn is_inside(offset: u32, field: Type, whole: Type) -> bool
    ensures fits { IsTrue result → offset + field.size ≤ whole.size }
    ensures nests { IsTrue result → Nests field whole }
{
    field.size <= whole.size
        && offset <= whole.size - field.size
        && (!matches!(field.form, Form::Memory) || matches!(whole.form, Form::Memory))
}

#[inline(always)]
#[total]
fn is_in_words(offset: u32, field: Type, whole: Type) -> bool
    ensures fits { IsTrue result → (whole.form ≡ Form.Words) × (offset + field.size ≤ whole.size) }
    ensures nests { IsTrue result → Nests field whole }
{
    matches!(whole.form, Form::Words) && is_inside(offset, field, whole)
}

/// Up to eight bytes of some words, extended as in `extract`.
fn bytes_of<level l>(
    l: &mut Lowerer,
    whole: Datum,
    offset: u32,
    width: u8,
    is_signed: bool,
) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × BytesExist l.old whole offset width }
    ensures meaning { TakesBytes l.old l.new whole offset width is_signed result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (first, start) = (l.word(whole, offset / 8), (offset % 8) as u8);
    if start + width <= 8 {
        return if width == 8 {
            first
        } else {
            bytes::extract(&mut l.b, first, start, width, is_signed)
        };
    }
    let lower = bytes::extract(&mut l.b, first, start, 8 - start, false);
    let upper = l.word(whole, offset / 8 + 1);
    let both = bytes::insert(&mut l.b, lower, 8 - start, start + width - 8, upper, true);
    bytes::extend(&mut l.b, both, width, is_signed)
}

/// A field. Memory isn't copied.
pub fn part<level l>(
    l: &mut Lowerer,
    whole: Datum,
    offset: u32,
    ty: Type,
    doubles: Doubles,
) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × WholeExists l.old whole × IsType ty }
    ensures meaning { TakesPart l.old l.new whole offset ty result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures scalar { IsTrue (is_scalar ty.form) → ValueExists l.new.b result.at }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if whole.ty.form == Form::Memory && whole.at != NONE {
        let start = address::address(&l.b, whole.at);
        let from = address::advance(&mut l.b, start, offset as u64);
        return memory::load(l, ty, from, doubles);
    } else if !is_in_words(offset, ty, whole.ty) {
        return WORD.at(l.decline());
    } else if ty.is_scalar() {
        let word = bytes_of(l, whole, offset, ty.width(), ty.form == Form::Signed);
        return ty.at(if ty.form == Form::Float {
            bytes::to_float(&mut l.b, word, ty.width())
        } else {
            word
        });
    } else if offset % 8 == 0 {
        return ty.at(whole.at.saturating_add(offset / 8));
    }

    let first = l.words.len();
    for index in 0..ty.size.div_ceil(8) {
        let word = bytes_of(
            l,
            whole,
            offset + index * 8,
            (ty.size - index * 8).min(8) as u8,
            false,
        );
        l.words.push(word);
    }
    ty.at(first)
}

/// The value's bytes, as another type.
pub fn reread<level l>(l: &mut Lowerer, value: Datum, ty: Type) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value × IsType ty }
    ensures meaning { Rereads l.old l.new value ty result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !value.ty.is_scalar() {
        return part(l, value, 0, ty, NO_DOUBLES);
    }
    let word = bytes::to_word(&mut l.b, value.at, value.ty.width());
    let words = Type {
        form: Form::Words,
        size: value.ty.size,
    };
    let first = l.words.push(word);
    part(l, words.at(first), 0, ty, NO_DOUBLES)
}

#[inline(always)]
pub fn add_field(l: &mut Lowerer, offset: u32, field: Datum)
    requires { IsBacked l.old × DatumExists l.old field }
    ensures meaning { AddsField l.old l.new offset field }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if field.ty.size == 0 || field.at == NONE {
        return;
    }
    let mut position = l.fields.len();
    l.fields.push((offset, field));
    for _turn in 0..position {
        if l.fields.item(position - 1).0 < offset {
            break;
        }
        l.fields.put(position, l.fields.item(position - 1));
        position -= 1;
    }
    l.fields.put(position, (offset, field));
}

pub fn add_tag<level l>(l: &mut Lowerer, shape: &Shape, variant: u32)
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { AddsTag l.old l.new shape.now variant }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let tag = shape.tag();
    if tag.size() > 0
        && let Some(number) = shape.tag_of_variant(variant)
    {
        if !is_readable(tag) {
            l.is_supported = false;
            return;
        }
        let number = fold::constant(&mut l.b, number);
        add_field(
            l,
            low(tag.offset()),
            Type {
                form: Form::Unsigned,
                size: low(tag.size()),
            }
            .at(number),
        );
    }
}

/// Puts the fields together. Memory goes in `room`, unless that is `ANY`.
pub fn construct<level l>(l: &mut Lowerer, ty: Type, room: Value) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IsType ty × ValueExists l.old.b room }
    ensures meaning { Constructs l.old l.new ty room result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let mut at = l.words.len();
    l.is_supported &= !ty.is_scalar() && at <= NONE - LARGEST_VECTOR / 8;
    if !l.is_supported {
        return EMPTY.at(NONE);
    }
    if ty.form == Form::Memory {
        at = if room == ANY { l.room(ty.size) } else { room };
    } else {
        for _turn in 0..ty.size.div_ceil(8) {
            l.words.push(ANY);
        }
    }

    for position in 0..l.fields.len() {
        let (offset, field) = l.fields.item(position);
        l.is_supported &= is_inside(offset, field.ty, ty);
        if !l.is_supported {
            break;
        } else if ty.form == Form::Memory {
            let start = address::address(&l.b, at);
            let to = address::advance(&mut l.b, start, offset as u64);
            memory::store(l, to, field);
        } else if field.ty.is_scalar() {
            let word = bytes::to_word(&mut l.b, field.at, field.ty.width());
            put(l, at as u64 * 8 + offset as u64, field.ty.width(), word);
        } else {
            for index in 0..field.ty.size.div_ceil(8) {
                let word = l.word(field, index);
                put(
                    l,
                    (at as u64 + index as u64) * 8 + offset as u64,
                    (field.ty.size - index * 8).min(8) as u8,
                    word,
                );
            }
        }
    }
    l.fields.clear();
    ty.at(at)
}

/// Nothing has been put above these bytes yet.
#[inline(always)]
fn put<level l>(l: &mut Lowerer, offset: u64, width: u8, value: Value)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b value
        × (width ≤ 8)
        × (offset + width ≤ 8 * length l.old.words)
        × (offset < 8 * length l.old.words)
        × (offset + 8 < 8 * 2 ^ 32)
    }
    ensures meaning { Puts l.old l.new offset width value }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (index, start) = ((offset / 8) as u32, (offset % 8) as u8);
    if start == 0 {
        l.words.put(index, value);
        return;
    }
    let word = bytes::insert(
        &mut l.b,
        l.words.item(index),
        start,
        width.min(8 - start),
        value,
        true,
    );
    l.words.put(index, word);
    if start + width > 8 {
        let rest = bytes::extract(&mut l.b, value, 8 - start, start + width - 8, false);
        l.words.put(index + 1, rest);
    }
}

#[inline(always)]
#[total]
fn is_readable(tag: Tag) -> bool
    ensures { IsTrue result → (tag.offset < 2 ^ 32) × IsTrue (is_width tag.size) }
{
    tag.offset() >> 32 == 0 && matches!(tag.size(), 1 | 2 | 4 | 8)
}

fn only_variant(shape: &Shape) -> u32
    ensures { (variant : _) → variant_for shape.now 0 ≡ some variant → result ≡ variant }
{
    match shape.variant_of_tag(0) {
        Some(variant) => variant,
        // An enum with no variant has no value.
        None => 0,
    }
}

/// The whole may be in memory whatever its size.
pub fn variant<level l>(l: &mut Lowerer, whole: Datum, shape: &Shape) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × WholeExists l.old whole }
    ensures meaning { Decodes l.old l.new whole shape.now result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (tag, count) = (shape.tag(), shape.variant_count());
    if tag.size() == 0 {
        return fold::constant(&mut l.b, only_variant(shape) as u64);
    } else if !is_readable(tag) {
        return l.decline();
    } else if is_too_long(&l.b, shape) {
        return l.decline();
    }

    let ty = Type {
        form: Form::Unsigned,
        size: low(tag.size()),
    };
    let (word, width) = (
        part(l, whole, low(tag.offset()), ty, NO_DOUBLES).at,
        ty.width().max(4),
    );
    if let Some((run, bytes)) = run_of(shape, ty.width()) {
        return count_tags(&mut l.b, word, bytes, run, shape.untagged());
    }

    // Start from the variant with no tag, and pick whichever matches. A test of the result folds
    // into a test of the tag.
    let otherwise = shape.untagged().unwrap_or(count) as u64;
    let mut found = fold::constant(&mut l.b, otherwise);
    for variant in 0..count {
        let Some(number) = shape.tag_of_variant(variant) else {
            continue;
        };
        let number = fold::constant(&mut l.b, number);
        if count == 2 {
            return bytes::compare(
                &mut l.b,
                if variant == 1 { EQUAL } else { NOT_EQUAL },
                width,
                word,
                number,
            );
        }
        let matches = bytes::equals(&mut l.b, width, word, number);
        let own = fold::constant(&mut l.b, variant as u64);
        found = bytes::select(&mut l.b, matches, own, found);
    }
    choices::note(&mut l.b, found);
    found
}

/// The distance between an array's elements, or zero if it has none.
pub fn stride<level l>(l: &mut Lowerer, layouts: &Layouts<'_>, array: ShapeId) -> u64
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { FindsStride layouts.now l.old l.new array result }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match layouts.kind(array) {
        layout::Kind::Array(count) | layout::Kind::Simd(count) => layouts.layout(array).size()
            / count.max(1),
        _ => l.decline() as u64,
    }
}

pub fn repeat<level l>(l: &mut Lowerer, ty: Type, element: Datum, room: Value) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IsType ty × DatumExists l.old element × ValueExists l.old.b room }
    ensures meaning { Repeats l.old l.new ty room element result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if are_few_words(l, ty, element) {
        return gather(l, ty, element, room);
    } else if ty.form == Form::Memory {
        let start = if room == ANY { l.room(ty.size) } else { room };
        spread_or_fill(l, start, ty.size, element);
        return ty.at(start);
    } else if element.ty.form == Form::Memory {
        return WORD.at(l.decline());
    } else if ty.size <= element.ty.size {
        return gather(l, ty, element, room);
    }
    let wide = widened(l, ty.size, element);
    gather(l, ty, wide, room)
}

/// Whether a store for each does better than a loop or a fill.
fn are_few_words(l: &Lowerer, ty: Type, element: Datum) -> bool
    requires { IsBacked l.now × DatumExists l.now element }
    ensures { IsTrue result → IsTrue (is_scalar element.ty.form) }
{
    element.ty.is_scalar()
        && element.ty.size == 8
        && ty.size <= LARGEST_VECTOR
        && only_byte(l, element).is_none()
}

fn gather<level l>(l: &mut Lowerer, ty: Type, element: Datum, room: Value) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IsType ty × DatumExists l.old element × ValueExists l.old.b room }
    ensures meaning { Gathers l.old l.new ty room element result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    // Elements may have no bytes.
    let stride = element.ty.size;
    for index in 0..ty.size / stride.max(1) {
        add_field(l, index * stride, element);
    }
    construct(l, ty, room)
}

fn spread_or_fill<level l>(l: &mut Lowerer, start: Value, size: u32, element: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b start × DatumExists l.old element }
    ensures meaning { SpreadsKnown l.old l.new start size element }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !element.ty.is_byte() {
        return spread(l, start, size, element);
    }
    let count = fold::constant(&mut l.b, size as u64);
    memory::fill(l, start, element.at, count);
}

fn spread<level l>(l: &mut Lowerer, start: Value, size: u32, element: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b start × DatumExists l.old element }
    ensures meaning { Spreads l.old l.new start size element }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !element.ty.is_scalar() && element.at == NONE {
        return;
    } else if element.ty.size == size {
        let to = address::address(&l.b, start);
        return memory::store(l, to, element);
    }
    let wide = widened(l, size, element);
    fill_or_store(l, start, size, wide);
}

/// Whether copies of it fill a word.
fn tiles_word(ty: Type) -> bool
    requires { IsType ty }
    ensures {
        IsTrue result
        → (IsTrue (is_scalar ty.form) ⊎ (ty.form ≡ Form.Words))
          × ((ty.size ≡ 1) ⊎ (ty.size ≡ 2) ⊎ (ty.size ≡ 4) ⊎ (ty.size ≡ 8))
    }
{
    matches!(ty.size, 1 | 2 | 4 | 8)
}

/// As many copies of a small value as fill a word, if the array is whole words.
fn widened<level l>(l: &mut Lowerer, size: u32, element: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old element }
    ensures meaning { WidensIf l.old l.new size element result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !tiles_word(element.ty) || size % 8 != 0 {
        return element;
    }
    let mut width = element.ty.size as u8;
    let mut word = if element.ty.is_scalar() {
        bytes::to_word(&mut l.b, element.at, width)
    } else {
        l.word(element, 0)
    };
    while width < 8 {
        word = bytes::insert(&mut l.b, word, width, width, word, true);
        width *= 2;
    }
    WORD.at(word)
}

fn fill_or_store<level l>(l: &mut Lowerer, start: Value, size: u32, element: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b start × DatumExists l.old element }
    ensures meaning { Spreads l.old l.new start size element }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let Some(only) = only_byte(l, element) else {
        return store_each(l, start, size, element);
    };
    let byte = fold::constant(&mut l.b, only);
    let count = fold::constant(&mut l.b, size as u64);
    memory::fill(l, start, byte, count);
}

/// The byte that all of a constant consists of.
fn only_byte(l: &Lowerer, element: Datum) -> Option<u64>
    requires { IsBacked l.now × DatumExists l.now element }
    ensures { IfSome result λ n. (n < 256) × IsOnlyByte l.now.b element n }
{
    if !element.ty.is_scalar() || element.ty.form == Form::Float {
        return None;
    }
    let bits = fold::bits(&l.b, element.at)?;
    let low = bits % 0x100;
    let is_only = match element.ty.size {
        1 => true,
        2 => bits % 0x1_0000 == low * 0x0101,
        4 => bits % 0x1_0000_0000 == low * 0x0101_0101,
        _ => bits == low * 0x0101_0101_0101_0101,
    };
    if is_only { Some(low) } else { None }
}

fn store_each<level l>(l: &mut Lowerer, start: Value, size: u32, element: Datum)
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b start × DatumExists l.old element }
    ensures meaning { Spreads l.old l.new start size element }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let (done, again) = (l.b.variable(false), l.b.label());
    let zero = fold::constant(&mut l.b, 0);
    l.b.set(done, zero, false);
    l.b.start_loop(again);
    let offset = l.b.get(done);
    let first = address::address(&l.b, start);
    let to = address::index(&mut l.b, first, offset, 1);
    memory::store(l, to, element);

    let (step, end) = (
        fold::constant(&mut l.b, element.ty.size as u64),
        fold::constant(&mut l.b, size as u64),
    );
    let next = l.b.push(op(Kind::Alu, 4, ADD, 4, offset, step));
    l.b.set(done, next, false);
    l.b.branch(BELOW, 4, next, end, again);
    l.b.end_loop(again);
}

/// Goes to `next` unless the number is this key, or to `taken` if it is and more keys follow.
#[inline(always)]
pub fn test_key<level l>(
    l: &mut Lowerer,
    tested: Datum,
    key: u128,
    is_last: bool,
    taken: Label,
    next: Label,
)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × DatumExists l.old tested
        × LabelExists l.old.b taken
        × LabelExists l.old.b next
    }
    ensures meaning { TestsKey l.old l.new tested key is_last taken next }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlowIf l.old.b l.new.b λ flow. MayJump flow taken × MayJump flow next }
{
    if tested.ty.is_scalar() {
        test_word(l, tested, key, is_last, taken, next);
    } else if tested.ty == TWO_WORDS {
        long::test_key(l, tested, key, is_last, taken, next);
    } else {
        l.decline();
    }
}

#[inline(always)]
fn test_word<level l>(
    l: &mut Lowerer,
    tested: Datum,
    key: u128,
    is_last: bool,
    taken: Label,
    next: Label,
)
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ScalarExists l.old tested
        × LabelExists l.old.b taken
        × LabelExists l.old.b next
    }
    ensures meaning { TestsKey l.old l.new tested key is_last taken next }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlowIf l.old.b l.new.b λ flow. MayJump flow taken × MayJump flow next }
{
    let width = tested.ty.width();
    l.is_supported &= key <= mask(width) as u128;
    let bits = extended(
        (key % 0x1_0000_0000_0000_0000) as u64,
        width,
        tested.ty.form == Form::Signed,
    );
    let (word, width, bits) = bytes::plain_key(&l.b, tested.at, width.max(4), bits);
    let key = fold::constant(&mut l.b, bits);
    let (condition, label) = if is_last {
        (NOT_EQUAL, next)
    } else {
        (EQUAL, taken)
    };
    l.b.branch(condition, width, word, key, label);
}
