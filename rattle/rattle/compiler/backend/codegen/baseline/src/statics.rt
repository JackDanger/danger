// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static's initial bytes.
//!
//! A `dyn` or a generic function needs a table, which doesn't exist until the program starts. Its place
//! points to a slot, and the start code replaces that pointer with the slot's contents.

pub mod main_thunk;
mod rows;
mod strings;
mod tables;
mod writing;

ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.limits.specs.TheConstants use MAX_IMAGE_BYTES };
ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { from Rattle.mir.specs.Items use static_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.x64_backend.specs.Frames.Currents use HasFields };
ghost { from Rattle.x64_backend.specs.Rows use AreWritten };
ghost { use Rattle.x64_backend.specs.Statics as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from RattleLemmas.Sorting use IsPermutation };
ghost { from native.List use replicate };
ghost { use std.Option as maybe };

use crate::frame::shape_or_term;
use crate::refusal::Refusal;
use crate::statics::rows::row_in;
use crate::statics::strings::string_in;
use crate::statics::tables::Tables;
use base::ItemId;
use layout::{Kind, Layouts, ShapeId};
use limits::MAX_IMAGE_BYTES;
use mir::{Constant, Constants, Repeated, Static, Ty};
use object::{Contents, Data, Pointer, Rope, RopeBuilder, Symbol};
use recipes::Slots;

/// The numbers and pointers, in the order written. All other bytes are zeros.
#[derive(Drop)]
pub struct Writer {
    numbers: Vec<Number>,
    pointers: Vec<Pointer>,
}

/// The low `size` bytes of `bits`, `count` times in a row.
#[derive(Clone, Copy)]
pub struct Number {
    offset: u64,
    size: u32,
    count: u32,
    bits: u128,
}

impl Number {
    fn end(&self) -> Option<u64>
        ensures { IfSome result λ it. it ≡ self.now.offset + self.now.count * self.now.size }
    {
        self.offset
            .checked_add((self.count as u64).checked_mul(self.size as u64)?)
    }
}

/// What remains to write of an aggregate: these fields, and then its tag.
#[derive(Drop)]
struct Aggregate<'a> {
    offset: u64,
    shape: ShapeId,
    variant: u32,
    /// The index of the first of `fields`.
    index: u64,
    fields: Fields<'a>,
}

#[derive(Drop)]
enum Fields<'a> {
    Listed(Constants<'a>),
    Repeated(Copies<'a>),
}

#[derive(Drop)]
struct Copies<'a> {
    count: u64,
    element: Repeated<'a>,
}

impl<'a> Fields<'a> {
    fn next(&mut self) -> Option<Constant<'a>>
        ensures { spec.TakesField self.old result self.new }
    {
        match self {
            Fields::Listed(fields) => fields.next(),
            Fields::Repeated(copies) => {
                copies.count = copies.count.checked_sub(1)?;
                Some(copies.element.get())
            }
        }
    }
}

/// Whether a static can have this type.
pub fn can_store(ty: Ty, layouts: &Layouts<'_>) -> bool {
    let Some(shape) = layouts.shape(ty) else {
        return false;
    };
    let layout = layouts.layout(shape);
    layouts.terms_have_values() && layout.size() <= MAX_IMAGE_BYTES
}

/// Refuses if its type fails `can_store`, or its value doesn't fit it. If the slots have steps, the
/// static needs their startup recipe.
pub fn compile_static(
    item: &Static<'_>,
    layouts: &Layouts<'_>,
) -> Result<(Contents, Slots), Refusal>
    ensures has_values { OnOk result ((shapes_of layouts.now).terms_have_values ≡ true) }
    ensures slots { IfOk result λ it. spec.OnlyAsks it.1 }
    ensures compiled {
        IfOk result λ it.
          spec.IsStatic it.0
            (static_of item.now)
            (shapes_of layouts.now)
            (spec.static_needs (static_of item.now) it.1)
    }
{
    if !layouts.terms_have_values() {
        return Err(Refusal::LargeType);
    }

    let shape = shape_of(item.ty, layouts)?;
    let size = size_of(shape, layouts)?;
    let align = align_of(shape, layouts);
    if let Some(string) = string_in(layouts, &item.initial, size)? {
        let none = Slots::new();
        let has_tables = none.has_steps();
        let stored = contents(string, Vec::new(), item.writable, has_tables, size, align);
        return Ok((stored, none));
    }

    let tables = Tables::new(item.id, &item.initial)?;
    let (bytes, pointers) = match row_in(layouts, &tables, &item.initial, size)? {
        Some(row) => (row, Vec::new()),
        None => written(layouts, &tables, &item.initial, size)?,
    };
    let Tables { slots, .. } = tables;
    let has_tables = slots.has_steps();
    let stored = contents(bytes, pointers, item.writable, has_tables, size, align);
    Ok((stored, slots))
}

fn written(
    layouts: &Layouts<'_>,
    tables: &Tables,
    constant: &Constant<'_>,
    size: u64,
) -> Result<(RopeBuilder, Vec<Pointer>), Refusal>
    ensures size { IfOk result λ it. length it.0 ≡ size }
    ensures writes {
        IfOk result λ it.
          AreWritten
            (shapes_of layouts.now)
            (spec.holder_of tables.now)
            (constant_of constant.now)
            it.0 it.1
    }
{
    let mut writer = Writer::new();
    writer.write(layouts, tables, 0, constant)?;

    let Writer { numbers, pointers } = writer;
    Ok((bytes_of(numbers, size)?, pointers))
}

/// The address of the function's thunk. A pointer to the function points just past it.
pub fn descriptor(id: ItemId) -> Contents
    ensures { spec.IsDescriptor result id }
{
    let mut pointers = Vec::with_capacity(1);
    pointers.push(Pointer::new(0, Symbol::Thunk(id), 0));
    Contents::Constant(Data::from_rope(Rope::zeros(8), pointers, 8))
}

fn contents(
    bytes: RopeBuilder,
    pointers: Vec<Pointer>,
    writable: bool,
    has_tables: bool,
    size: u64,
    align: u64,
) -> Contents
    requires { length bytes ≡ size }
    ensures written {
        spec.HasWritten result writable size align (spec.as_written bytes pointers)
    }
    ensures variable { has_tables ≡ true → spec.IsVariable result }
{
    if has_tables {
        return Contents::Variable(Data::from_rope(bytes.finish(), pointers, align));
    }
    if !writable {
        return Contents::Constant(Data::from_rope(bytes.finish(), pointers, align));
    }
    if pointers.is_empty() && bytes.is_all_zeros() {
        return Contents::Zeroed(size, align);
    }
    Contents::Variable(Data::from_rope(bytes.finish(), pointers, align))
}

/// Refuses if two numbers overlap, or one passes the end.
fn bytes_of(mut numbers: Vec<Number>, size: u64) -> Result<RopeBuilder, Refusal>
    ensures size { IfOk result λ it. length it ≡ size }
    ensures bytes { IfOk result (spec.Shows numbers) }
{
    sort(&mut numbers);

    let mut out = RopeBuilder::with_capacity(numbers.len());
    for number in &numbers {
        skip_to(&mut out, number.offset)?;
        push_copies(&mut out, *number)?;
    }
    skip_to(&mut out, size)?;
    Ok(out)
}

fn sort(numbers: &mut Vec<Number>)
    ensures { IsPermutation numbers.old numbers.new }
{
    if !are_sorted(numbers) {
        numbers.sort_unstable_by_key(|it| it.offset);
    }
}

fn are_sorted(numbers: &[Number]) -> bool {
    let mut last = 0;
    for number in numbers {
        if number.offset < last {
            return false;
        }
        last = number.offset;
    }
    true
}

#[inline]
fn skip_to(out: &mut RopeBuilder, offset: u64) -> Result<(), Refusal>
    ensures len { OnOk result (length out.new ≡ offset) }
    ensures zeros { OnOk result (out.new ≡ out.old ++ replicate (offset - length out.old) 0) }
{
    let Some(gap) = (offset as usize).checked_sub(out.len()) else {
        return Err(Refusal::IllTyped);
    };
    out.push_zeros(gap);
    Ok(())
}

#[inline]
fn push_copies(out: &mut RopeBuilder, number: Number) -> Result<(), Refusal>
    ensures {
        OnOk result (out.new ≡ out.old ++ spec.copied_bytes number.size number.bits number.count)
    }
{
    for _ in 0..number.count {
        beyond(out.len() as u64, number.size as u64)?;
        push_number(out, number.size as u64, number.bits);
    }
    Ok(())
}

#[inline]
fn push_number(out: &mut RopeBuilder, size: u64, bits: u128)
    requires { length out.old + size < 2 ^ 64 }
    ensures { out.new ≡ out.old ++ spec.low_bytes size bits }
{
    let (mut left, mut rest) = (size, bits);
    while left > 0 {
        out.push((rest % 256) as u8);
        rest /= 256;
        left -= 1;
    }
}

fn shape_of(ty: Ty, layouts: &Layouts<'_>) -> Result<ShapeId, Refusal>
    ensures found { IfOk result λ it. (shapes_of layouts.now).shape (ty_of ty) ≡ maybe.some it }
    ensures current { IfOk result (IsCurrent layouts.now) }
{
    match shape_or_term(ty, layouts) {
        Ok(shape) => Ok(shape),
        Err(_) => Err(Refusal::LargeType),
    }
}

/// The same, for a type that has fields or elements.
fn aggregate_shape(ty: Ty, layouts: &Layouts<'_>) -> Result<ShapeId, Refusal>
    ensures found { IfOk result λ it. (shapes_of layouts.now).shape (ty_of ty) ≡ maybe.some it }
    ensures fields { IfOk result (HasFields layouts.now) }
{
    let shape = shape_of(ty, layouts)?;
    match layouts.kind(shape) {
        Kind::Scalar(_) | Kind::MaybeUninit => Err(Refusal::IllTyped),
        Kind::Array(_) | Kind::Simd(_) | Kind::Instance => Ok(shape),
    }
}

fn size_of(shape: ShapeId, layouts: &Layouts<'_>) -> Result<u64, Refusal>
    ensures { IfOk result λ it. it ≡ (shapes_of layouts.now).size shape }
{
    small(layouts.layout(shape).size())
}

fn align_of(shape: ShapeId, layouts: &Layouts<'_>) -> u64
    ensures { result ≡ (shapes_of layouts.now).align shape }
{
    layouts.layout(shape).align()
}

fn field_offset(
    layouts: &Layouts<'_>,
    shape: ShapeId,
    variant: u32,
    index: u64,
) -> Result<u64, Refusal>
    requires { HasFields layouts.now shape }
    ensures { IfOk result λ it. (shapes_of layouts.now).offset shape variant index ≡ maybe.some it }
{
    let Some(offset) = layouts.known_shape(shape).offset(variant, index) else {
        return Err(Refusal::IllTyped);
    };
    Ok(offset)
}

fn tag_number(layouts: &Layouts<'_>, shape: ShapeId, variant: u32) -> Option<u64>
    requires { HasFields layouts.now shape }
    ensures { (shapes_of layouts.now).tag_of_variant shape variant ≡ to_maybe result }
{
    layouts.known_shape(shape).tag_of_variant(variant)
}

fn tag_offset(layouts: &Layouts<'_>, shape: ShapeId) -> u64
    requires { HasFields layouts.now shape }
    ensures { result ≡ ((shapes_of layouts.now).tag shape).start }
{
    layouts.known_shape(shape).tag().offset()
}

fn tag_size(layouts: &Layouts<'_>, shape: ShapeId) -> u64
    requires { HasFields layouts.now shape }
    ensures { result ≡ ((shapes_of layouts.now).tag shape).size }
{
    layouts.known_shape(shape).tag().size()
}

fn beyond(offset: u64, more: u64) -> Result<u64, Refusal>
    ensures { IfOk result λ it. it ≡ offset + more }
{
    let Some(end) = offset.checked_add(more) else {
        return Err(Refusal::LargeStatic);
    };
    small(end)
}

fn small(n: u64) -> Result<u64, Refusal>
    ensures same { IfOk result λ it. it ≡ n }
    ensures fits { OnOk result (n ≤ MAX_IMAGE_BYTES) }
{
    if n > MAX_IMAGE_BYTES {
        return Err(Refusal::LargeStatic);
    }
    Ok(n)
}
