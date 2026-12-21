// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walks a constant, and records its numbers and pointers.

ghost { from Rattle.mir.specs.Constants use constant_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir.specs.Parts use without_fields };
ghost { from Rattle.stack.specs.Stack use on_top };
ghost { from Rattle.x64_backend.specs.Frames.Currents use HasFields };
ghost { use Rattle.x64_backend.specs.Statics as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { use Rattle.x64_refinement.specs.Internal.Statics as refinement };
ghost { use RattleLanguage.Syntax as syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { use std.Option as maybe };

use crate::refusal::Refusal;
use crate::statics::tables::Tables;
use crate::statics::{
    Aggregate, Copies, Fields, Number, Writer, aggregate_shape, beyond, field_offset, shape_of,
    size_of, small, tag_number, tag_offset, tag_size,
};
use base::ItemId;
use layout::{Layouts, ShapeId};
use mir::{Constant, List, TermIndex, Ty};
use object::{Pointer, Symbol};
use stack::Stack;

impl Writer {
    pub(super) fn new() -> Writer
        ensures { spec.written_of result ≡ refinement.nothing_written }
    {
        Writer {
            numbers: Vec::new(),
            pointers: Vec::new(),
        }
    }

    pub(super) fn write(
        &mut self,
        layouts: &Layouts<'_>,
        tables: &Tables,
        offset: u64,
        constant: &Constant<'_>,
    ) -> Result<(), Refusal>
        ensures writes {
            OnOk result (
              spec.Writes
                (shapes_of layouts.now)
                (spec.holder_of tables.now)
                self.old self.new
                (constant_of constant.now)
                offset)
        }
    {
        let mut begun = Stack::new();
        if let Some(outermost) = self.begin(layouts, tables, offset, constant)? {
            begun.push(outermost);
        }

        while let Some(mut aggregate) = begun.pop() {
            if let Some(inner) = self.go_on(layouts, tables, &mut aggregate)? {
                begun.push(aggregate);
                begun.push(inner);
            }
        }
        Ok(())
    }

    /// Writes the constant, or returns it unwritten if it has fields to write.
    fn begin<'a>(
        &mut self,
        layouts: &Layouts<'_>,
        tables: &Tables,
        offset: u64,
        constant: &Constant<'a>,
    ) -> Result<Option<Aggregate<'a>>, Refusal>
        ensures fields { IfOk result λ it. IfSome it λ whole. HasFields layouts.now whole.shape }
        ensures writes {
            IfOk result λ it. (last : _)
              → spec.FinishesAll
                  (shapes_of layouts.now)
                  (spec.holder_of tables.now)
                  self.new last
                  (on_top it [])
              → spec.Writes
                  (shapes_of layouts.now)
                  (spec.holder_of tables.now)
                  self.old last
                  (constant_of constant.now)
                  offset
        }
    {
        if let Some(number) = repeated_number(layouts, offset, constant)? {
            self.write_copies(number);
            return Ok(None);
        }

        match constant {
            Constant::Scalar(ty, bits) => self.write_scalar(layouts, tables, offset, *ty, *bits)?,
            Constant::Static(id, addend) => {
                self.write_static(layouts, tables, offset, *id, *addend)?
            }
            Constant::Table(witness) => self.write_vtable(layouts, tables, offset, *witness)?,
            Constant::Function(id, arguments) => {
                self.write_function(layouts, tables, offset, id, arguments)?
            }
            Constant::Aggregate(ty, variant, fields) => {
                return Ok(Some(Aggregate {
                    offset,
                    shape: aggregate_shape(*ty, layouts)?,
                    variant: *variant,
                    index: 0,
                    fields: Fields::Listed(fields.clone()),
                }));
            }
            // Checking arrays of one element too would be quadratic in how deep they nest.
            Constant::Repeat(_, count, _) if *count > 1 && is_zero(layouts, constant)? => {}
            Constant::Repeat(ty, count, element) => {
                return Ok(Some(Aggregate {
                    offset,
                    shape: aggregate_shape(*ty, layouts)?,
                    variant: 0,
                    index: 0,
                    fields: Fields::Repeated(Copies {
                        count: *count,
                        element: element.copy(),
                    }),
                }));
            }
        }
        Ok(None)
    }

    /// Writes fields up to the first aggregate, which it returns unwritten. After the last field, it
    /// writes the tag.
    fn go_on<'a>(
        &mut self,
        layouts: &Layouts<'_>,
        tables: &Tables,
        aggregate: &mut Aggregate<'a>,
    ) -> Result<Option<Aggregate<'a>>, Refusal>
        requires { HasFields layouts.now aggregate.old.shape }
        ensures fields {
            IfOk result λ it.
              IfSome it λ inner.
                HasFields layouts.now inner.shape × HasFields layouts.now aggregate.new.shape
        }
        ensures writes {
            IfOk result λ it. (last : _)
              → spec.FinishesAll
                  (shapes_of layouts.now)
                  (spec.holder_of tables.now)
                  self.new last
                  (spec.left it aggregate.new)
              → spec.Finishes
                  (shapes_of layouts.now)
                  (spec.holder_of tables.now)
                  self.old last aggregate.old
        }
    {
        while let Some(field) = aggregate.fields.next() {
            let inside = field_offset(
                layouts,
                aggregate.shape,
                aggregate.variant,
                aggregate.index,
            )?;
            let place = beyond(aggregate.offset, inside)?;
            aggregate.index = beyond(aggregate.index, 1)?;

            if let Some(inner) = self.begin(layouts, tables, place, &field)? {
                return Ok(Some(inner));
            }
        }
        self.write_tag(
            layouts,
            aggregate.offset,
            aggregate.shape,
            aggregate.variant,
        )?;
        Ok(None)
    }

    fn write_scalar(
        &mut self,
        layouts: &Layouts<'_>,
        tables: &Tables,
        offset: u64,
        ty: Ty,
        bits: u128,
    ) -> Result<(), Refusal>
        ensures writes {
            OnOk result (
              spec.Writes
                (shapes_of layouts.now)
                (spec.holder_of tables.now)
                self.old self.new
                (syntax.scalar_constant (ty_of ty) bits)
                offset)
        }
    {
        if bits == 0 {
            return Ok(());
        }

        let shape = shape_of(ty, layouts)?;
        let size = size_of(shape, layouts)?;
        self.write_number(offset, size, bits)?;
        Ok(())
    }

    fn write_static(
        &mut self,
        layouts: &Layouts<'_>,
        tables: &Tables,
        offset: u64,
        id: ItemId,
        addend: u64,
    ) -> Result<(), Refusal>
        ensures writes {
            OnOk result (
              spec.Writes
                (shapes_of layouts.now)
                (spec.holder_of tables.now)
                self.old self.new
                (syntax.static_constant id addend)
                offset)
        }
    {
        self.write_pointer(offset, Symbol::Static(id), small(addend)?);
        Ok(())
    }

    fn write_function(
        &mut self,
        layouts: &Layouts<'_>,
        tables: &Tables,
        offset: u64,
        id: &ItemId,
        arguments: &List<'_, TermIndex>,
    ) -> Result<(), Refusal>
        ensures writes {
            OnOk result (
              spec.Writes
                (shapes_of layouts.now)
                (spec.holder_of tables.now)
                self.old self.new
                (syntax.function_constant id.now arguments.now)
                offset)
        }
    {
        if !is_empty(arguments) {
            let slot = tables.instance(*id, arguments.clone())?;
            self.write_pointer(offset, Symbol::Shortcut(tables.id), slot);
            return Ok(());
        }

        self.write_pointer(offset, Symbol::Descriptors(*id), 8);
        Ok(())
    }

    fn write_vtable(
        &mut self,
        layouts: &Layouts<'_>,
        tables: &Tables,
        offset: u64,
        witness: TermIndex,
    ) -> Result<(), Refusal>
        ensures writes {
            OnOk result (
              spec.Writes
                (shapes_of layouts.now)
                (spec.holder_of tables.now)
                self.old self.new
                (syntax.table_constant witness)
                offset)
        }
    {
        let slot = tables.vtable(witness)?;
        self.write_pointer(offset, Symbol::Shortcut(tables.id), slot);
        Ok(())
    }

    fn write_tag(
        &mut self,
        layouts: &Layouts<'_>,
        offset: u64,
        shape: ShapeId,
        variant: u32,
    ) -> Result<(), Refusal>
        requires { HasFields layouts.now shape }
        ensures writes {
            OnOk result (
              spec.written_of self.new
              ≡ spec.with_tag
                  (shapes_of layouts.now)
                  shape variant offset
                  (spec.written_of self.old))
        }
    {
        let Some(number) = tag_number(layouts, shape, variant) else {
            return Ok(());
        };

        let place = beyond(offset, tag_offset(layouts, shape))?;
        self.write_number(place, tag_size(layouts, shape), number as u128)
    }

    fn write_number(&mut self, offset: u64, size: u64, number: u128) -> Result<(), Refusal>
        ensures writes {
            OnOk result (
              spec.written_of self.new
              ≡ refinement.write_number offset size (maybe.some number) (spec.written_of self.old))
        }
    {
        if size > 16 {
            return Err(Refusal::IllTyped);
        }
        if size == 0 {
            return Ok(());
        }

        let before = take_copies(&mut self.numbers, offset, size as u32, number);
        self.numbers.push(Number {
            count: before.count + 1,
            ..before
        });
        Ok(())
    }

    fn write_copies(&mut self, number: Number)
        ensures {
            spec.written_of self.new
            ≡ spec.with_copies number number.count (spec.written_of self.old)
        }
    {
        self.numbers.push(number);
    }

    fn write_pointer(&mut self, offset: u64, target: Symbol, addend: u64)
        ensures writes {
            spec.written_of self.new
            ≡ refinement.write_reference offset target addend (spec.written_of self.old)
        }
    {
        self.pointers.push(Pointer::new(offset, target, addend));
    }
}

/// An array of one nonzero scalar, which is then written with no visit to each element.
fn repeated_number(
    layouts: &Layouts<'_>,
    offset: u64,
    constant: &Constant<'_>,
) -> Result<Option<Number>, Refusal>
    ensures {
        IfOk result λ it.
          IfSome it (spec.IsNumberFor (shapes_of layouts.now) (constant_of constant.now) offset)
    }
{
    let Constant::Repeat(ty, count, element) = constant else {
        return Ok(None);
    };
    let Constant::Scalar(scalar, bits) = element.get() else {
        return Ok(None);
    };
    let number = number_for(layouts, offset, *ty, *count, scalar, bits)?;
    Ok(number)
}

fn number_for(
    layouts: &Layouts<'_>,
    offset: u64,
    ty: Ty,
    count: u64,
    scalar: Ty,
    bits: u128,
) -> Result<Option<Number>, Refusal>
    ensures {
        IfOk result λ it. IfSome it (
          spec.IsNumberFor
            (shapes_of layouts.now)
            (syntax.repeat_constant (ty_of ty) count (syntax.scalar_constant (ty_of scalar) bits))
            offset)
    }
{
    if bits == 0 || count > u32::MAX as u64 {
        return Ok(None);
    }

    let shape = aggregate_shape(ty, layouts)?;
    let own = shape_of(scalar, layouts)?;
    let size = size_of(own, layouts)?;
    if size == 0 || size > 16 || !is_row(layouts, shape, size, count) {
        return Ok(None);
    }
    Ok(Some(Number {
        offset,
        size: size as u32,
        count: count as u32,
        bits,
    }))
}

/// Whether it holds just this many elements of this size.
pub(super) fn is_row(layouts: &Layouts<'_>, shape: ShapeId, size: u64, count: u64) -> bool
    requires { HasFields layouts.now shape }
    ensures { result ≡ true → spec.IsRow (shapes_of layouts.now) shape size count }
{
    let has_elements = layouts.known_shape(shape).has_elements(size, count);
    match tag_number(layouts, shape, 0) {
        None => has_elements,
        Some(_) => false,
    }
}

/// Takes out the copies of this number that were just written before `offset`, which may be none.
fn take_copies(numbers: &mut Vec<Number>, offset: u64, size: u32, bits: u128) -> Number
    ensures same { (result.size ≡ size) × (result.bits ≡ bits) }
    ensures next { result.offset + result.count * size ≡ offset }
    ensures room { result.count + 1 < 2 ^ 32 }
    ensures taken { spec.WritesAlike (numbers.new ++ [ result ]) numbers.old }
{
    let none = Number {
        offset,
        size,
        count: 0,
        bits,
    };
    let Some(last) = numbers.pop() else {
        return none;
    };
    if last.size == size
        && last.bits == bits
        && last.count < u32::MAX
        && let Some(end) = last.end()
        && end == offset
    {
        return last;
    }
    numbers.push(last);
    none
}

fn is_zero(layouts: &Layouts<'_>, constant: &Constant<'_>) -> Result<bool, Refusal>
    ensures {
        IfOk result
          λ it. it ≡ true → refinement.IsZero (shapes_of layouts.now) (constant_of constant.now)
    }
{
    for part in constant.parts() {
        if !is_zero_outside(layouts, part)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Leaves out the constants inside it.
fn is_zero_outside(layouts: &Layouts<'_>, part: Constant<'_>) -> Result<bool, Refusal>
    ensures {
        IfOk result λ it.
          it ≡ true
          → refinement.IsZero (shapes_of layouts.now) (without_fields (constant_of part))
    }
{
    match part {
        Constant::Scalar(_, bits) => Ok(bits == 0),
        Constant::Aggregate(ty, variant, _) => has_zero_tag(layouts, ty, variant),
        Constant::Repeat(ty, _, _) => has_zero_tag(layouts, ty, 0),
        Constant::Function(..) | Constant::Table(_) | Constant::Static(..) => Ok(false),
    }
}

fn has_zero_tag(layouts: &Layouts<'_>, ty: Ty, variant: u32) -> Result<bool, Refusal>
    ensures {
        IfOk result
          λ it. it ≡ true → refinement.HasZeroTag (shapes_of layouts.now) (ty_of ty) variant
    }
{
    let shape = aggregate_shape(ty, layouts)?;
    Ok(matches!(
        tag_number(layouts, shape, variant),
        None | Some(0)
    ))
}

fn is_empty(arguments: &List<'_, TermIndex>) -> bool
    ensures empty { result ≡ true → arguments.now ≡ [] }
    ensures otherwise { result ≡ false → 0 < length arguments.now }
{
    arguments.len() == 0
}
