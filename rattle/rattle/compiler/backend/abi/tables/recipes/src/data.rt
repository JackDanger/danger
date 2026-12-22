// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recipe before it has bytes. `format.rt` says what goes where.

ghost { from Rattle.limits.specs.TheConstants use MAX_TERMS };
ghost {
  from Rattle.recipes.specs.Data use
    AddsStep, Datums, Takes, bare_number, const_data, field_data, first_number, middle_data,
    number_data, operand_data, path_data, word_data
};
ghost { from RattleLemmas.Results use OnOk };
ghost { from RattleTables.Table use gather };

use crate::Error;
use crate::few::push_all;
use crate::format::{ARRAY_HEAD, MAYBE_UNINIT_HEAD, SIMD_HEAD, step};
use crate::graph::Operation;
use base::ItemId;
use limits::MAX_TERMS;
use std::marker::Model;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Operand {
    Argument(u32),
    /// It counts the words below the table's address.
    Slot(usize),
    Register(usize),
    Scalar(u16),
    /// A type with no parameters.
    Plain(ItemId),
}

/// What a distance in a recipe leads to. The first three are recipes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reference {
    Named(ItemId),
    Impl(ItemId),
    Function(ItemId),
    Thunk(ItemId),
    Descriptor(ItemId),
    Static(ItemId),
}

/// A place counts units from the first piece. The header and the distances to plain types come before.
#[derive(Clone, Copy)]
pub enum Datum {
    Number(u64),
    Operand(Operand),
    Distance(Reference),
    /// The position of this place.
    Position(u64),
    /// This takes no room, and has to be at this place.
    Mark(u64),
    /// Eight bytes of a constant table.
    Word(u64),
    /// A word with how many bytes come before this place.
    Back(u64),
}

#[derive(Drop)]
pub struct Data {
    items: Vec<Datum>,
}

impl Model for Data {
    ghost Value = { Datums };

    ghost Data = {
        λ items. items
    };
}

impl Data {
    pub fn new() -> Data
        ensures { result ≡ [] }
    {
        Data { items: Vec::new() }
    }

    pub fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.items.clear();
    }

    pub fn as_slice(&self) -> &[Datum]
        ensures { result.now ≡ self.now }
    {
        self.items.as_slice()
    }

    #[inline(always)]
    pub fn push(&mut self, datum: Datum)
        ensures { self.new ≡ self.old ++ [ datum ] }
    {
        self.items.push(datum);
    }

    pub fn push_all(&mut self, more: &[Datum])
        ensures { self.new ≡ self.old ++ more.now }
    {
        push_all(&mut self.items, more);
    }

    pub fn push_operands(&mut self, items: &[Operand])
        ensures { self.new ≡ self.old ++ gather operand_data items.now }
    {
        for item in items {
            self.push(Datum::Operand(*item));
        }
    }

    pub fn push_numbers(&mut self, items: &[u64])
        ensures { self.new ≡ self.old ++ gather number_data items.now }
    {
        for item in items {
            self.push(Datum::Number(*item));
        }
    }

    pub fn push_words(&mut self, items: &[u64])
        ensures { self.new ≡ self.old ++ gather word_data items.now }
    {
        for item in items {
            self.push(Datum::Word(*item));
        }
    }

    /// These fields share the steps at one place.
    pub fn push_fields(&mut self, place: u64, items: &[Operand])
        ensures { self.new ≡ self.old ++ gather (field_data place) items.now }
    {
        for item in items {
            self.push_two(Datum::Position(place), Datum::Operand(*item));
        }
    }

    fn push_path(&mut self, items: &[(u32, u32)])
        ensures { self.new ≡ self.old ++ gather path_data items.now }
    {
        for item in items {
            self.push_two(Datum::Number(item.0 as u64), Datum::Number(item.1 as u64));
        }
    }

    #[inline(always)]
    pub fn push_two(&mut self, first: Datum, second: Datum)
        ensures { self.new ≡ self.old ++ [ first, second ] }
    {
        self.push(first);
        self.push(second);
    }

    pub fn push_step(
        &mut self,
        operation: Operation,
        destination: Datum,
        subject: Operand,
        inputs: &[Operand],
        path: &[(u32, u32)],
    ) -> Result<(), Error>
        ensures {
            OnOk result
              (AddsStep self.old operation destination subject inputs.now path.now self.new)
        }
    {
        if inputs.len() > MAX_TERMS as usize || path.len() > MAX_TERMS as usize {
            return Err(Error::TooLarge);
        }

        if !takes(operation, inputs.len(), path.len()) {
            return Err(Error::Inconsistent);
        }

        let first = first_unit(operation, inputs.len() as u64, path.len() as u64);
        self.push_two(Datum::Number(first), destination);
        self.push_middle(operation, subject);
        self.push_operands(inputs);
        self.push_path(path);
        Ok(())
    }

    /// What comes between a step's destination and its inputs.
    fn push_middle(&mut self, operation: Operation, subject: Operand)
        ensures { self.new ≡ self.old ++ middle_data operation subject }
    {
        let (own, zero) = (Datum::Operand(subject), Datum::Number(0));
        match operation {
            Operation::Named(id) => self.push(Datum::Distance(Reference::Named(id))),
            Operation::Impl(id) => self.push(Datum::Distance(Reference::Impl(id))),
            Operation::Function(id) => self.push(Datum::Distance(Reference::Function(id))),
            Operation::WithCode(id, copy) => self.push_two(
                Datum::Distance(Reference::Function(id)),
                Datum::Distance(Reference::Thunk(copy)),
            ),
            Operation::Array => self.push_all(&[Datum::Number(ARRAY_HEAD as u64), zero, own]),
            Operation::Simd => self.push_all(&[Datum::Number(SIMD_HEAD as u64), zero, own]),
            Operation::MaybeUninit => {
                self.push_all(&[Datum::Number(MAYBE_UNINIT_HEAD as u64), zero, own])
            }
            Operation::Const(n) => self.push_const(n),
            Operation::Part(index) => self.push_two(own, Datum::Number(index as u64)),
            Operation::ArgumentOf(index) => self.push_two(own, Datum::Number(index as u64)),
            Operation::Constant(index) => self.push_two(own, Datum::Number(index as u64)),
            Operation::Method(index) => self.push_two(own, Datum::Number(index as u64)),
            Operation::MoreArguments | Operation::Vtable | Operation::Offset | Operation::Field => {
                self.push_two(own, zero)
            }
        }
    }

    fn push_const(&mut self, n: u64)
        ensures { self.new ≡ self.old ++ const_data n }
    {
        self.push_all(&[
            Datum::Number(0),
            Datum::Number(0),
            Datum::Number(n % 0x1_0000),
            Datum::Number(n / 0x1_0000 % 0x1_0000),
            Datum::Number(n / 0x1_0000_0000 % 0x1_0000),
            Datum::Number(n / 0x1_0000_0000_0000),
        ]);
    }
}

fn first_unit(operation: Operation, inputs: u64, fields: u64) -> u64
    requires { inputs ≤ MAX_TERMS × fields ≤ MAX_TERMS }
    ensures { result ≡ first_number operation inputs fields }
{
    bare_unit(operation) as u64 + 16 * inputs + 32 * fields
}

/// A step's first unit, if it had no inputs or path.
fn bare_unit(operation: Operation) -> u16
    ensures { result ≡ bare_number operation }
{
    match operation {
        Operation::Named(_) | Operation::Impl(_) | Operation::Function(_) => step::APPLY + 16 * 2,
        Operation::WithCode(_, _) => step::APPLY_WITH_CODE + 16 * 6,
        Operation::MoreArguments => step::APPLY_WITNESS,
        Operation::Array | Operation::Simd | Operation::MaybeUninit => step::BUILT_IN + 16,
        Operation::Const(_) => step::NUMBER + 16 * 4,
        Operation::Part(_) => step::PART,
        Operation::ArgumentOf(_) => step::ARGUMENT_OF,
        Operation::Constant(_) => step::CONSTANT,
        Operation::Method(_) => step::METHOD,
        Operation::Vtable => step::VTABLE,
        Operation::Offset => step::OFFSET,
        Operation::Field => step::FIELD_TYPE,
    }
}

/// Whether it takes this many inputs, and a path of this many fields.
fn takes(operation: Operation, inputs: usize, fields: usize) -> bool
    ensures { result ≡ true → Takes operation inputs fields }
{
    match operation {
        Operation::Offset | Operation::Field => inputs == 0,
        Operation::Array | Operation::Simd => inputs == 1 && fields == 0,
        // Binding the number shows a proof its range.
        Operation::Const(_n) => inputs == 0 && fields == 0,
        Operation::MaybeUninit
        | Operation::Part(_)
        | Operation::ArgumentOf(_)
        | Operation::Constant(_)
        | Operation::Vtable => inputs == 0 && fields == 0,
        _ => fields == 0,
    }
}
