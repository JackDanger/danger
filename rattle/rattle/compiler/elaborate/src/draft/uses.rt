// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variables that a statement uses.

ghost { from Rattle.elaborate.specs.Internal.Drafting use Has, HasOperands, HasRvalue, HasValue };

use crate::draft::Draft;
use crate::op::{Callee, List, Op, Rvalue, Value};
use crate::place::{Origin, Place, Step};

impl Draft {
    pub fn variables_at(&self, position: usize) -> Vec<Place> {
        let mut found = Vec::new();
        let Some((op, _, _)) = self.op(position) else {
            return found;
        };
        match op {
            Op::Assign(place, rvalue) => {
                self.add_root(place, &mut found);
                self.add_roots_of_rvalue(rvalue, &mut found);
            }
            Op::Call(place, callee, values) => {
                self.add_root(place, &mut found);
                self.add_roots_of_values(values, &mut found);
                if let Callee::Pointer(value) = callee {
                    self.add_root_of_value(value, &mut found);
                }
            }
            Op::Store(place, value) => {
                self.add_root(place, &mut found);
                self.add_root_of_value(value, &mut found);
            }
            Op::Branch(value) | Op::Return(value) => self.add_root_of_value(value, &mut found),
            Op::Unpack(place, _)
            | Op::Release(place)
            | Op::Switch(place)
            | Op::Mention(place)
            | Op::Ascribe(place, ..)
            | Op::Requires(place, _) => self.add_root(place, &mut found),
            Op::Freeze(first, second)
            | Op::Reserve(first, second)
            | Op::Await {
                destination: first,
                future: second,
                ..
            } => {
                self.add_root(first, &mut found);
                self.add_root(second, &mut found);
            }
            Op::Scope(_)
            | Op::Block
            | Op::Loop
            | Op::Arm(_)
            | Op::Close(_)
            | Op::Nothing
            | Op::Leave(_)
            | Op::DropEarly(_)
            | Op::Exit(..)
            | Op::Unreachable
            | Op::Prove(_) => {}
        }
        found
    }

    fn add_roots_of_rvalue(&self, rvalue: Rvalue, found: &mut Vec<Place>)
        requires { HasRvalue self.now rvalue }
    {
        match rvalue {
            Rvalue::Value(value)
            | Rvalue::Unary(_, value)
            | Rvalue::Cast(value)
            | Rvalue::Repeat(value, _)
            | Rvalue::ToSlice(value, _)
            | Rvalue::Function(Callee::Pointer(value)) => self.add_root_of_value(value, found),
            Rvalue::Binary(_, left, right) | Rvalue::Checked(_, left, right) => {
                self.add_root_of_value(left, found);
                self.add_root_of_value(right, found);
            }
            Rvalue::Borrow(_, place)
            | Rvalue::Address(_, place)
            | Rvalue::VariantOf(place)
            | Rvalue::Reborrow(_, place) => self.add_root(place, found),
            Rvalue::Construct(_, values) => self.add_roots_of_values(values, found),
            Rvalue::WideConstant(_)
            | Rvalue::ConstParameter(_)
            | Rvalue::Static(_)
            | Rvalue::ThreadLocal(_)
            | Rvalue::Table(..)
            | Rvalue::Function(_) => {}
        }
    }

    fn add_roots_of_values(&self, values: List, found: &mut Vec<Place>)
        requires { HasOperands self.now values }
    {
        for &value in self.values(values) {
            self.add_root_of_value(value, found);
        }
    }

    fn add_root_of_value(&self, value: Value, found: &mut Vec<Place>)
        requires { HasValue self.now value }
    {
        if let Value::Copy(place) | Value::Move(place) = value {
            self.add_root(place, found);
        }
    }

    /// With each index on the way to it.
    fn add_root(&self, place: Place, found: &mut Vec<Place>)
        requires { Has self.now place }
    {
        let mut current = place;
        while let Origin::Inside(parent, step) = self.places.origin(current) {
            if let Step::Element(index) = step {
                found.push(index);
            }
            current = parent;
        }
        found.push(current);
    }
}
