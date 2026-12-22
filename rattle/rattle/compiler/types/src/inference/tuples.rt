// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tuple of over `TUPLE_WIDTH` fields holds that many, and then a tuple of the rest. So finitely many
//! types and impls serve every length. A function pointer takes its later arguments in such a tuple too.

ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use HasAll, count };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use super::Inference;
use crate::{Head, Scalar, Ty};
use base::SmallVec;
use limits::TUPLE_WIDTH;

impl Inference {
    /// It is `()` if there are no fields.
    pub fn tuple(&mut self, fields: &[Ty]) -> Ty
        requires { HasAll self.old.table fields.now }
        ensures keeps { AddsNothing self.old.table self.new.table }
        ensures has { Has self.new.table result }
    {
        if fields.is_empty() {
            return self.make(Head::Scalar(Scalar::Unit), &[], &[]);
        }

        let mut start = (fields.len() - 1) / TUPLE_WIDTH * TUPLE_WIDTH;
        let mut rest = self.make(Head::Tuple, &[], &fields[start..]);
        while start >= TUPLE_WIDTH {
            let mut row = SmallVec::from_slice(&fields[start - TUPLE_WIDTH..start]);
            row.push(rest);
            rest = self.make(Head::Tuple, &[], row.as_slice());
            start -= TUPLE_WIDTH;
        }
        rest
    }

    /// The tuple that holds a long tuple's later fields. In a `#[long_tuples]` impl that is a type
    /// parameter, which counts as one more field.
    pub fn rest_of_tuple(&self, ty: Ty) -> Option<Ty>
        requires { Has self.now.table ty }
        ensures { HasAny self.now.table result }
    {
        let &rest = self.children(ty).get(TUPLE_WIDTH)?;
        if self.head(ty) == Head::Tuple && self.head(rest) == Head::Tuple {
            Some(rest)
        } else {
            None
        }
    }

    /// The tuple, its rest, the rest of that, and so on.
    pub fn tuple_rows(&self, ty: Ty) -> SmallVec<Ty>
        requires { Has self.now.table ty }
        ensures { HasAll self.now.table result }
    {
        let (mut rows, mut next) = (SmallVec::new(), Some(ty));
        while let Some(row) = next {
            rows.push(row);
            next = self.rest_of_tuple(row);
        }
        rows
    }

    /// Undoes [`Self::tuple`].
    pub fn tuple_fields(&self, ty: Ty) -> SmallVec<Ty>
        requires { Has self.now.table ty }
        ensures { HasAll self.now.table result }
    {
        let (mut fields, mut next) = (SmallVec::new(), Some(ty));
        while let Some(row) = next {
            fields.extend_from_slice(self.children(row));
            next = self.rest_of_tuple(row);
            if next.is_some() {
                fields.pop();
            }
        }
        fields
    }

    /// The type of a pointer to a function with this signature.
    pub fn pointer_to(&mut self, signature: Ty) -> Ty
        requires { Has self.old.table signature }
        ensures keeps { AddsNothing self.old.table self.new.table }
        ensures has { Has self.new.table result }
    {
        let Head::Function { binds, is_unsafe } = self.head(signature) else {
            return signature;
        };
        let flat = SmallVec::from_slice(self.children(signature));
        if flat.len() <= TUPLE_WIDTH + 1 {
            return signature;
        }

        let levels = SmallVec::from_slice(self.levels(signature));
        let parts = self.with_rest_after(flat.as_slice(), TUPLE_WIDTH + 1);
        let head = Head::Function { binds, is_unsafe };
        self.make_with_levels(head, &[], levels.as_slice(), parts.as_slice())
    }

    fn with_rest_after(&mut self, parts: &[Ty], count: usize) -> SmallVec<Ty>
        requires { HasAll self.old.table parts.now × (count ≤ length parts.now) }
        ensures keeps { AddsNothing self.old.table self.new.table }
        ensures has { HasAll self.new.table result }
    {
        let rest = self.tuple(&parts[count..]);
        let mut packed = SmallVec::from_slice(&parts[..count]);
        packed.push(rest);
        packed
    }

    /// The tuple that holds a function pointer's later arguments. An item's or a closure's signature has none.
    pub fn rest_of_pointer(&self, pointer: Ty) -> Option<Ty>
        requires { Has self.now.table pointer }
        ensures { HasAny self.now.table result }
    {
        let &rest = self.children(pointer).get(TUPLE_WIDTH + 1)?;
        if matches!(self.head(pointer), Head::Function { .. }) {
            Some(rest)
        } else {
            None
        }
    }

    /// A function pointer's result, and then its parameters as the source lists them.
    pub fn pointer_parts(&self, pointer: Ty) -> SmallVec<Ty>
        requires { Has self.now.table pointer }
        ensures { HasAll self.now.table result }
    {
        let mut parts = SmallVec::from_slice(self.children(pointer));
        if let Some(rest) = self.rest_of_pointer(pointer) {
            parts.pop();
            parts.extend_from_slice(self.tuple_fields(rest).as_slice());
        }
        parts
    }
}
