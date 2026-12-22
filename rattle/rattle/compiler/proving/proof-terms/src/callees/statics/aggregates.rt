// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading arrays, structs, enums and tuples.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::statics::values::Valid;
use crate::callees::statics::{
    Known, NOT_WHOLE, Next, Reader, Readers, Reading, Values, parts_of, private, unzipped,
};
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;
use mir::Constant;

impl<'a> Builder<'a> {
    pub(super) fn read_arrays(
        &self,
        walk: &mut Readers<'a>,
        element: Known<'a>,
        length: u64,
        constants: Vec<Constant<'a>>,
    ) -> Result<Next<'a>, Unsupported> {
        let mut elements = Vec::new();
        for constant in constants {
            elements.append(&mut self.array_parts(constant, length)?);
            walk.element_count = walk.element_count.saturating_add(length);
        }
        let name = match &element {
            Known::Type(ty) => self.type_name(ty),
            Known::Name(name) => *name,
        };
        Ok(
            walk.fold.after(
                vec![Values::Of(element, elements)],
                Reader::Arrays(name, length),
            ),
        )
    }

    /// `each` has the one reading of all their elements.
    pub(super) fn array_reading(
        &self,
        element: Expr<'a>,
        length: u64,
        each: &[Reading<'a>],
    ) -> Reading<'a> {
        let (x, (readers, laws)) = (self.exprs, unzipped(each));
        let length = [x.add(Node::Number(length))];
        let named = [
            self.own_givens(),
            self.has_slices(),
            self.too_many_to_list(),
            element,
        ];
        let law = x.apply(x.call("reads_array", &named), &readers);
        let reader = x.apply(x.call("array_reader", &[self.too_many_to_list()]), &readers);
        Reading {
            reader: x.apply(reader, &length),
            law: x.apply(x.apply(law, &length), &laws),
        }
    }

    /// One more than the most leaves that `goals::Values` writes out. A repeat of so many doesn't compute.
    pub(super) fn too_many_to_list(&self) -> Expr<'a> {
        self.exprs
            .add(Node::Number(limits::MAX_PROVED_ELEMENTS as u64 + 1))
    }

    /// Gives a repeated element once.
    pub(super) fn array_parts(
        &self,
        array: Constant<'a>,
        length: u64,
    ) -> Result<Vec<Constant<'a>>, Unsupported> {
        if u32::try_from(length).is_err() {
            return self.unsupported("a constant array whose length has more than 32 bits");
        }
        if let Constant::Repeat(_, count, element) = &array
            && *count == length
        {
            return Ok(vec![element.get()]);
        }
        match parts_of(array) {
            Some((0, elements)) if elements.len() as u64 == length => Ok(elements),
            _ => self.unsupported(NOT_WHOLE),
        }
    }

    /// For a struct, an enum or a tuple.
    pub(super) fn read_data(
        &mut self,
        walk: &mut Readers<'a>,
        ty: Type<'a>,
        constants: Vec<Constant<'a>>,
    ) -> Result<Next<'a>, Unsupported> {
        let valid = match walk.above.last().copied() {
            Some(within) if self.has_invariant(ty.head) => Some(self.claim_invariants(
                &mut walk.claims,
                &ty,
                within,
                &constants,
            )?),
            _ => None,
        };

        let mut variants = Vec::new();
        for types in self.field_types(&ty) {
            let mut fields: Vec<Known<'a>> = types.into_iter().map(Known::Type).collect();
            if self.has_hidden_fields(ty.named) {
                let whole = (self.description(&ty), self.type_name(&ty));
                self.add_by_name(&mut fields, whole, 0, private::field_count(&constants));
            }
            variants.push(fields);
        }
        self.read_fields(
            walk,
            &variants,
            constants,
            Reader::Data(self.declared(&ty), valid),
        )
    }

    pub(super) fn read_fields(
        &self,
        walk: &mut Readers<'a>,
        variants: &[Vec<Known<'a>>],
        constants: Vec<Constant<'a>>,
        then: Reader<'a>,
    ) -> Result<Next<'a>, Unsupported> {
        let Some(sorted) = by_field(variants, constants) else {
            return self.unsupported(NOT_WHOLE);
        };
        Ok(
            walk.fold
                .after(sorted.into_iter().map(Values::Variant).collect(), then),
        )
    }

    pub(super) fn data_reading(
        &self,
        is_declared: Expr<'a>,
        valid: Option<Valid<'a>>,
        variants: &[Reading<'a>],
    ) -> Reading<'a> {
        let (x, all) = (self.exprs, self.listed(variants));
        let reader = x.call("data_reader", &[all.reader]);
        if let Some(it) = valid {
            return Reading {
                reader: x.call("tested_reader", &[x.call("is_among", &[it.models]), reader]),
                law: x.call(
                    "reads_listed_data",
                    &[all.reader, it.models, it.proof, all.law],
                ),
            };
        }

        let is_valid = x.constantly(x.constantly(x.unit()));
        Reading {
            reader,
            law: x.call("reads_data", &[all.reader, is_declared, is_valid, all.law]),
        }
    }

    pub(super) fn listed(&self, readings: &[Reading<'a>]) -> Reading<'a> {
        let (x, (readers, laws)) = (self.exprs, unzipped(readings));
        Reading {
            reader: x.list(&readers),
            law: x.nested(&laws, x.unit()),
        }
    }
}

/// For each field of each variant, its type and the values that it has.
fn by_field<'a>(
    variants: &[Vec<Known<'a>>],
    constants: Vec<Constant<'a>>,
) -> Option<Vec<Vec<(Known<'a>, Vec<Constant<'a>>)>>> {
    let mut sorted = Vec::new();
    for types in variants {
        let mut fields = Vec::new();
        for ty in types {
            fields.push((ty.clone(), Vec::new()));
        }
        sorted.push(fields);
    }

    for constant in constants {
        let (variant, parts) = parts_of(constant)?;
        let fields = sorted.get_mut(variant as usize)?;
        if fields.len() != parts.len() {
            return None;
        }
        for (field, part) in fields.iter_mut().zip(parts) {
            field.1.push(part);
        }
    }
    Some(sorted)
}
