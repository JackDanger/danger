// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The function pointers in the first value of a static that holds a cell.
//!
//! MIR erases a pointer's type, so a walk follows the static's type beside its value. Where a type hides its
//! fields, as `Mutex` does, the walk goes on at whichever of that type's arguments it meets.

use super::parts_of;
use crate::builder::Builder;
use crate::terms::forms::Form;
use crate::terms::instances::{Type, with_all_parts};
use mir::{Constant, Declaration, PackedDeclaration, Static, Term};
use types::Head;

/// A part of the value.
#[derive(Drop)]
pub(super) struct Part<'a> {
    pub(super) value: Constant<'a>,
    /// The types that it may have, likeliest first. There is only one unless it is inside a hidden field.
    pub(super) types: Vec<Type<'a>>,
    /// The arguments of the types whose hidden fields it is inside.
    arguments: Vec<Type<'a>>,
}

impl<'a> Builder<'a> {
    /// They are in order.
    pub(super) fn first_pointers(
        &mut self,
        mir: &'a PackedDeclaration,
        ty: &Type<'a>,
    ) -> Vec<Part<'a>> {
        let Declaration::Static(Static { terms, initial, .. }) = mir.get() else {
            return Vec::new();
        };
        let mut erased = Vec::new();
        for term in terms {
            erased.push(term);
        }

        let longest = goals::longest_written_out(mir);
        let mut found = Vec::new();
        let mut pending = vec![Part {
            value: initial,
            types: vec![ty.clone()],
            arguments: Vec::new(),
        }];
        while let Some(mut part) = pending.pop() {
            if let Constant::Function(..) = &part.value {
                part.types
                    .retain(|it| matches!(it.head, Head::Function { .. }));
                found.push(part);
            } else if has_a_function(&part.value) {
                let term = term_of(&part.value, &erased);
                part.types.retain(|it| erases_to(it, term));
                let mut fields = self.fields_of_part(part, longest);
                fields.reverse();
                pending.append(&mut fields);
            }
        }
        found
    }

    fn fields_of_part(&mut self, whole: Part<'a>, longest: u64) -> Vec<Part<'a>> {
        let Part {
            value,
            types,
            arguments,
        } = whole;
        let (variant, values) = written_out(value, longest);
        let mut declared = Vec::new();
        for ty in &types {
            declared.push(match ty.form() {
                Form::Array { element, .. } => vec![element.clone(); values.len()],
                _ => self
                    .field_types(ty)
                    .get(variant as usize)
                    .cloned()
                    .unwrap_or_default(),
            });
        }

        let mut fields = Vec::new();
        for value in values {
            let mut field = Part {
                value,
                types: Vec::new(),
                arguments: Vec::new(),
            };
            for (ty, visible) in types.iter().zip(declared.iter()) {
                match visible.get(fields.len()) {
                    Some(own) => field.types.push(own.clone()),
                    None if field.arguments.is_empty() => field.arguments = arguments_of(ty),
                    None => {}
                }
            }
            field.arguments.extend_from_slice(&arguments);
            field.types.extend_from_slice(&field.arguments);
            fields.push(field);
        }
        fields
    }
}

fn has_a_function(value: &Constant<'_>) -> bool {
    for part in value.parts() {
        if let Constant::Function(..) = part {
            return true;
        }
    }
    false
}

/// The type that MIR gives an aggregate or a repeat.
fn term_of<'t, 'a>(value: &Constant<'a>, terms: &'t [Term<'a>]) -> Option<&'t Term<'a>> {
    match value {
        Constant::Aggregate(mir::Ty::Term(index), ..)
        | Constant::Repeat(mir::Ty::Term(index), ..) => terms.get(*index as usize),
        _ => None,
    }
}

/// It ignores their arguments.
fn erases_to(ty: &Type<'_>, term: Option<&Term<'_>>) -> bool {
    match (ty.head, term) {
        (Head::Named(own), Some(Term::Named(id, _))) => own == *id,
        (Head::Tuple, Some(Term::Named(id, _))) => statements::tuple_id(ty.parts.len()) == *id,
        (Head::Array, Some(Term::Array(..) | Term::FixedArray(..))) => true,
        _ => false,
    }
}

/// Its variant and its fields. A repeat of more than `longest` elements gives just one.
fn written_out<'a>(value: Constant<'a>, longest: u64) -> (u32, Vec<Constant<'a>>) {
    let Constant::Repeat(_, count, element) = &value else {
        return parts_of(value).unwrap_or((0, Vec::new()));
    };
    if *count > longest {
        return (0, vec![element.get()]);
    }

    let mut elements = Vec::new();
    for _ in 0..*count {
        elements.push(element.get());
    }
    (0, elements)
}

/// With theirs, however deep.
fn arguments_of<'a>(ty: &Type<'a>) -> Vec<Type<'a>> {
    let mut all = Vec::new();
    for argument in &ty.parts {
        all.append(&mut with_all_parts(argument));
    }
    all
}
