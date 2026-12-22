// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value can have far more parts than its program has types, as when a pair is nested 48 deep.
//!
//! So a search opens each type once, and a law with a term for each part first counts them.

use crate::builder::Builder;
use crate::terms::digests::are_equal;
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::terms::rows::{Key, Rows, mix};
use crate::walks::{Fold, Visit};
use std::slice::from_ref;

/// Which parts of a value count.
#[derive(Clone, Copy, PartialEq, Eq)]
#[total]
pub(crate) enum Counted {
    /// The fields of each part that has a lifetime. An array's elements count as one.
    Lent,
    /// Those that goals get facts about.
    Shown,
    /// The same, inside a sequence, a type argument or a variant. There an enum's fields don't show.
    Nested,
}

#[derive(Clone, Copy)]
pub(crate) struct Size {
    /// With the value itself. It stays at its greatest value.
    pub(crate) parts: u32,
    pub(crate) has_fact: bool,
}

type Part<'a> = (Type<'a>, Counted);

const NO_SIZE: Size = Size {
    parts: 0,
    has_fact: false,
};

#[derive(Clone, Drop)]
struct Measured<'a> {
    ty: Type<'a>,
    counted: Counted,
    has_target: bool,
    size: Size,
}

impl<'a> Key<Measured<'a>> for Measured<'a> {
    fn hash(&self) -> u64 {
        mix(self.ty.digest.hash, self.counted as u64)
    }

    fn is_of(&self, row: &Measured<'a>) -> bool {
        self.counted == row.counted
            && self.has_target == row.has_target
            && are_equal(from_ref(&self.ty), from_ref(&row.ty))
    }
}

#[derive(Drop)]
pub(crate) struct Sizes<'a>(Rows<Measured<'a>>);

impl<'a> Sizes<'a> {
    pub(crate) fn new() -> Self {
        Sizes(Rows::new())
    }
}

impl<'a> Builder<'a> {
    /// With the same lifetimes too.
    pub(crate) fn is_same_part(&self, ty: &Type<'a>, other: &Type<'a>) -> bool {
        self.is_same_type(ty, other) && self.lifetimes_in(ty) == self.lifetimes_in(other)
    }

    /// Adds the type, unless it is there.
    pub(crate) fn is_first_visit(&self, ty: &Type<'a>, seen: &mut Vec<Type<'a>>) -> bool {
        for other in seen.as_slice() {
            if self.is_same_part(ty, other) {
                return false;
            }
        }
        seen.push(ty.clone());
        true
    }

    /// Refuses the function if too many of the value's parts have a lifetime.
    pub(crate) fn check_size(&mut self, ty: &Type<'a>) {
        if self.size_of_value(ty, Counted::Lent).is_none() {
            self.refuse("a loan in a value that has too many parts for `--search-depth`");
        }
    }

    /// There is none if it has more than `max_type_size` parts.
    pub(crate) fn size_of_value(&mut self, ty: &Type<'a>, counted: Counted) -> Option<Size> {
        if self.keeps_numbers || self.has_openings() {
            return self.count_parts(ty, counted, &Sizes::new());
        }
        let known = std::mem::replace(&mut self.recalled.sizes, Sizes::new());
        let size = self.count_parts(ty, counted, &known);
        self.recalled.sizes = known;
        size
    }

    fn count_parts(&mut self, ty: &Type<'a>, counted: Counted, known: &Sizes<'a>) -> Option<Size> {
        let most = self.plan.items().limits().max_type_size();
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter((ty.clone(), counted)));

        // Each part takes two steps, and the end takes one.
        for _ in 0..=2 * most as u64 {
            visit = match visit {
                Visit::Enter(part) => match known.0.find(&self.row_of_size(&part, NO_SIZE)) {
                    Some(it) => fold.value(it.size),
                    None => {
                        let (parts, inside, has_fact) = self.counted_parts(&part.0, part.1);
                        fold.after(each_with(parts, inside), (part, has_fact))
                    }
                },
                Visit::Leave(waiting, sizes) => {
                    let (part, has_fact) = waiting;
                    let size = sum(has_fact, &sizes);
                    let row = self.row_of_size(&part, size);
                    known.0.add(&row, row.clone());
                    fold.value(size)
                }
                Visit::Done(size) if size.parts <= most => return Some(size),
                Visit::Done(_) => return None,
            };
        }
        None
    }

    fn row_of_size(&self, part: &Part<'a>, size: Size) -> Measured<'a> {
        Measured {
            ty: part.0.clone(),
            counted: part.1,
            has_target: self.state.machine.is_some(),
            size,
        }
    }

    /// With which of their parts count, and whether it has a fact of its own.
    fn counted_parts(&mut self, ty: &Type<'a>, counted: Counted) -> (Vec<Type<'a>>, Counted, bool) {
        let parts = match counted {
            Counted::Shown | Counted::Nested => return self.parts_and_fact(ty, counted),
            Counted::Lent if self.lifetimes_in(ty).is_empty() => Vec::new(),
            Counted::Lent if let Form::Array { element, .. } = ty.form() => vec![element.clone()],
            Counted::Lent => self.all_field_types(ty),
        };
        (parts, counted, false)
    }
}

fn each_with<'a>(types: Vec<Type<'a>>, counted: Counted) -> Vec<Part<'a>> {
    let mut parts = Vec::new();
    for ty in types {
        parts.push((ty, counted));
    }
    parts
}

fn sum(has_fact: bool, parts: &[Size]) -> Size {
    let mut all = Size { parts: 1, has_fact };
    for it in parts {
        all.parts = all.parts.saturating_add(it.parts);
        all.has_fact |= it.has_fact;
    }
    all
}
