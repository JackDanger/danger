// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Classifies a type, as the System V ABI for x86-64 does.

use layout::{Concrete, Layout, Shape, Types, View};
use mir::{Declaration, Ty};

/// The most bytes of an argument that either convention passes in registers, and of a result that C
/// returns there.
pub const MAX_IN_REGISTERS: u64 = 16;

/// What eight bytes of a value hold.
#[derive(Clone, Copy)]
pub enum Class {
    Padding,
    /// Only floats.
    Float,
    Integer,
}

/// All that the two conventions ask about a type.
#[derive(Clone, Copy)]
pub struct Value {
    pub(crate) size: u64,
    pub(crate) align: u64,
    /// They mean nothing for a value that is too large for registers.
    pub(crate) classes: (Class, Class),
    /// It is a float itself, and not a struct of one.
    pub(crate) is_float: bool,
    pub(crate) is_signed: bool,
    pub(crate) is_bool: bool,
    /// It is a slice's address, which C may leave null if the slice is empty.
    pub(crate) starts_slice: bool,
}

impl Value {
    pub fn word() -> Value {
        Value {
            size: 8,
            align: 8,
            classes: (Class::Integer, Class::Padding),
            is_float: false,
            is_signed: false,
            is_bool: false,
            starts_slice: false,
        }
    }

    #[partial]
    pub fn of(types: &mut Types<'_>, ty: Concrete) -> Option<Value> {
        let (layout, view) = (layout_of(types, ty)?, types.try_view(ty)?);
        let mut value = Value {
            size: layout.size(),
            align: layout.align(),
            classes: (Class::Padding, Class::Padding),
            is_float: is_float(view),
            is_signed: is_signed(types, view),
            is_bool: matches!(view, View::Scalar(Ty::Bool)),
            starts_slice: false,
        };
        if value.align > 16 {
            return None;
        }
        if !value.is_large() {
            value.classify(types, ty)?;
        }
        Some(value)
    }

    pub fn is_large(self) -> bool {
        self.size > MAX_IN_REGISTERS
    }

    /// An enum is a union of its variants, each of which starts with the tag.
    #[partial]
    fn classify(&mut self, types: &mut Types<'_>, whole: Concrete) -> Option<()> {
        let (mut pending, mut seen) = (vec![(0u64, whole)], Vec::new());
        while let Some((offset, ty)) = pending.pop() {
            let size = layout_of(types, ty)?.size();
            if size == 0 || seen.contains(&(offset, ty)) {
                continue;
            }
            seen.push((offset, ty));

            match types.try_view(ty)? {
                view if is_float(view) => self.mark(offset, size, Class::Float),
                View::Scalar(_) => self.mark(offset, size, Class::Integer),
                View::MaybeUninit(inner) => pending.push((offset, inner)),
                View::Array(..) | View::Instance(_) => {
                    let shape = types.try_shape(ty)?;
                    let tag = shape.tag();
                    self.mark(
                        offset.checked_add(tag.offset())?,
                        tag.size(),
                        Class::Integer,
                    );
                    add_fields(shape, offset, &mut pending)?;
                }
                _ => return None,
            }
        }
        Some(())
    }

    fn mark(&mut self, offset: u64, size: u64, class: Class) {
        if size == 0 {
            return;
        }
        if offset < 8 {
            self.classes.0 = merge(self.classes.0, class);
        }
        if offset.saturating_add(size) > 8 {
            self.classes.1 = merge(self.classes.1, class);
        }
    }
}

#[partial]
fn layout_of(types: &mut Types<'_>, ty: Concrete) -> Option<Layout> {
    if !types.owns(ty) {
        return None;
    }
    types.layout(ty).ok()
}

fn merge(old: Class, new: Class) -> Class {
    match old {
        Class::Integer => old,
        Class::Padding | Class::Float => new,
    }
}

fn add_fields(shape: &Shape, start: u64, out: &mut Vec<(u64, Concrete)>) -> Option<()> {
    'variants: for variant in 0..shape.variant_count() {
        'fields: for index in 0..shape.field_count(variant)? {
            let (offset, ty) = shape.field(variant, index)?;
            out.push((start.checked_add(offset)?, ty));
        }
    }
    Some(())
}

fn is_float(view: View) -> bool {
    matches!(view, View::Scalar(Ty::Float(_) | Ty::MaybeNan(_)))
}

fn is_signed(types: &Types<'_>, view: View) -> bool {
    let int = match view {
        View::Scalar(Ty::Int(int)) => Some(int),
        View::Instance(id) => match types.declaration(id) {
            Some(Declaration::Type(definition)) => definition.repr.tag,
            _ => None,
        },
        _ => None,
    };
    matches!(int, Some(it) if it.is_signed())
}
