// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a hidden type's decoder depends on the target, as an `isize`'s does.

use crate::terms::instances::{Type, with_all_parts};
use types::{DataRef, Head, HeadRef, IntTy, Scalar, TypeRef};

/// Whether a struct or an enum has an `isize` among its fields, at any depth.
fn has_isize_field(first: DataRef<'_>) -> bool {
    let (mut seen, mut pending) = (vec![first.id()], Vec::new());
    add_fields(first, &mut pending);

    while let Some(ty) = pending.pop() {
        match ty.head_ref() {
            HeadRef::Plain(Head::Scalar(Scalar::Int(IntTy::Isize))) => return true,
            HeadRef::Named(it) if !seen.contains(&it.id()) => {
                seen.push(it.id());
                add_fields(it, &mut pending);
            }
            _ => {}
        }
        for part in ty.children() {
            pending.push(part);
        }
    }
    false
}

fn add_fields<'a>(data: DataRef<'a>, pending: &mut Vec<TypeRef<'a>>) {
    for (_, mut fields) in data.variants() {
        pending.append(&mut fields);
    }
}

pub(crate) fn has_isize(hidden: &Type<'_>) -> bool {
    for part in &with_all_parts(hidden) {
        match part.named {
            HeadRef::Plain(Head::Scalar(Scalar::Int(IntTy::Isize))) => return true,
            HeadRef::Named(it) if has_isize_field(it) => return true,
            _ => {}
        }
    }
    false
}
