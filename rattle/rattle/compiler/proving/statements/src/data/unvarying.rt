// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing varies inside a function pointer's name. So a parameter that a type's fields put in one is
//! invariant to the logic, whatever it is to the borrow checker.

use crate::Summaries;
use crate::data::markers::is_its_fields;
use crate::stating::Located;
use types::{DataRef, Head, HeadRef, KindRef, LangItem, Lifetime};

/// Notes those parameters of a crate's types.
pub(crate) fn find_unvarying(all: &[Located<'_>], summaries: &mut Summaries) {
    let mut has_grown = true;
    while has_grown {
        has_grown = false;
        for located in all {
            if let KindRef::Type(ty) = &located.item.kind()
                && is_its_fields(*ty)
            {
                for position in positions_in_code(*ty, summaries) {
                    has_grown |= summaries.insert_unvarying(ty.id(), position);
                }
            }
        }
    }
}

/// The lifetimes count first.
fn positions_in_code(whole: DataRef<'_>, summaries: &Summaries) -> Vec<usize> {
    let (mut pending, mut found) = (Vec::new(), Vec::new());
    for (_, fields) in whole.variants() {
        for field in fields {
            pending.push((field, false));
        }
    }

    let first_parameter = whole.item().generics().lifetimes().len();
    while let Some((ty, is_in_code)) = pending.pop() {
        match &ty.head_ref() {
            HeadRef::Plain(Head::Parameter(index)) if is_in_code => {
                found.push(first_parameter.saturating_add(*index as usize))
            }
            // Their names don't mention what they point to.
            HeadRef::Plain(Head::Pointer { .. }) => continue,
            HeadRef::Named(it) if it.item().lang() == Some(LangItem::NonNull) => continue,
            _ => {}
        }

        for (position, lifetime) in ty.lifetimes().iter().enumerate() {
            if let Lifetime::Declared(index) = *lifetime
                && (is_in_code || puts_in_code(ty.head(), position, summaries))
            {
                found.push(index as usize);
            }
        }
        for (index, part) in ty.children().enumerate() {
            let position = ty.lifetimes().len().saturating_add(index);
            pending.push((
                part,
                is_in_code || puts_in_code(ty.head(), position, summaries),
            ));
        }
    }
    found
}

fn puts_in_code(head: Head, position: usize, summaries: &Summaries) -> bool {
    match head {
        Head::Function { .. } => true,
        Head::Named(id) => summaries.is_unvarying(id, position),
        _ => false,
    }
}
