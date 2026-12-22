// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `asm fn`, whose machine code has to give exactly what its body does.

use crate::attributes::find;
use crate::collect::Declared;
use crate::error::Outcome;
use crate::{Error, ForeignError};
use base::Span;
use syntax::{Clause, Function, GenericKind, Parameter, Predicate};
use types::{Access, Head, IntTy, Item, ItemKind, Items, LangItem, Lifetime, Scalar, Ty};

const BASELINE: &str = "\"x86-64-v3\"";

const WITH_AVX512: &str = "\"x86-64-v4+vbmi2+vnni+vpopcntdq\"";

/// `ty` is the function's type. This also refuses a `for` clause on any other function.
pub(super) fn check<'s>(
    items: &Items,
    item: &Item,
    ty: Ty,
    entry: &Declared<'s>,
    written: Function<'s>,
) -> Outcome<()> {
    check_clauses(entry.item.is_asm(), written)?;
    if !entry.item.is_asm() {
        return Ok(());
    }

    let span = written.name().span();
    if !is_plain(entry, written) {
        return Err((span, Error::Foreign(ForeignError::MisplacedAsm)));
    }
    if is_generic(written) || !item.generics().levels().is_empty() {
        return Err((span, Error::Foreign(ForeignError::GenericAsm)));
    }
    for name in ["inline", "lang", "linear", "partial", "test", "unconfined"] {
        if let Some(attribute) = find(entry.item.attributes(), name) {
            return Err((attribute.name().span(), Error::MisplacedAttribute));
        }
    }

    match wrong_type(items, item, ty, written) {
        Some(place) => Err((place, Error::Foreign(ForeignError::WrongAsmType))),
        None => Ok(()),
    }
}

fn is_plain(entry: &Declared<'_>, written: Function<'_>) -> bool {
    entry.home.owner.is_none()
        && !entry.item.is_async()
        && !entry.item.is_const()
        && written.body().is_some()
}

fn is_generic(written: Function<'_>) -> bool {
    for index in 0..written.generics().len() {
        let kind = written.generics().element(index).kind();
        if !matches!(kind, GenericKind::Level)
            && !matches!(kind, GenericKind::Lifetime { bounds } if bounds.is_empty())
        {
            return true;
        }
    }
    for index in 0..written.predicates().len() {
        if let Predicate::Bounded { .. } = written.predicates().element(index) {
            return true;
        }
    }
    false
}

fn check_clauses(is_asm: bool, written: Function<'_>) -> Outcome<()> {
    let mut needs_code = is_asm;
    for index in 0..written.clauses().len() {
        let clause = written.clauses().element(index);
        let span = clause.keyword().span();

        if clause.keyword().as_str() != "for" {
            if is_asm && clause.keyword().as_str() == "spec" {
                return Err((span, Error::Foreign(ForeignError::SpecOfAsm)));
            }
            if is_asm && !is_plain_clause(clause) {
                return Err((span, Error::Foreign(ForeignError::WrongAsmClause)));
            }
        } else if !needs_code {
            return Err((span, Error::Foreign(ForeignError::MisplacedCode)));
        } else if name_of(clause) != BASELINE && name_of(clause) != WITH_AVX512 {
            return Err((span, Error::Foreign(ForeignError::UnknownProcessor)));
        } else {
            needs_code = false;
        }
    }

    if needs_code {
        return Err((
            written.name().span(),
            Error::Foreign(ForeignError::MissingCode),
        ));
    }
    Ok(())
}

fn is_plain_clause(clause: Clause<'_>) -> bool {
    matches!(clause.keyword().as_str(), "requires" | "ensures")
        && !clause.has_star()
        && name_of(clause) != "io"
}

fn name_of<'s>(clause: Clause<'s>) -> &'s str {
    match clause.name() {
        Some(name) => name.as_str(),
        None => "",
    }
}

/// Where the signature has a type that machine code can't take or return.
fn wrong_type(items: &Items, item: &Item, ty: Ty, written: Function<'_>) -> Option<Span> {
    let name = written.name().span();
    for index in 0..written.parameters().len() {
        let parameter = part(item, ty, index.saturating_add(1));
        if !matches!(parameter, Some(it) if can_take(items, item, it)) {
            return match written.parameters().element(index) {
                Parameter::Pattern { ty: Some(it), .. } => Some(it.span()),
                _ => Some(name),
            };
        }
    }

    if matches!(part(item, ty, 0), Some(it) if can_return(head_of(item, it))) {
        return None;
    }
    match written.result() {
        Some(it) => Some(it.span()),
        None => Some(name),
    }
}

fn can_take(items: &Items, item: &Item, ty: Ty) -> bool {
    let head = head_of(item, ty);
    is_scalar(head)
        || (is_borrow(items, head) && !is_static(item, ty) && can_borrow(items, item, ty))
}

fn can_return(head: Head) -> bool {
    is_scalar(head) || matches!(head, Head::Scalar(Scalar::Unit))
}

fn is_scalar(head: Head) -> bool {
    match head {
        Head::Scalar(Scalar::Int(int)) => !matches!(int, IntTy::U128 | IntTy::I128),
        Head::Scalar(Scalar::Bool | Scalar::Float(_)) => true,
        _ => false,
    }
}

fn is_borrow(items: &Items, head: Head) -> bool {
    match head {
        Head::Reference(Access::Shared | Access::Unique) => true,
        Head::Named(id) => match items.find(id) {
            Some(named) => matches!(named.lang(), Some(LangItem::RefSlice | LangItem::MutSlice)),
            None => false,
        },
        _ => false,
    }
}

fn is_static(item: &Item, ty: Ty) -> bool {
    let table = item.table();
    table.has(ty) && matches!(table.lifetimes_at(ty), [Lifetime::Static])
}

/// Whether a borrow leads to a scalar or a struct, through any number of arrays and vectors.
fn can_borrow(items: &Items, item: &Item, borrow: Ty) -> bool {
    let mut outer = borrow;
    while let Some(inner) = part(item, outer, 0) {
        match head_of(item, inner) {
            Head::Array => outer = inner,
            Head::Named(id) => match items.find(id) {
                Some(named) if matches!(named.lang(), Some(LangItem::Simd)) => outer = inner,
                Some(named) => return is_plain_struct(named),
                None => return false,
            },
            head => return is_scalar(head),
        }
    }
    false
}

/// The prover looks at its fields, since only a proved build runs the machine code.
fn is_plain_struct(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Type(it) if !it.is_enum())
        && item.generics().parameters().is_empty()
        && item.generics().lifetimes().is_empty()
}

fn head_of(item: &Item, ty: Ty) -> Head {
    let table = item.table();
    if table.has(ty) {
        table.head_at(ty)
    } else {
        Head::Error
    }
}

fn part(item: &Item, ty: Ty, index: usize) -> Option<Ty> {
    let table = item.table();
    if table.has(ty) {
        Some(*table.children_at(ty).get(index)?)
    } else {
        None
    }
}
