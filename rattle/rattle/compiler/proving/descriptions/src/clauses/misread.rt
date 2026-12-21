// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses clauses that would mean something other than they seem to.

use crate::futures::is_of_future;
use crate::positions::texts_of;
use crate::terms::is_of_closure;
use crate::{Error, Written};
use drafts::names_an_isize;
use limits::TUPLE_WIDTH;
use std::collections::BTreeSet;
use types::{Access, Head, HeadRef, ItemRef, KindRef, LangItem, ProofView, TypeRef};

/// It would be the parameter's bits, which are never negative.
pub fn sees_an_isize_parameter(written: Written<'_>) -> bool {
    let generics = written.item.get().generics();
    texts_of(written)
        .iter()
        .any(|it| names_an_isize(generics, it))
}

/// A tuple of one has its content's value, so its `.0` would be the content's.
pub fn sees_a_single_tuple(written: Written<'_>) -> bool {
    // The items of a future or a closure have their function's syntax.
    let is_trait = matches!(written.item.kind(), KindRef::Trait(_));
    if !is_trait && !has_numbered_field(written)
        || is_of_future(written.item)
        || is_of_closure(written.item)
    {
        return false;
    }

    let mut roots = Vec::new();
    match &written.item.kind() {
        // Any function with such a bound can name them.
        KindRef::Trait(of) => {
            for it in of.constants() {
                roots.push(it.ty);
            }
            if roots.is_empty() && !has_numbered_field(written) {
                return false;
            }
        }
        // Unlike a pointer's, an item's signature has no tuple around its last parameters.
        KindRef::Function(it) => roots.extend(it.ty().children()),
        KindRef::Impl(it) => roots.push(it.self_ty()),
        KindRef::Type(it) => {
            for (_, fields) in &it.variants() {
                roots.extend_from_slice(fields);
            }
        }
        _ => {}
    }

    let (mut has_tuple, mut has_generic_single) = (false, false);
    for ty in &types_within(written.item, roots) {
        if ty.head() == Head::Tuple
            && let Some(content) = ty.only_child()
        {
            if may_be_a_tuple(content) {
                return true;
            }
            has_generic_single = has_generic_single || stands_for_argument(content, written.item);
        } else {
            has_tuple = has_tuple || may_be_a_tuple(*ty);
        }
    }
    has_tuple && has_generic_single
}

/// Whether its header's antt has something like `.0`.
fn has_numbered_field(written: Written<'_>) -> bool {
    for text in &texts_of(written) {
        let mut previous = b' ';
        for &byte in text.as_bytes() {
            if previous == b'.' && byte.is_ascii_digit() {
                return true;
            }
            previous = byte;
        }
    }
    false
}

/// Whether it is an associated type, or a parameter of some other item.
fn stands_for_argument(ty: TypeRef<'_>, item: ItemRef<'_>) -> bool {
    match ty.head() {
        Head::Parameter(_) => ty.item().id() != item.id(),
        head => is_associated(head),
    }
}

fn is_associated(head: Head) -> bool {
    matches!(head, Head::Part(_) | Head::Apply(_))
}

/// A model's values may be tuples too.
fn may_be_a_tuple(ty: TypeRef<'_>) -> bool {
    match ty.head_ref() {
        HeadRef::Named(it) => it.get().proof_view() != ProofView::Plain,
        head => head.get() == Head::Tuple,
    }
}

/// Refuses a path like `x.new` or `x.now.part.new` from this parameter. Before the call it is nearly always
/// a slip for `old`, and in a starred clause it isn't known. A function from `specs/` may still read one.
pub fn refuse_last_value(text: &str, parameter: &str, ty: TypeRef<'_>) -> Result<(), Error> {
    let start = format!("{parameter}.");
    for word in &words_in(text) {
        if let Some(path) = word.strip_prefix(start.as_str())
            && may_read_last_value(ty, path)
        {
            return Err(Error::LastValueTooEarly);
        }
    }
    Ok(())
}

/// A `new` counts unless the declared types show that it is a field, or that nothing there borrows.
fn may_read_last_value(parameter: TypeRef<'_>, path: &str) -> bool {
    let (mut written, mut known) = (parameter, Some(parameter));
    for step in path.split(".") {
        if let Some(ty) = known {
            known = type_after(ty, step);
        }
        match known {
            Some(ty) if ty.item().id() == parameter.item().id() => written = ty,
            None if step == "new" => return may_borrow(written),
            _ => {}
        }
    }
    false
}

/// The type of a field, or of a reference's `now` or `old`.
pub fn type_after<'a>(ty: TypeRef<'a>, step: &str) -> Option<TypeRef<'a>> {
    if matches!(ty.head(), Head::Reference(_)) && step != "new" {
        return ty.only_child();
    }

    if ty.head() == Head::Tuple {
        for (index, child) in ty.children().enumerate() {
            if format!("{index}").as_str() == step {
                return Some(child);
            }
        }
    }

    if let HeadRef::Named(it) = &ty.head_ref() {
        let name = step.strip_prefix("field-").unwrap_or(step);
        for (variant, types) in &it.variants() {
            for (field, inner) in variant.fields().iter().zip(types.iter()) {
                if field.name() == name {
                    return Some(*inner);
                }
            }
        }
    }
    None
}

fn is_exclusive(ty: TypeRef<'_>) -> bool {
    match ty.head_ref() {
        HeadRef::Named(it) => matches!(
            it.item().lang(),
            Some(LangItem::MutSlice | LangItem::MutDyn | LangItem::PinDyn)
        ),
        head => head.get() == Head::Reference(Access::Unique),
    }
}

/// Whether a `new` within the type may be a `&mut`'s. A type with a lifetime may hide one, which counts
/// unless some field has that name.
fn may_borrow(ty: TypeRef<'_>) -> bool {
    let (mut may_hide, mut has_field) = (false, false);
    for part in &types_within(ty.item(), vec![ty]) {
        if is_exclusive(*part) {
            return true;
        }
        if let HeadRef::Named(it) = &part.head_ref() {
            let is_shared = it.item().lang() == Some(LangItem::RefSlice);
            may_hide = may_hide || !is_shared && !part.lifetimes().is_empty();
            has_field = has_field || type_after(*part, "new").is_some();
        }
    }
    may_hide && !has_field
}

/// Each type that the item's bounds fix, or that their traits do in turn.
fn fixed_types<'a>(item: ItemRef<'a>) -> Vec<TypeRef<'a>> {
    let (mut found, mut seen, mut pending) = (Vec::new(), BTreeSet::new(), vec![item]);
    while let Some(next) = pending.pop() {
        for ty in next.types() {
            if let (Head::Binding(_), Some(fixed)) = (ty.head(), ty.children().next()) {
                found.push(fixed);
            } else if let HeadRef::Bound { of, .. } = &ty.head_ref()
                && seen.insert(of.id())
            {
                pending.push(of.item());
            }
        }
    }
    found
}

/// These types of an item, their arguments and their fields, and all that an associated type there may be.
/// It leaves out the tuples of one that nobody wrote: in bounds like `Fn(A)`, and around a long tuple's last
/// field or a long signature's last parameter.
fn types_within<'a>(item: ItemRef<'a>, mut rest: Vec<TypeRef<'a>>) -> Vec<TypeRef<'a>> {
    let (mut found, mut seen, mut impls) = (Vec::new(), BTreeSet::new(), Vec::new());
    let mut has_fixed_types = false;
    while let Some(ty) = rest.pop() {
        found.push(ty);
        rest.append(&mut ty.inner_types(&mut impls));
        if !has_fixed_types && is_associated(ty.head()) {
            has_fixed_types = true;
            rest.append(&mut fixed_types(item));
        }

        if matches!(
            ty.head(),
            Head::Array | Head::Function { .. } | Head::Named(_) | Head::Reference(_) | Head::Tuple
        ) {
            for (index, child) in ty.children().enumerate() {
                match child.only_child() {
                    Some(last) if is_the_rest(ty.head(), index) => rest.push(last),
                    _ => rest.push(child),
                }
            }
        }

        if let HeadRef::Named(it) = &ty.head_ref()
            && seen.insert(it.id())
        {
            for (_, fields) in &it.variants() {
                rest.extend_from_slice(fields);
            }
        }
    }
    found
}

/// A function's first child is its result.
fn is_the_rest(head: Head, child: usize) -> bool {
    match head {
        Head::Tuple => child == TUPLE_WIDTH,
        Head::Function { .. } => child > TUPLE_WIDTH,
        _ => false,
    }
}

/// The words outside line comments.
fn words_in(text: &str) -> Vec<String> {
    let mut words = Vec::new();
    for line in text.lines() {
        let mut code = String::from(line.split_once("--").map_or(line, |(it, _)| it));
        for separator in ["{", "}", "[", "]", ",", ";"] {
            code = code.replace(separator, " ");
        }
        // A mark ends a name, as a space does, but not a path.
        for (marked, plain) in [(".«", "."), ("(«", "("), ("».", "."), ("»)", ")"), ("«", " "), ("»", " ")] {
            code = code.replace(marked, plain);
        }

        for word in code.split(" ") {
            words.push(without_parentheses(word));
        }
    }
    words
}

/// `(a.b).c` is `a.b.c`, but the last word of `(f a.b).c` is only `a.b`.
fn without_parentheses(word: &str) -> String {
    let (mut path, mut open) = (String::new(), 0usize);
    for letter in word.chars() {
        if letter == '(' {
            path = String::new();
            open = open.saturating_add(1);
        } else if letter != ')' {
            path.push(letter);
        } else if open == 0 {
            break;
        } else {
            open = open.saturating_sub(1);
        }
    }
    path
}
