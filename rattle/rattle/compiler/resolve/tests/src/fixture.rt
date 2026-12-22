// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Resolving small crates over a small core, and printing their types.

use base::{ItemId, SourceFile};
use expecting::{ExpectInItems, ExpectInTable};
use pool::Pool;
use resolve::{Definitions, Diagnostic, Interface, Resolved, Source, resolve_crate};
use std::sync::Arc;
use syntax::ParsedFile;
use types::{Head, Item, Items, Level, Lifetime, Parameter, Ty};

const CORE: &str = "
    #[lang = \"prelude\"]
    pub mod prelude { pub use crate::{Box, Clone, Drop, FnOnce, Future, Send, Sync}; }
    #[lang = \"owns\"] pub trait Owns {}
    #[lang = \"send\"] pub unsafe trait Send {}
    #[lang = \"sync\"] pub unsafe trait Sync {}
    #[lang = \"clone\"] pub trait Clone { fn clone(&self) -> Self; }
    #[lang = \"drop\"] pub trait Drop { fn drop(&mut self); }
    #[lang = \"fn_once\"] pub trait FnOnce<level m, A> { type Output; }
    #[lang = \"future\"] pub trait Future { type Output; fn poll(&pin mut self) -> Self::Output; }
    #[lang = \"unsafe_cell\"] pub struct UnsafeCell<T>(T);
    #[lang = \"ref_slice\"] pub struct RefSlice<'a, T>(*const T, usize);
    #[lang = \"box_dyn\"] pub struct BoxDyn<D>(*const u8);
    unsafe impl<D: Send> Send for BoxDyn<D> {}
    #[dyn_form(BoxDyn)] pub struct Box<T>(*const T);
    unsafe impl<T: Send> Send for Box<T> {}
    unsafe impl<#[may_dangle] T: Drop> Drop for Box<T> { fn drop(&mut self) {} }
";

pub fn resolve(
    krate: &str,
    text: &str,
    dependencies: &[Interface],
) -> (Definitions, Vec<Diagnostic>) {
    let file = parsed(text);
    assert!(file.file().errors().is_empty());

    let resolved = resolve_source(krate, Source::new(ItemId::root(krate), &file), dependencies);
    (resolved.definitions, resolved.errors)
}

pub fn resolve_source<'s>(
    krate: &str,
    source: Source<'s>,
    dependencies: &[Interface],
) -> Resolved<'s> {
    let mut sources = Vec::new();
    sources.push(source);
    resolve_crate(&Pool::new(1), krate, &sources, dependencies)
}

pub fn accepted(krate: &str, text: &str, dependencies: &[Interface]) -> Definitions {
    let (definitions, errors) = resolve(krate, text, dependencies);
    assert_eq!(errors.first(), None);
    definitions
}

pub fn core() -> Interface {
    Interface::new(&accepted("core", CORE, &[]), &pool::Pool::new(1))
}

pub fn core_with(more: &str) -> Interface {
    let text = format!("{CORE} {more}");
    Interface::new(&accepted("core", &text, &[]), &pool::Pool::new(1))
}

pub fn app(text: &str) -> Definitions {
    accepted("app", text, &[core()])
}

/// The id of `krate::a::b`.
pub fn id(path: &str) -> ItemId {
    match path.rsplit_once("::") {
        Some((parent, name)) => id(parent).child(name),
        None => ItemId::root(path),
    }
}

/// A witness parameter is `w` and its index, and a bound lifetime is its depth and its index.
pub fn show(items: &Items, item: &Item, ty: Ty) -> String {
    let table = item.table();
    let mut text = match table.head(ty) {
        Head::Parameter(index) => match item
            .generics()
            .parameters()
            .get(index as usize)
            .expect("the item has the parameter")
        {
            Parameter::Type(name) | Parameter::Const(name) => String::from(name.as_str()),
            Parameter::Witness(_) => format!("w{index}"),
        },
        Head::Named(id) | Head::Impl(id) | Head::Bound { trait_id: id, .. } => String::from(
            items.get(id).name(),
        ),
        Head::Function { .. } => String::from("fn"),
        Head::Reference(access) => format!("{access:?}"),
        Head::Scalar(scalar) => format!("{scalar:?}"),
        other => format!("{other:?}"),
    };

    let mut inside = Vec::new();
    for &lifetime in table.lifetimes(ty) {
        inside.push(match lifetime {
            Lifetime::Declared(index) => format!("'{index}"),
            Lifetime::HigherRanked { depth, index } => format!("'{depth}.{index}"),
            other => format!("{other:?}"),
        });
    }
    for &level in table.levels(ty) {
        inside.push(show_level(level.expect("a header has each level")));
    }
    for &part in table.children(ty) {
        inside.push(show(items, item, part));
    }

    for index in 0..inside.len() {
        text.push_str(if index == 0 { "<" } else { ", " });
        text.push_str(&inside[index]);
    }
    if !inside.is_empty() {
        text.push('>');
    }
    text
}

/// The logic's level is `l`, a further level is `m` and its index, and `|` is between those of a maximum.
pub fn show_level(level: Level) -> String {
    let mut terms = Vec::new();
    if let Some(more) = level.above_logic() {
        terms.push(format!("l+{more}"));
    }
    for index in 0..8 {
        if let Some(more) = level.above_declared(index) {
            terms.push(format!("m{index}+{more}"));
        }
    }
    if level.constant() > 0 || terms.is_empty() {
        terms.push(format!("{}", level.constant()));
    }
    terms.join("|")
}

pub(crate) fn parsed(text: &str) -> Arc<ParsedFile> {
    let source = SourceFile::new(String::from(text)).ok();
    Arc::new(syntax::parse_source(source.expect("the text is small")))
}
