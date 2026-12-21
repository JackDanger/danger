// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small crates over a small core.

use base::{ItemId, SourceFile};
use resolve::{Definitions, Interface, Source, resolve_crate};
use std::sync::Arc;
use syntax::ParsedFile;

const CORE: &str = "
    #[lang = \"prelude\"] pub mod prelude { pub use crate::{Box, Clone, Copy, Drop, Fn, FnMut, FnOnce, Send, Sync}; }
    #[lang = \"copy\"] pub trait Copy {}
    #[lang = \"clone\"] pub trait Clone {}
    #[lang = \"clone_for_copy\"] impl<T: Copy> Clone for T {}
    #[lang = \"drop\"] pub trait Drop { fn drop(&mut self); }
    #[lang = \"send\"] pub unsafe trait Send {}
    #[lang = \"sync\"] pub unsafe trait Sync {}
    #[lang = \"dyn_drop\"] pub unsafe trait DynDrop {}
    #[lang = \"fn\"] pub trait Fn<A> { type Output; }
    #[lang = \"fn_mut\"] pub trait FnMut<A> { type Output; }
    #[lang = \"fn_mut_for_fn\"]
    impl<A, R, F: Fn<A, Output = R>> FnMut<A> for F { type Output = R; }
    #[lang = \"fn_once_for_fn_mut\"]
    impl<A, R, F: FnMut<A, Output = R> + Drop> FnOnce<A> for F { type Output = R; }
    #[lang = \"fn_once\"] pub trait FnOnce<A> { type Output; }

    pub mod clone { pub trait Clone {} }
    pub mod marker { pub trait Send {} }
    pub mod ops { pub trait Drop {} }

    #[dyn_form(BoxDyn)] pub struct Box<T>(*const T);
    unsafe impl<T: Send> Send for Box<T> {}
    impl<T: Clone> Clone for Box<T> {}
    impl<T: Drop> Drop for Box<T> { fn drop(&mut self) {} }

    #[lang = \"box_dyn\"] pub struct BoxDyn<D>(*const u8);
    unsafe impl<D: Send> Send for BoxDyn<D> {}
    impl<D: DynDrop> Drop for BoxDyn<D> { fn drop(&mut self) {} }
";

fn resolved(krate: &str, text: &str, dependencies: &[Interface]) -> Definitions {
    let file = parsed(text);
    assert!(file.file().errors().is_empty(), "the text parses");

    let source = Source::new(ItemId::root(krate), &file);
    resolved_source(krate, source, dependencies)
}

fn resolved_source(krate: &str, source: Source<'_>, dependencies: &[Interface]) -> Definitions {
    let mut sources = Vec::new();
    sources.push(source);

    let resolved = resolve_crate(&pool::Pool::new(1), krate, &sources, dependencies);
    assert_eq!(resolved.errors.first(), None);
    resolved.definitions
}

pub fn app(text: &str) -> Definitions {
    resolved(
        "app",
        text,
        &[Interface::new(&resolved("core", CORE, &[]), &pool::Pool::new(1))],
    )
}

pub fn in_app(name: &str) -> ItemId {
    ItemId::root("app").child(name)
}

fn parsed(text: &str) -> Arc<ParsedFile> {
    let source = SourceFile::new(String::from(text)).ok();
    Arc::new(syntax::parse_source(source.expect("the text is small")))
}
