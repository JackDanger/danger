// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each `$name` in a macro's antt text its value. This is trusted.
//!
//! antt parses the text as the macro's author wrote it, inside a `let` for each name.

use crate::Crate;
use antt::{Definition, Module, SubtermsMut, Term};
use expansion::Constant;
use limits::DEFINITIONS_PER_TASK;
use parallel::{Job, concat, into_pieces, run_all};
use pool::Pool;
use statements::{Library, logic};

#[never_panics]
pub fn bind_in(source: &Crate<'_>, module: &mut Module) {
    if !source.has_bindings() {
        return;
    }
    for mut definition in module.take_definitions() {
        bind_snippets(source, &mut definition.ty);
        bind_snippets(source, &mut definition.body);
        module.add(definition);
    }
}

/// The same, with the pool's help.
#[never_panics]
pub fn bind_on(source: &Crate<'_>, module: &mut Module, pool: &Pool) {
    if !source.has_bindings() {
        return;
    }
    let mut pieces = Vec::new();
    for definitions in into_pieces(module.take_definitions(), DEFINITIONS_PER_TASK) {
        pieces.push(Piece {
            source,
            definitions,
        });
    }
    for definition in concat(run_all(pool, pieces)) {
        module.add(definition);
    }
}

#[derive(Drop)]
struct Piece<'a, 's> {
    source: &'a Crate<'s>,
    definitions: Vec<Definition>,
}

impl Job for Piece<'_, '_> {
    type Output = Vec<Definition>;

    #[never_panics]
    fn run(self) -> Vec<Definition> {
        let Piece {
            source,
            mut definitions,
        } = self;
        for definition in &mut definitions {
            bind_snippets(source, &mut definition.ty);
            bind_snippets(source, &mut definition.body);
        }
        definitions
    }
}

#[never_panics]
fn bind_snippets(source: &Crate<'_>, root: &mut Term) {
    let mut subterms = SubtermsMut::of(root);
    while let Some(term) = subterms.next() {
        let Term::Snippet(snippet) = &*term else {
            subterms.enter(term);
            continue;
        };
        for binding in source.bindings_at(snippet.location()) {
            let inner = std::mem::replace(term, Term::Number(0));
            *term = Term::let_in(
                binding.name.as_str(),
                term_of(source.name, &binding.value),
                inner,
            );
        }
    }
}

#[never_panics]
fn term_of(krate: &str, constant: &Constant) -> Term {
    match constant {
        Constant::Bool(value) => quote::quote_bool(*value),
        Constant::Number(value) => logic("natural").apply(quote::quote_wide(*value)),
        Constant::Spec(modules, item) => {
            let mut path = Library::Specs.path(krate);
            for module in modules {
                path = path.child(module.as_str());
            }
            Term::global(&path, item.as_str())
        }
    }
}
