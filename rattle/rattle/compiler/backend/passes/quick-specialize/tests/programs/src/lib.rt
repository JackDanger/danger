// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The programs of `tests/programs`, and generated ones, with what is said of inlining.

mod generated;

use base::ItemId;
use codegen::Unit;
pub use generated::generated;
use mir_library::{Bodies, Source};
use pool::Pool;
use specializer::Hint;
pub use whole_programs::{CORE, STANDARD};

/// The crate that has `main` comes first, and each crate comes before those below it.
#[derive(Drop)]
pub struct Program {
    pub name: String,
    pub units: Vec<Unit>,
    pub hints: Vec<(ItemId, Hint)>,
    pub main: ItemId,
}

pub fn written() -> Vec<Program> {
    with_hints(whole_programs::written(&Pool::new(1)))
}

pub fn with_thread_locals() -> Vec<Program> {
    with_hints(whole_programs::with_thread_locals(&Pool::new(1)))
}

pub fn larger() -> Vec<Program> {
    with_hints(whole_programs::larger(&Pool::new(1)))
}

pub fn fixed() -> Vec<Program> {
    with_hints(whole_programs::fixed(&Pool::new(1)))
}

pub fn with_large_copies() -> Vec<Program> {
    with_hints(whole_programs::with_large_copies(&Pool::new(1)))
}

pub fn with_scopes() -> Vec<Program> {
    with_hints(whole_programs::with_scopes(&Pool::new(1)))
}

pub fn deep() -> Vec<Program> {
    with_hints(whole_programs::deep(&Pool::new(1)))
}

pub fn cold() -> Option<Program> {
    let all = whole_programs::cold(&Pool::new(1)).into_iter().collect();
    with_hints(all).pop()
}

fn with_hints(all: Vec<whole_programs::Program>) -> Vec<Program> {
    let mut programs = Vec::new();
    for it in all {
        let whole_programs::Program {
            name,
            main,
            bodies,
            units,
            ..
        } = it;
        programs.push(Program {
            name,
            units,
            hints: hints_in(&bodies),
            main,
        });
    }
    programs
}

fn hints_in(crates: &[Bodies]) -> Vec<(ItemId, Hint)> {
    let mut hints = Vec::new();
    for bodies in crates {
        for it in bodies.functions() {
            if let Some(source) = &it.source {
                hints.push((it.id, hint_of(source)));
            }
        }
    }
    hints
}

fn hint_of(source: &Source) -> Hint {
    if source.summary.hint.is_inline {
        Hint::Inline
    } else if source.summary.hint.is_never() {
        Hint::Never
    } else {
        Hint::Unmarked
    }
}
