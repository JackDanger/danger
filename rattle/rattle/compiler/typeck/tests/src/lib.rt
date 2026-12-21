// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks each function of a crate, for `cases/`.

#![targets("x86_64-linux")]

use base::{ItemId, Span};
use crate_loader::Crate;
use expecting::ExpectInItems;
use resolve::{BodyScope, Definitions, Resolved};
use std::time::Instant;
use syntax::{Function, ItemKind, parse_body};
use traits::{Impls, Solver};
use types::Inference;

#[derive(Drop)]
pub struct Checked {
    pub file: usize,
    pub span: Span,
    /// Each as `Debug` prints it.
    pub errors: Vec<String>,
    pub nanoseconds: u128,
}

#[unconfined]
pub fn check_functions(krate: &Crate, resolved: &Resolved<'_>) -> Vec<Checked> {
    let definitions = &resolved.definitions;
    let impls = Impls::new(definitions.items());
    let mut buffers = Buffers {
        inference: Inference::new(),
        scratch: typeck::Scratch::new(),
    };

    let mut all = Vec::new();
    for location in &resolved.locations {
        if let ItemKind::Function(function) = location.item.kind()
            && has_body(definitions, location.id)
        {
            let text = krate.text(location.file);
            let (errors, nanoseconds) = check(
                definitions,
                &impls,
                &mut buffers,
                location.id,
                text,
                function,
            );
            all.push(Checked {
                file: location.file,
                span: location.item.span(),
                errors,
                nanoseconds,
            });
        }
    }
    all
}

#[derive(Drop)]
struct Buffers {
    inference: Inference,
    scratch: typeck::Scratch,
}

fn has_body(definitions: &Definitions, id: ItemId) -> bool {
    matches!(definitions.items().get(id).kind(), types::ItemKind::Function(it) if it.has_body())
}

#[unconfined]
fn check(
    definitions: &Definitions,
    impls: &Impls,
    buffers: &mut Buffers,
    id: ItemId,
    text: &str,
    function: Function<'_>,
) -> (Vec<String>, u128) {
    let written = function.body().expect("the function has a body");
    let body = parse_body(written.as_str()).expect("the body parses");
    let items = definitions.items();

    let start = Instant::now();
    buffers.inference.clear();
    let scope = BodyScope::new(definitions, id, &mut buffers.inference.inner).expect(
        "the item is there",
    );
    let Some(solver) = Solver::new(items, impls, &mut buffers.inference, id) else {
        panic!("the items are closed");
    };
    let (_, found) = typeck::check(
        scope,
        &solver,
        &mut buffers.inference,
        &mut buffers.scratch,
        syntax::Input::source(text),
        function,
        body.block(),
    );
    let nanoseconds = start.elapsed().as_nanos();

    let mut errors = Vec::new();
    for (_, error) in found.as_slice() {
        errors.push(format!("{error:?}"));
    }
    (errors, nanoseconds)
}
