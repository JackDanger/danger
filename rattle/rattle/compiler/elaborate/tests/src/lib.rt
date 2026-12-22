// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Elaborates a crate's functions, for `run` and `bench`.

#![targets("x86_64-linux")]

use base::{Diagnostics, ItemId, Span};
use body::{Coroutine, Home, Note, Point, Rvalue, Slots, Statement, Step, Variable};
use crate_loader::Crate;
use elaborate::{Elaborated, Error};
use expecting::ExpectInItems;
use resolve::{BodyScope, Definitions, Resolved};
use std::time::Instant;
use syntax::{Function, ItemKind, parse_body};
use traits::{Impls, Solver};
use types::Inference;

#[derive(Drop)]
pub struct Outcome {
    pub file: usize,
    pub span: Span,
    /// Its first error, or else its calls, drops, borrows of an element and written levels, in written order,
    /// and then its variables that are in a frame.
    pub summary: String,
    pub nanoseconds: u128,
}

#[unconfined]
pub fn elaborate_functions(krate: &Crate, resolved: &Resolved<'_>) -> Vec<Outcome> {
    let definitions = &resolved.definitions;
    let impls = Impls::new(definitions.items());
    let mut inference = Inference::new();
    let mut checking = typeck::Scratch::new();
    let mut elaborating = elaborate::Scratch::new();

    let mut all = Vec::new();
    for location in &resolved.locations {
        if let ItemKind::Function(function) = location.item.kind()
            && has_body(definitions, location.id)
        {
            let text = krate.text(location.file);
            let (summary, nanoseconds) = one(
                definitions,
                &impls,
                &mut inference,
                &mut checking,
                &mut elaborating,
                location.id,
                text,
                function,
            );
            all.push(Outcome {
                file: location.file,
                span: location.item.span(),
                summary,
                nanoseconds,
            });
        }
    }
    all
}

fn has_body(definitions: &Definitions, id: ItemId) -> bool {
    matches!(definitions.items().get(id).kind(), types::ItemKind::Function(it) if it.has_body())
}

#[unconfined]
fn one(
    definitions: &Definitions,
    impls: &Impls,
    inference: &mut Inference,
    checking: &mut typeck::Scratch,
    elaborating: &mut elaborate::Scratch,
    id: ItemId,
    text: &str,
    function: Function<'_>,
) -> (String, u128) {
    let written = function.body().expect("the function has a body");
    let body = parse_body(written.as_str()).expect("the body parses");
    let items = definitions.items();

    inference.clear();
    let scope = BodyScope::new(definitions, id, &mut inference.inner).expect("the item is there");
    let Some(solver) = Solver::new(items, impls, inference, id) else {
        panic!("the items are closed");
    };
    let (own, errors) = typeck::check(
        scope,
        &solver,
        inference,
        checking,
        syntax::Input::source(text),
        function,
        body.block(),
    );
    assert!(errors.is_empty());

    let start = Instant::now();
    let outcome = elaborate::elaborate(
        elaborating,
        items,
        &solver,
        inference,
        id,
        checking.tree(),
        own,
        syntax::Input::source(text),
    );
    let nanoseconds = start.elapsed().as_nanos();
    (summarize(outcome, elaborating), nanoseconds)
}

fn summarize(
    outcome: Result<Elaborated, Diagnostics<Error>>,
    scratch: &mut elaborate::Scratch,
) -> String {
    match outcome {
        Err(errors) => format!(
            " {:?}",
            errors.as_slice().first().expect("there is an error").1
        ),
        Ok(all) => {
            for (_, written) in all.bodies() {
                if let Some(it) = written.coroutine() {
                    check_frame(it);
                }
            }
            let summary = steps(all.bodies().first().expect("there is a body").1.function());
            scratch.recycle(all);
            summary
        }
    }
}

/// No `await` keeps a variable that is on the stack, or two that share a field.
fn check_frame(written: &Coroutine) {
    let it = body::RangedCoroutine::new(written).expect("it is in range");
    let (function, slots) = (it.function(), Slots::new(it.fields(), it.shared()));
    for (waiting, _) in it.awaits() {
        let mut taken = Vec::new();
        for &variable in function.variables(waiting.kept) {
            let slot = slots.of(variable);
            assert!(function.declaration(variable).home != Home::OnStack && !taken.contains(&slot));
            taken.push(slot);
        }
    }
}

fn steps(written: &body::Function) -> String {
    let function = body::Ranged::new(written).expect("it is in range");
    let mut summary = String::new();
    for index in 0..function.body().end().index() {
        match function.statement(Point::from_index(index)) {
            Statement::Call(_, callee, _) => {
                summary.push_str(" call");
                push_levels(written.written_levels(*callee), &mut summary);
            }
            Statement::Note(Note::Ascribe(_, _, ty)) => {
                push_levels(written.table().levels(*ty), &mut summary)
            }
            Statement::Drop(..) => summary.push_str(" drop"),
            Statement::Assign(_, Rvalue::Borrow(_, place)) => {
                if matches!(function.places().split(*place), Some((_, Step::Element(_)))) {
                    summary.push_str(" element");
                }
            }
            _ => {}
        }
    }
    for index in 0..function.variable_count() {
        if function.declaration(Variable::from_index(index)).home == Home::InFrame {
            summary.push_str(" frame");
        }
    }
    summary
}

/// The cases write only numbers.
fn push_levels(levels: &[Option<types::Level>], summary: &mut String) {
    for level in levels {
        match level {
            Some(it) => summary.push_str(&format!(" {}", it.constant())),
            None => summary.push_str(" _"),
        }
    }
}
