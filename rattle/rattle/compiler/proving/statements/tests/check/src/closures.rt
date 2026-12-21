// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Elaborates each body, to find its closures.

use base::{ItemId, SourceFile, Span};
use body::Ranged;
use elaborate::Elaborated;
use expecting::{ExpectInClosedItems, ExpectInItems};
use resolve::{BodyScope, Definitions, Resolved};
use statements::{Closure, Stated, Summaries, state_closures, summarize_closures};
use syntax::{ExprKind, ItemKind, StatementKind, parse_body};
use traits::{Impls, Solver};
use types::{ClosedItems, Implementation, Inference, ItemRef};

#[unconfined]
pub fn state_all(
    resolved: &mut Resolved<'_>,
    impls: &Impls,
    files: &[SourceFile],
    summaries: &mut Summaries,
    stated: &mut Stated,
    errors: &mut Vec<String>,
) {
    for location in &resolved.locations {
        // What a macro wrote is in none of the files.
        let Some(file) = files.get(location.file) else {
            continue;
        };
        let Some(all) = elaborate_body(
            &resolved.definitions,
            impls,
            location.id,
            location.item,
            file.as_str(),
            errors,
        ) else {
            continue;
        };

        for item in all.items() {
            resolved.definitions.items_mut().insert(item.clone());
        }
        assert!(resolved.definitions.items_mut().close().is_ok());

        let items = crate::validating::closed_items(&resolved.definitions);
        let index = u32::try_from(location.file).expect("there are few files");
        state_body(
            items.expect(location.id),
            &all,
            file,
            index,
            summaries,
            stated,
        );
    }
}

fn state_body(
    function: ItemRef<'_>,
    all: &Elaborated,
    file: &SourceFile,
    index: u32,
    summaries: &mut Summaries,
    stated: &mut Stated,
) {
    let mut texts = Vec::new();
    for (_, span) in all.closures() {
        let text = file
            .find_snippet(0, *span)
            .expect("the span is in the file");
        texts.push(format!("{{{text}}}"));
    }
    let mut bodies = Vec::new();
    for text in &texts {
        bodies.push(parse_body(text).ok().expect("the closure parsed before"));
    }

    let closures = closures_in(function.items(), all.closures(), &bodies);
    for (_, body) in all.bodies() {
        match Ranged::new(body.function()) {
            Some(it) if it.has_names() => stated.declared.add_variables(function.id(), index, it),
            _ => panic!("the body is in range"),
        }
    }

    let mut made = Vec::new();
    for item in all.items() {
        made.push(function.items().expect(item.id()));
    }
    if let Some(ghosts) = summarize_closures(function, &closures, &made, index, summaries, stated) {
        state_closures(&closures, &made, &ghosts, index, summaries, stated);
    }
}

/// Each body is a block with one closure in it.
fn closures_in<'a>(
    items: ClosedItems<'a>,
    spans: &[(ItemId, Span)],
    bodies: &'a [syntax::Body<'a>],
) -> Vec<Closure<'a>> {
    let mut closures = Vec::new();
    for (index, (id, span)) in spans.iter().enumerate() {
        let body = bodies.get(index).expect("each closure is parsed");
        if let StatementKind::Expr { value, .. } = body
            .block()
            .statements()
            .get(0)
            .expect("it is there")
            .kind()
            && let ExprKind::Closure(syntax) = value.kind()
        {
            closures.push(Closure {
                ty: items.expect_data(*id),
                syntax: Some(syntax),
                function: None,
                origin: span.start().saturating_sub(1),
            });
        }
    }
    closures
}

#[unconfined]
fn elaborate_body<'a>(
    definitions: &'a Definitions,
    impls: &'a Impls,
    id: ItemId,
    written: syntax::Item<'_>,
    text: &str,
    found: &mut Vec<String>,
) -> Option<Elaborated> {
    let items = definitions.items();
    let (ItemKind::Function(function), types::ItemKind::Function(signature)) = (
        written.kind(),
        items.get(id).kind(),
    ) else {
        return None;
    };
    // No macro in a body is expanded here, and those of `core` with a `|` have no closure.
    if !matches!(signature.implementation(), Implementation::Written)
        || !function.body()?.as_str().contains("|")
        || function.body()?.as_str().contains("matches!")
    {
        return None;
    }

    let mut checking = typeck::Scratch::new();
    let mut inference = Inference::new();
    let scope = BodyScope::new(definitions, id, &mut inference.inner).expect("the item is there");
    let Some(solver) = Solver::new(items, impls, &mut inference, id) else {
        panic!("the items are closed");
    };

    let body = parse_body(function.body()?.as_str())
        .ok()
        .expect("the body parses");
    let (own, errors) = typeck::check(
        scope,
        &solver,
        &mut inference,
        &mut checking,
        syntax::Input::source(text),
        function,
        body.block(),
    );
    if let Some((_, error)) = errors.as_slice().first() {
        found.push(format!(
            "{}: {}",
            items.get(id).path().as_str(),
            error.explain(items, &solver, &mut inference, id, &None)
        ));
        return None;
    }

    let outcome = elaborate::elaborate(
        &mut elaborate::Scratch::new(),
        items,
        &solver,
        &mut inference,
        id,
        checking.tree(),
        own,
        syntax::Input::source(text),
    );
    Some(outcome.ok().expect("the body elaborates"))
}
