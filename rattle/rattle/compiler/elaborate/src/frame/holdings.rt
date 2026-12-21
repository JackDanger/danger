// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes down what a body's hidden types hold, and which markers it assumed of others.

use crate::closures::captures::Captures;
use crate::context::Context;
use base::Span;
use held::Holdings;
use std::collections::HashMap;
use typeck::ClosedTree;
use types::{Head, Ty};

/// If it is an `async fn`, its future holds `in_frame`.
pub(crate) fn add_own(
    cx: &Context<'_>,
    tree: &ClosedTree<'_>,
    in_frame: &[Ty],
    holdings: &mut Holdings,
) {
    let (header, inference) = (cx.header(), cx.types.inference());
    if cx.is_async() {
        let future = header.id().child("future");
        holdings.add_hidden(inference, future, in_frame);
    }
    if let Some((_, all)) = tree.hidden()
        && inference.table().has(all)
    {
        let (ids, reals) = (
            cx.types.items().returned_types(header.id()),
            inference.tuple_fields(all),
        );
        for (&id, &real) in ids.iter().zip(reals.as_slice().iter()) {
            holdings.add_hidden(inference, id, &[real]);
        }
    }
}

pub(crate) fn add_block(cx: &Context<'_>, block: &Captures, held: &[Ty], holdings: &mut Holdings) {
    if cx.types.has(block.closure)
        && let Head::Closure(number) = cx.types.head(block.closure)
    {
        holdings.add_block(cx.types.inference(), number, held);
    }
}

/// Gives where each assumption's subject is made. Nothing may use the solver after this.
pub(crate) fn finish(
    cx: &Context<'_>,
    tree: &ClosedTree<'_>,
    closure_count: u32,
    whole: Span,
    holdings: &mut Holdings,
) -> Vec<Span> {
    let subjects = holdings.add_assumed(cx.types.items(), cx.header(), cx.types.inference());
    if holdings.is_empty() {
        return Vec::new();
    }
    for number in 0..closure_count {
        if let Some(it) = cx.types.captures(number) {
            holdings.add_closure(cx.types.inference(), number, it.kind, it.types().as_slice());
        }
    }
    spans_of(cx, tree, &subjects, whole)
}

fn spans_of(cx: &Context<'_>, tree: &ClosedTree<'_>, types: &[Ty], whole: Span) -> Vec<Span> {
    let (mut first, mut index, mut spans) = (HashMap::new(), 0, Vec::new());
    while !types.is_empty()
        && index < u32::MAX
        && let Some(expr) = tree.expr_at(index)
    {
        let written = tree.ty(expr);
        if cx.types.has(written) && !first.contains_key(&cx.types.resolve(written)) {
            first.insert(cx.types.resolve(written), tree.span(expr));
        }
        index += 1;
    }
    for ty in types {
        spans.push(first.get(ty).copied().unwrap_or(whole));
    }
    spans
}
