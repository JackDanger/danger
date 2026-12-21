// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async` block is stated as an `async fn` of its captures, with the block's clauses.

use base::{ItemId, checked};
use statements::Closure;
use syntax::{Body, ExprKind, File, StatementKind, TokenBuf};

const BEFORE_CLAUSES: &str = "async fn block(_: ()) ";

/// Each block's captures, with its function and where in the file that one's spans count from.
#[never_panics]
pub(super) fn headers_of(
    texts: &[(ItemId, u32, TokenBuf)],
    bodies: &[(ItemId, u32, Body<'_>)],
) -> Vec<(ItemId, u32, String)> {
    let mut headers = Vec::new();
    for ((id, origin, text), (_, _, body)) in texts.iter().zip(bodies.iter()) {
        if let Some((start, end)) = extent_of_clauses(body)
            && let Some(clauses) = text.input().as_str().get(start as usize..end as usize)
        {
            let shifted = origin
                .saturating_add(start)
                .saturating_sub(checked::to_u32(BEFORE_CLAUSES.len()));
            headers.push((*id, shifted, format!("{BEFORE_CLAUSES}{clauses}{{}}")));
        }
    }
    headers
}

/// It is `None` unless the body has an `async` block. An `async` closure's future has no clauses.
#[never_panics]
fn extent_of_clauses(body: &Body<'_>) -> Option<(u32, u32)> {
    let StatementKind::Expr { value, .. } = body.block().statements().get(0)?.kind() else {
        return None;
    };
    if let ExprKind::AsyncClosure(closure) = value.kind() {
        let start = closure.span().start();
        return Some((start, start));
    }
    let ExprKind::Async { clauses, block, .. } = value.kind() else {
        return None;
    };
    let end = block.span().start();
    match clauses.get(0) {
        Some(first) => Some((first.keyword().span().start(), end)),
        None => Some((end, end)),
    }
}

#[never_panics]
pub(super) fn parse_all(headers: &[(ItemId, u32, String)]) -> Vec<(ItemId, u32, File<'_>)> {
    let mut files = Vec::new();
    for (id, origin, text) in headers {
        files.push((*id, *origin, syntax::parse_file(text.as_str())));
    }
    files
}

#[never_panics]
pub(super) fn with_function<'a>(
    closure: Closure<'a>,
    functions: &'a [(ItemId, u32, File<'a>)],
) -> Closure<'a> {
    for (id, origin, file) in functions {
        if *id == closure.ty.id() {
            return Closure {
                function: file.items().get(0),
                origin: *origin,
                ..closure
            };
        }
    }
    closure
}
