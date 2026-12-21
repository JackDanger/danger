// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A caller's contract that follows from this crate's public ones.

ghost { from Rattle.syntax.specs.Ast use Ast };
ghost { use Rattle.syntax.specs.Grammar };
ghost { from Rattle.syntax.specs.Input use from_source };
ghost {
  from Rattle.syntax.specs.Views use body_of, expr_of, ident_of, segment_arguments_of, segment_of
};
ghost { from RattleLemmas.Options use IfSome };

use syntax::{Body, Expr, ExprKind, Ident, List, Segment, SegmentArguments};

pub fn parse(text: &str) -> Option<Body<'_>>
    ensures {
        IfSome result (λ parsed. Grammar.body (from_source text.now) ≡ Some (body_of parsed))
    }
{
    match syntax::parse_body(text) {
        Ok(parsed) => Some(parsed),
        Err(_) => None,
    }
}

pub fn awaited(whole: Expr<'_>) -> Option<Expr<'_>>
    ensures { IfSome result (λ inner. expr_of whole ≡ Ast.await (expr_of inner)) }
{
    match whole.kind() {
        ExprKind::Await(inner) => Some(inner),
        _ => None,
    }
}

pub fn split(whole: Segment<'_>) -> (Ident<'_>, SegmentArguments<'_>)
    ensures { segment_of whole ≡ segment_arguments_of result.1 (ident_of result.0) }
{
    (whole.name(), whole.arguments())
}

/// A loop over a list needs only its invariant.
pub fn last<'a>(all: List<'a, Expr<'a>>) -> Option<Expr<'a>> {
    let mut seen = None;
    for index in 0..all.len() {
        seen = Some(all.element(index));
    }
    seen
}
