// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shows one level of a tree: its kind, and the text of each of its parts.

use base::Span;
use syntax::{Body, Expr, StatementKind};

pub type Parts = (&'static str, [Option<Span>; 3]);

pub fn text_at(text: &str, span: Span) -> &str {
    let start = span.start() as usize;
    text.get(start..start + span.len() as usize)
        .expect("the span is in the text")
}

pub fn show(text: &str, parts: Parts) -> String {
    let (kind, spans) = parts;
    let mut shown = kind.to_string();
    for part in &spans {
        if let Some(span) = part {
            shown.push_str(&format!(" [{}]", text_at(text, *span)));
        }
    }
    shown
}

pub fn first_expr<'a>(body: &'a Body<'a>) -> Expr<'a> {
    match body
        .block()
        .statements()
        .get(0)
        .expect("it is there")
        .kind()
    {
        StatementKind::Expr { value, .. } => value,
        _ => panic!("the body starts with no expression"),
    }
}
