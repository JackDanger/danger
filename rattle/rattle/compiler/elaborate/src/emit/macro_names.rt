// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counting the variables in scope that macros declared, so that each gets a name of its own.

use base::Span;
use std::collections::HashMap;

#[derive(Drop)]
struct Declared {
    /// How many variables of any kind were in scope before it.
    position: usize,
    text: String,
    span: Span,
}

#[derive(Drop)]
pub(crate) struct MacroNames {
    in_scope: Vec<Declared>,
    /// How many have each text, and how many have each start and length.
    by_text: HashMap<String, usize>,
    by_span: HashMap<(u32, u32), usize>,
}

impl MacroNames {
    pub fn new() -> Self {
        MacroNames {
            in_scope: Vec::new(),
            by_text: HashMap::new(),
            by_span: HashMap::new(),
        }
    }

    pub fn declare(&mut self, position: usize, text: &str, span: Span) {
        let (texts, spans) = self.counts(text, span);
        self.by_text
            .insert(text.to_string(), texts.saturating_add(1));
        self.by_span.insert(key_of(span), spans.saturating_add(1));
        self.in_scope.push(Declared {
            position,
            text: text.to_string(),
            span,
        });
    }

    /// Only this many variables stay in scope.
    pub fn truncate(&mut self, kept: usize) {
        while matches!(self.in_scope.last(), Some(it) if it.position >= kept)
            && let Some(last) = self.in_scope.pop()
        {
            self.forget(last);
        }
    }

    fn forget(&mut self, it: Declared) {
        let Declared { text, span, .. } = it;
        let (texts, spans) = self.counts(&text, span);
        if texts > 1 {
            self.by_text.insert(text, texts - 1);
        } else {
            self.by_text.remove(&text);
        }
        if spans > 1 {
            self.by_span.insert(key_of(span), spans - 1);
        } else {
            self.by_span.remove(&key_of(span));
        }
    }

    /// How many have this text at another span.
    pub fn namesakes(&self, text: &str, span: Span) -> usize {
        let (texts, spans) = self.counts(text, span);
        texts.saturating_sub(spans)
    }

    fn counts(&self, text: &str, span: Span) -> (usize, usize) {
        let texts = self.by_text.get(text).copied();
        let spans = self.by_span.get(&key_of(span)).copied();
        (texts.unwrap_or(0), spans.unwrap_or(0))
    }
}

fn key_of(span: Span) -> (u32, u32) {
    (span.start(), span.len())
}
