// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields that have a lifetime only by one of the function's bounds.

use std::iter::Peekable;

pub struct Parser<I: Iterator> {
    words: Peekable<I>,
    last: Option<I::Item>,
}

impl<'a, I: Iterator<Item = &'a str>> Parser<I> {
    pub fn new(words: I) -> Self {
        Parser {
            words: words.peekable(),
            last: None,
        }
    }

    pub fn skip_blanks(&mut self) -> Option<&'a str> {
        while self.words.peek() == Some(&"") {
            self.last = self.words.next();
        }
        self.last.or_else(|| self.words.next())
    }

    pub async fn later(&mut self) -> Option<&'a str> {
        self.last = async { None }.await;
        self.words.next()
    }

    /// Its future is `Send` by what the parser holds.
    pub async fn ignore(&self) {}
}

pub struct Pair<I: Iterator>(Parser<I>, Option<Parser<I>>);

impl<'a, 'b, I: Iterator<Item = (&'a mut u8, &'b u8)>> Pair<I> {
    pub fn copy_across(&mut self) {
        if let Some(
            Parser {
                last: Some((to, from)),
                ..
            },
        ) = &mut self.1
        {
            **to = **from;
        }
    }

    pub fn into_last(self) -> Option<(&'a mut u8, &'b u8)> {
        self.0.last
    }
}
