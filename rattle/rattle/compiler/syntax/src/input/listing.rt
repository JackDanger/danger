// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists an input's tokens, for a macro to match.

ghost { from Rattle.syntax.specs.Internal.Cursor use CanList };
ghost { from Rattle.syntax.specs.Internal.Entries use is_spelling, seen };
ghost { from Rattle.syntax.specs.Listing use AreListed };
ghost { from RattleLemmas.Lists use slice as slice_range };
ghost { from RattleLemmas.Options use IfSome };

use super::{Front, Input};
use crate::scan;
use crate::tokens::Token;

impl Input<'_> {
    /// Its tokens, with where each starts. It is `None` if a character starts no token.
    pub fn tokens(self) -> Option<Vec<(usize, Token)>>
        ensures {
            IfSome result
              (λ list. AreListed self.text.now list (length self.text.now))
        }
    {
        let (mut list, mut position, mut index) = (
            Vec::with_capacity(self.text.len() / 3 + 1),
            0,
            0,
        );
        while position < self.text.len() {
            let front = self.front(position, index);
            if !add_piece(self.text, position, front, &mut list) {
                return None;
            }
            (position, index) = (front.end, front.next);
        }
        Some(list)
    }

    /// Whether a macro wrote the token that starts here.
    pub fn is_from_macro(self, position: usize) -> bool {
        position < self.text.len() && self.front(position, 0).token.is_some()
    }
}

fn add_piece(text: &str, start: usize, front: Front, list: &mut Vec<(usize, Token)>) -> bool
    requires spelled {
        is_spelling (seen front.token) (slice_range text.now start front.end) ≡ true
    }
    requires listed { CanList text.now start front.end list.old }
    ensures { result ≡ true → AreListed text.now list.new front.end }
{
    let Front { token, end, .. } = front;
    let Some(facts) = token else {
        return add_tokens(text, start, end, list);
    };
    let spelling = scan::part(text, start, end);
    list.push((start, Token::of(facts, spelling)));
    true
}

/// It fails at a character that starts no token.
fn add_tokens(text: &str, first: usize, limit: usize, list: &mut Vec<(usize, Token)>) -> bool
    requires { CanList text.now first limit list.old }
    ensures { result ≡ true → AreListed text.now list.new limit }
{
    let mut position = first;
    loop {
        let start = position + scan::skipped_len(scan::part(text, position, limit));
        if start == limit {
            return true;
        }

        let Some(token) = Token::first(scan::part(text, start, limit)) else {
            return false;
        };
        position = start + token.spelling().len();
        list.push((start, token));
    }
}
