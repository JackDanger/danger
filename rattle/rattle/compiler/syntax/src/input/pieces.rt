// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goes through an input's pieces, for a glance at their text.

ghost { from Rattle.syntax.specs.Internal.Cursor use IsEdge };

use super::Input;
use crate::scan;
use crate::token::TokenKind;

/// The text of each token, and of each stretch of source. No token of the grammar crosses two.
#[derive(Drop)]
pub struct Pieces<'a> {
    input: Input<'a>,
    position: usize,
    /// Where to look for the entry at `position`.
    index: usize,
    ghost is_sound: { IsEdge input.text.now position },
}

impl<'a> Input<'a> {
    pub fn pieces(self) -> Pieces<'a> {
        Pieces {
            input: self,
            position: 0,
            index: 0,
        }
    }
}

impl<'a> Pieces<'a> {
    /// With whether it is a token.
    #[inline]
    pub fn next(&mut self) -> Option<(&'a str, bool)> {
        let (input, start) = (self.input, self.position);
        if start >= input.text.len() {
            return None;
        }

        let front = input.front(start, self.index);
        *self = Pieces {
            input,
            position: front.end,
            index: front.next,
        };
        Some((
            scan::part(input.text, start, front.end),
            front.token.is_some(),
        ))
    }

    /// The kind of the token that follows the last piece.
    pub(crate) fn next_kind(&self) -> TokenKind {
        self.input.kind_after(self.position)
    }
}
