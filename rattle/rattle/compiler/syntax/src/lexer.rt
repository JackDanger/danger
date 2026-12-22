// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lexer. It scans source text one token at a time, and takes a macro's tokens as they are.

ghost { from Rattle.limits.specs.TheConstants use MAX_FILE_BYTES };
ghost {
  from Rattle.syntax.specs.Input use
    braced_len, close_pieces, drop_bytes, front, group_len, joined, past, past_trivia, size,
    take_bytes
};
ghost {
  from Rattle.syntax.specs.Internal.Cursor use
    CanRead, Cursor, HasEdges, IsNext, input_of, is_piece, position
};
ghost { from Rattle.syntax.specs.Internal.Entries use part_of };
ghost { from Rattle.syntax.specs.Lookahead use after_token, next_token, token_len };
ghost { from Rattle.syntax.specs.Positions use is_edge };
ghost { from RattleLemmas.Lists use get_or_zero as slice_index };
ghost { from std.Option use get_or as unwrap_or };

use crate::input::{Input, Next};
use crate::scan;
use crate::token::TokenKind;
use base::Span;
use std::marker::Model;

#[derive(Drop)]
pub(crate) struct Lexer<'src> {
    input: Input<'src>,
    next: Next,
    /// Where the token before it ended.
    previous_end: u32,
    ghost invariant: {
        IsNext (input_of input) input.text.now next
          × (length input.text.now ≤ MAX_FILE_BYTES)
          × (previous_end ≤ next.start)
          × HasEdges input.text.now next
          × (is_edge input.text.now previous_end ≡ true)
          × (joined (input_of input) ≡ input.text.now)
    },
}

impl<'src> Model for Lexer<'src> {
    ghost Value = { Cursor };

    ghost Lexer = {
        λ input next previous_end. record {
          input = input_of input;
          rest = drop_bytes next.start (input_of input);
          read = previous_end;
        }
    };
}

impl<'src> Lexer<'src> {
    pub(crate) fn new(input: Input<'src>) -> Self
        requires { length input.text.now ≤ MAX_FILE_BYTES }
        ensures {
            result ≡ record {
              input = input_of input;
              rest = past_trivia (input_of input);
              read = 0;
            }
        }
    {
        Lexer {
            input,
            next: input.next_from(0, 0),
            previous_end: 0,
        }
    }

    pub(crate) fn checkpoint(&self) -> Self
        ensures { result ≡ self.now }
    {
        Lexer {
            input: self.input,
            next: self.next,
            previous_end: self.previous_end,
        }
    }

    /// The text from the next token to the end of its piece.
    pub(crate) fn front(&self) -> &'src [u8]
        ensures { (result.now ≡ front self.now.rest) × (length result.now ≤ size self.now.rest) }
    {
        &self.input.as_str().as_bytes()[self.next.start..self.next.limit]
    }

    /// How many bytes are left, from the next token on.
    pub(crate) fn unread(&self) -> usize
        ensures {
            (result ≡ size self.now.rest)
            × (result ≤ size self.now.input)
            × (is_edge (joined self.now.input) (position self.now) ≡ true)
        }
    {
        self.input.as_str().len() - self.next.start
    }

    /// The length up to the `}` that closes the next token.
    pub(crate) fn braced_len(&self) -> Option<usize>
        ensures { (result ≡ braced_len self.now.rest) × CanRead self.now (unwrap_or result 0) }
    {
        self.closed_len(true)
    }

    /// The length of the `( .. )`, `[ .. ]` or `{ .. }` that is next.
    pub(crate) fn group_len(&self) -> Option<usize>
        ensures { (result ≡ group_len self.now.rest) × CanRead self.now (unwrap_or result 0) }
    {
        if scan::is_opener(scan::byte_at(self.front(), 0)) {
            self.closed_len(false)
        } else {
            None
        }
    }

    fn closed_len(&self, only_braces: bool) -> Option<usize>
        ensures len { result ≡ close_pieces only_braces 1 1 (drop_bytes 1 self.now.rest) }
        ensures within { unwrap_or result 0 ≤ size self.now.rest }
        ensures edge { is_edge (joined self.now.rest) (unwrap_or result 0) ≡ true }
    {
        self.input
            .closed_len(self.next.start, self.next.index, only_braces)
    }

    /// The text up to the end of the last token that was read.
    pub(crate) fn before(&self) -> &'src [u8] {
        &self.input.as_str().as_bytes()[..self.previous_end as usize]
    }

    pub(crate) fn peek(&self) -> TokenKind
        ensures { result ≡ next_token self.now.rest }
    {
        self.next.kind
    }

    /// The kind of the token after the next.
    #[inline(never)]
    pub(crate) fn second(&self) -> TokenKind
        ensures { result ≡ next_token (after_token self.now.rest) }
    {
        self.input
            .next_after(self.next, self.next.end - self.next.start)
            .kind
    }

    /// It is 0 at the end.
    pub(crate) fn first_byte(&self) -> u8
        ensures byte { result ≡ slice_index (front self.now.rest) 0 }
        ensures nonempty { 0 < result → 0 < size self.now.rest }
    {
        scan::byte_at(self.input.as_str().as_bytes(), self.next.start)
    }

    pub(crate) fn token_len(&self) -> usize
        ensures len { (result ≡ token_len self.now.rest) × CanRead self.now result }
        ensures nonempty { 0 < size self.now.rest → 0 < result }
    {
        self.next.end - self.next.start
    }

    pub(crate) fn token_text(&self) -> &'src [u8]
        ensures { result.now ≡ take (token_len self.now.rest) (front self.now.rest) }
    {
        &self.input.as_str().as_bytes()[self.next.start..self.next.end]
    }

    pub(crate) fn position(&self) -> u32
        ensures {
            (result + size self.now.rest ≡ size self.now.input)
            × (is_edge (joined self.now.input) result ≡ true)
        }
    {
        self.next.start as u32
    }

    pub(crate) fn previous_end(&self) -> u32
        ensures { (result ≡ self.now.read) × (is_edge (joined self.now.input) result ≡ true) }
    {
        self.previous_end
    }

    /// Reads `len` bytes, and gives their span.
    #[inline(never)]
    pub(crate) fn advance(&mut self, len: usize) -> Span
        requires { CanRead self.old len }
        ensures moves {
            self.new ≡ record {
              input = self.old.input;
              rest = past len self.old.rest;
              read = position self.old + len;
            }
        }
        ensures span {
            part_of self.old.input result.start result.len ≡ take_bytes len self.old.rest
        }
        ensures piece { is_piece (joined self.old.input) result.start result.len ≡ true }
        ensures order {
            (result.start ≡ position self.old)
            × (result.len ≡ len)
            × (self.new.read ≤ position self.new)
        }
        ensures reads { size self.new.rest + len ≤ size self.old.rest }
    {
        let span = Span::new(self.next.start as u32, len as u32);
        self.previous_end = (self.next.start + len) as u32;
        self.next = self.input.next_after(self.next, len);
        span
    }

    /// The next token's span, for an error.
    pub(crate) fn span(&self) -> Span {
        let Next { start, end, .. } = self.next;
        Span::new(start as u32, (end - start) as u32)
    }
}
