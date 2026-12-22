// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's tokens, both as trees and as the parser takes them.

use crate::Error;
use crate::erase::without_attributes;
use crate::token::{Cursor, Tokens};
use crate::trace::Stamp;
use syntax::{Input, TokenBuf};

#[derive(Drop)]
pub(crate) struct Arguments<'a> {
    pub(crate) tokens: Tokens,
    pub(crate) input: Input<'a>,
    /// The grammar has no place for some attributes, which are erased only from what the macro writes.
    blanked: Option<TokenBuf>,
}

impl<'a> Arguments<'a> {
    ghost { from Rattle.expansion.specs.Arguments use AreRead, CanCut, HasToken };
    ghost { from RattleLemmas.Results use IfOk };
    ghost { from Rattle.syntax.specs.Positions use IsPartAt };

    pub(crate) fn new(input: Input<'a>) -> Result<Self, Error>
        ensures { IfOk result AreRead }
    {
        Ok(Arguments {
            tokens: Tokens::of(input)?,
            input,
            blanked: without_attributes(input),
        })
    }

    /// For a call in the item's own text, where they begin at `start`. `documented` is their copy from
    /// [`crate::docs::in_arguments`], which has its traces already.
    pub(crate) fn in_item(
        input: Input<'a>,
        start: usize,
        documented: Option<&'a TokenBuf>,
    ) -> Result<Self, Error>
        ensures { IfOk result AreRead }
    {
        if let Some(copy) = documented {
            return Arguments::new(copy.input());
        }

        let mut tokens = Tokens::of(input)?;
        tokens.set_stamp(Stamp::in_item(start));
        Ok(Arguments {
            tokens,
            input,
            blanked: without_attributes(input),
        })
    }

    pub(crate) fn after_tree(&self, token: Cursor) -> Cursor
        requires { AreRead self.now × HasToken self.now token }
        ensures { HasToken self.now result × (token.start ≤ result.start) }
    {
        self.tokens.at(token.after)
    }

    /// The token after an opening bracket, and where the closing one starts.
    pub(crate) fn inside(&self, opener: Cursor) -> (Cursor, usize)
        requires { AreRead self.now × (opener.index + 1 < opener.after) }
        ensures {
            (result.0.start ≤ result.1) × CanCut self.now result.0.start × CanCut self.now result.1
        }
    {
        (
            self.tokens.at(opener.index + 1),
            self.tokens.at(opener.after - 1).start,
        )
    }

    pub(crate) fn between(&self, start: usize, end: usize) -> Input<'a>
        requires { (start ≤ end) × CanCut self.now start × CanCut self.now end }
        ensures { IsPartAt self.now.input.text.now start result.text.now }
    {
        self.input.between(start, end).unwrap()
    }

    /// The same part as `part`, which begins at `start`, but without its attributes.
    pub(crate) fn blanked(&self, start: usize, part: Input<'_>) -> Option<Input<'_>> {
        self.blanked
            .as_ref()?
            .input()
            .between(start, start.saturating_add(part.as_str().len()))
    }

    pub(crate) fn after(&self, start: usize) -> Input<'a>
        requires { CanCut self.now start }
        ensures { IsPartAt self.now.input.text.now start result.text.now }
    {
        self.between(start, self.input.as_str().len())
    }
}
