// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Layout`: a line begins at a column where no line may begin.

use super::parse::Token;
use super::{Worded, Wording};

shaped! {
/// What is found. The error's place is the line's first token. Columns are counted from 1.
pub enum Finding in Layout {
    /// A line begins inside the block that it follows, left of that block's items and right of the enclosing block's.
    LineBetweenTwoBlocks = "line-between-two-blocks" {
        column: u32,
        /// where the items of the block that it follows begin
        items_column: u32,
        /// where the items of the enclosing block begin
        enclosing_column: u32,
    },
    /// A line would go on a block that was opened at or left of a block around it, and does not begin right of that one's items.
    LineInABlockOpenedTooFarLeft = "line-in-a-block-opened-too-far-left" {
        column: u32,
        /// where the items of the block that it would go on begin
        items_column: u32,
        /// where the items of the block around that one begin
        enclosing_column: u32,
    },
    /// A line begins left of the file's first declaration.
    LineLeftOfTheFirstDeclaration = "line-left-of-the-first-declaration" {
        column: u32,
        first_column: u32,
    },
    /// A line is indented under a `mod` header that does not end in `where`.
    LineUnderAModuleHeaderWithNoWhere = "line-under-a-module-header-with-no-where" {
        header_at: crate::message::Place,
    },
    /// A line begins at or left of the enclosing block's column while a bracket is open.
    LineWithABracketOpen = "line-with-a-bracket-open" {
        column: u32,
        block_column: u32,
        opener: Token,
        opened_at: crate::message::Place,
    },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::LineBetweenTwoBlocks {
                column,
                items_column,
                enclosing_column,
            } => {
                to.words("this line starts at column ")
                    .number((*column).into())
                    .words(", inside the block it follows (whose items start at column ")
                    .number((*items_column).into())
                    .words(") but left of those items; a new declaration of the enclosing block starts at column ")
                    .number((*enclosing_column).into())
                    .words(", a continuation line is indented past column ")
                    .number((*items_column).into());
            }
            Finding::LineInABlockOpenedTooFarLeft {
                column,
                items_column,
                enclosing_column,
            } => {
                to.words("this line, at column ")
                    .number((*column).into())
                    .words(", would be read as part of the inner block above, which begins at column ")
                    .number((*items_column).into())
                    .words(" behind a bracket of several lines, and not of the block around it. Begin the inner block on a line of its own, indented past column ")
                    .number((*enclosing_column).into())
                    .words("; a `do` block may also stand in parentheses");
            }
            Finding::LineLeftOfTheFirstDeclaration {
                column,
                first_column,
            } => {
                to.words("this line starts at column ")
                    .number((*column).into())
                    .words(", left of the file's first declaration (column ")
                    .number((*first_column).into())
                    .words("); top-level declarations all start at that column");
            }
            Finding::LineUnderAModuleHeaderWithNoWhere { header_at } => {
                to.words("this line is indented under the header at ")
                    .place(*header_at)
                    .words(" as a member would be, but that header does not end in `where`; write `mod _ (…) where` and put the members under it");
            }
            Finding::LineWithABracketOpen {
                column,
                block_column,
                opener,
                opened_at,
            } => {
                to.words("this line starts at column ")
                    .number((*column).into())
                    .words(", at or left of the enclosing block's column ")
                    .number((*block_column).into())
                    .words(", but the ")
                    .clause(opener)
                    .words(" opened at ")
                    .place(*opened_at)
                    .words(" is still open; indent it past column ")
                    .number((*block_column).into())
                    .words(" (only the matching closing bracket may stand at column ")
                    .number((*block_column).into())
                    .words(")");
            }
        }
    }
}
