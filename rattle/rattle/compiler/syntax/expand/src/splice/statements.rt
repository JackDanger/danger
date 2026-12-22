// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ends the last statement that a macro wrote with a brace, since another may follow it.
//!
//! A `;` would lose its value, which is the block's if the calls after it write nothing.

use super::copy_of;
use crate::token::Tokens;
use syntax::{Form, Input, Nonterminal, Piece, Token, TokenBuf, TokenKind, Trace};

/// It gives `None` if they don't end with an expression.
pub(super) fn ended(statements: Input<'_>, trace: Trace) -> Option<TokenBuf> {
    let piece = syntax::parse_piece(Nonterminal::Statements, statements).ok()?;
    let start = start_of_value(statements, &piece)?;

    // A call may write variables for the block around it, so it only changes its brackets.
    if let Some(call) = piece.calls().pop()
        && call.position == Nonterminal::Statements
        && call.after.kind_after(0) == TokenKind::End
    {
        let inside = call.arguments.start_in(statements);
        let mut out = up_to_braced(statements, inside, call.arguments)?;
        out.append(call.after);
        return Some(out);
    }

    let value = statements.between(start, statements.as_str().len())?;
    with_braces(statements.between(0, start)?, value, trace)
}

/// A call as it is left for a later round. Without braces, one that ends a block would be an expression.
pub(super) fn waiting(position: Nonterminal, call: TokenBuf, arguments: Input<'_>) -> TokenBuf {
    let distance = arguments.as_str().len().saturating_add(1);
    if position == Nonterminal::Statements
        && let Some(inside) = call.input().as_str().len().checked_sub(distance)
        && let Some(braced) = up_to_braced(call.input(), inside, arguments)
    {
        return braced;
    }
    call
}

/// The text up to the end of the call whose arguments start at `inside`, with braces around those.
fn up_to_braced(text: Input<'_>, inside: usize, arguments: Input<'_>) -> Option<TokenBuf> {
    let closer = text.trace_at(inside.saturating_add(arguments.as_str().len()));
    with_braces(text.between(0, inside.checked_sub(1)?)?, arguments, closer)
}

fn start_of_value(statements: Input<'_>, piece: &Piece<'_>) -> Option<usize> {
    let all = piece.root().children();
    let last = all.get(all.len().checked_sub(1)?)?;
    if matches!(last.form(), Form::ItemStatement | Form::LetStatement | Form::Statement) {
        return None;
    }

    // Its span can start inside parentheses, or inside a fragment.
    let (tokens, mut index) = (Tokens::of(statements).ok()?, 0);
    loop {
        let tree = tokens.at(index);
        index = tree.after;
        if index >= tokens.len() || tokens.at(index).start > last.span().start() as usize {
            return Some(tree.start);
        }
    }
}

fn with_braces(before: Input<'_>, inside: Input<'_>, trace: Trace) -> Option<TokenBuf> {
    let mut out = copy_of(before);
    out.push(&Token::first("{")?.with_trace(trace));
    out.append(inside);
    out.push(&Token::first("}")?.with_trace(trace));
    Some(out)
}
