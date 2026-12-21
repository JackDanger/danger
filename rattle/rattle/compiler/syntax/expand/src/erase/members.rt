// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding where the attributes of variants and fields start. Their docs stay, for a derive to read.

use super::nodes::Node;
use syntax::TokenKind::{
    CloseBrace, CloseBracket, CloseParen, Comma, Enum, Ge, Gt, Lt, OpenBlock, OpenBrace,
    OpenBracket, OpenParen, Pound, Semicolon, Shl, Shr, ShrEq, Struct,
};
use syntax::{Form, Fragment, Kind, TokenKind};

pub(super) fn among_nodes(nodes: &[Node]) -> Vec<usize> {
    let (mut found, mut is_in_member) = (Vec::new(), false);
    for node in nodes.iter().copied() {
        if !matches!(node.form, Form::Attribute | Form::List) {
            is_in_member = matches!(node.form, Form::Field | Form::Variant);
        } else if is_in_member {
            found.push(node.text.start);
        }
    }
    found
}

/// For a text that may not parse until its attributes are erased.
pub(super) fn among_tokens(tokens: &[(usize, Kind)]) -> Vec<usize> {
    let (mut found, mut outer, mut within) = (Vec::new(), Vec::new(), Within::Other);
    for (start, kind) in tokens.iter().copied() {
        match kind {
            Kind::Plain(open @ (OpenBlock | OpenBrace | OpenBracket | OpenParen)) => {
                outer.push(Some(within.after(open)));
                within = within.inside(open);
            }
            // An expression's `<` opens nothing, but another fragment may be a header's keyword.
            Kind::Open(Fragment::Expr) => outer.push(Some(within)),
            Kind::Open(_) => outer.push(None),
            Kind::Plain(CloseBrace | CloseBracket | CloseParen) | Kind::Close => {
                if let Some(Some(around)) = outer.pop() {
                    within = around;
                }
            }
            Kind::Plain(Pound) if matches!(within, Within::Fields(0) | Within::Variants) => {
                found.push(start);
            }
            Kind::Plain(other) => within = within.after(other),
        }
    }
    found
}

/// The part of a type's definition that a token is directly in.
#[derive(Clone, Copy)]
enum Within {
    /// With the number of `<` that are open.
    StructHeader(u32),
    EnumHeader(u32),
    Fields(u32),
    Variants,
    Discriminant,
    Other,
}

impl Within {
    /// After the token tree that starts so.
    fn after(self, kind: TokenKind) -> Within {
        match (self, kind) {
            (_, Struct) => Within::StructHeader(0),
            (_, Enum) => Within::EnumHeader(0),
            (Within::StructHeader(_) | Within::EnumHeader(_), Semicolon)
            | (Within::StructHeader(0) | Within::EnumHeader(0), OpenBrace) => Within::Other,
            (Within::StructHeader(open), _) => Within::StructHeader(open_after(open, kind)),
            (Within::EnumHeader(open), _) => Within::EnumHeader(open_after(open, kind)),
            (Within::Fields(open), _) => Within::Fields(open_after(open, kind)),
            (Within::Variants, TokenKind::Eq) => Within::Discriminant,
            (Within::Discriminant, Comma) => Within::Variants,
            _ => self,
        }
    }

    fn inside(self, open: TokenKind) -> Within {
        match (self, open) {
            (Within::EnumHeader(0), OpenBrace) => Within::Variants,
            (Within::StructHeader(0) | Within::Variants, OpenBrace | OpenParen) => Within::Fields(
                0,
            ),
            _ => Within::Other,
        }
    }
}

fn open_after(open: u32, kind: TokenKind) -> u32 {
    match kind {
        Lt => open.saturating_add(1),
        Shl => open.saturating_add(2),
        Gt | Ge => open.saturating_sub(1),
        Shr | ShrEq => open.saturating_sub(2),
        _ => open,
    }
}
