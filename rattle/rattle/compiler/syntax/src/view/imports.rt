// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Views of imports.

ghost { from Rattle.syntax.specs.Ast use Sort };
ghost { from Rattle.syntax.specs.Internal.Subtree use Plays, can_play };
ghost { from Rattle.syntax.specs.Internal.Tree use Role, Shape };

use crate::form::Form;
use crate::token::TokenKind;
use crate::view::{HasRole, Ident, List, Subtree, View};
use base::Span;

#[derive(Clone, Copy)]
pub enum ImportKind<'a> {
    Name {
        name: Ident<'a>,
        alias: Option<Ident<'a>>,
    },
    Glob,
    /// `name::rest`
    Within { name: Ident<'a>, rest: Import<'a> },
    Group(List<'a, Import<'a>>),
}

/// What a `use` brings in.
#[derive(Clone, Copy)]
pub struct Import<'a> {
    node: Subtree<'a>,
    ghost is_sound: { can_play node (Role.of Sort.import) ≡ true },
}

impl HasRole for Import<'_> {
    ghost role = { Role.of Sort.import };
}

impl<'a> View<'a> for Import<'a> {
    ghost { from Rattle.syntax.specs.Views use import_of };

    ghost shape = { Shape.syntax Sort.import };

    ghost denotes = { import_of };

    fn of(node: Subtree<'a>) -> Self {
        Import { node }
    }
}

impl<'a> Import<'a> {
    ghost { from Rattle.syntax.specs.Views use import_kind_of, import_of };

    #[inline(always)]
    fn node(self) -> Subtree<'a>
        ensures { (result ≡ self.node) × Plays result (Role.of Sort.import) }
    {
        self.node
    }

    pub fn span(self) -> Span {
        self.node().span()
    }

    pub fn kind(self) -> ImportKind<'a>
        ensures { import_of self ≡ import_kind_of result }
    {
        let node = self.node();
        match node.form() {
            Form::ImportAs => ImportKind::Name {
                name: node.get(0),
                alias: node.get(1),
            },
            Form::ImportPath => ImportKind::Within {
                name: node.get(0),
                rest: node.get(1),
            },
            Form::ImportGroup => ImportKind::Group(View::of(node)),
            _ if node.is(TokenKind::Star) => ImportKind::Glob,
            _ => ImportKind::Name {
                name: View::of(node),
                alias: None,
            },
        }
    }
}
