// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tokens, which are what a macro takes and writes.

ghost { from Rattle.syntax.specs.Internal.Entries use is_spelling, is_taken, seen_as };
ghost { from RattleLemmas.Options use IfSome };

use crate::scan;
use crate::token::TokenKind;
use base::{ItemId, Name};

/// Where a name is from, which decides what it can refer to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    Source,
    /// Each use of a macro gives the names in its rules a new mark.
    Mark(u32),
    /// The same for a macro that says `local_inner_macros`. Called as a macro, the name is in this root.
    Rooted(u32, ItemId),
    /// The same for a macro that is defined in a body. The name may also mean a variable or a label
    /// that is declared before that offset, and has the mark `outer`.
    Local {
        mark: u32,
        outer: u32,
        defined_at: u32,
    },
    /// This is a `$crate`, and means this crate's root.
    Crate(ItemId),
}

impl Origin {
    /// It is 0 if there is none.
    #[inline]
    pub fn mark(self) -> u32 {
        match self {
            Origin::Mark(mark) | Origin::Rooted(mark, _) | Origin::Local { mark, .. } => mark,
            Origin::Source | Origin::Crate(_) => 0,
        }
    }
}

/// What a macro's variable can match.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Fragment {
    Block,
    Expr,
    Ident,
    Item,
    Lifetime,
    Literal,
    Meta,
    Pat,
    PatParam,
    Path,
    Stmt,
    Tt,
    Ty,
    Vis,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A `$` or a `~` is `Unknown`.
    Plain(TokenKind),
    /// The brackets that keep a fragment together.
    Open(Fragment),
    Close,
}

/// What the grammar takes a fragment for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Bracket {
    /// It reads the fragment's tokens as if they had no brackets.
    Unseen,
    BlockLike,
    Expression,
    Path,
    Pattern,
    Type,
}

/// A number by which the expander finds where a token was written. It is 0 until that gives it one.
pub type Trace = u32;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Facts {
    pub(crate) kind: Kind,
    /// It only matters for a fragment's bracket.
    pub(crate) bracket: Bracket,
    pub(crate) origin: Origin,
    pub(crate) is_joint: bool,
    pub(crate) trace: Trace,
}

impl Facts {
    /// The token's kind in the grammar.
    #[inline]
    pub(crate) fn seen(self) -> Option<TokenKind>
        ensures { result ≡ seen_as self.kind self.bracket }
    {
        match (self.kind, self.bracket) {
            (Kind::Plain(kind), _) => Some(kind),
            (_, Bracket::Unseen) => None,
            (Kind::Close, _) => Some(TokenKind::CloseFragment),
            (Kind::Open(_), Bracket::BlockLike) => Some(TokenKind::OpenBlockLike),
            (Kind::Open(_), Bracket::Expression) => Some(TokenKind::OpenExpression),
            (Kind::Open(_), Bracket::Path) => Some(TokenKind::OpenPath),
            (Kind::Open(_), Bracket::Pattern) => Some(TokenKind::OpenPattern),
            (Kind::Open(_), Bracket::Type) => Some(TokenKind::OpenType),
        }
    }
}

#[derive(Drop, PartialEq)]
pub struct Token {
    pub(crate) facts: Facts,
    spelling: Name,
    ghost is_sound: { is_spelling (seen_as facts.kind facts.bracket) spelling ≡ true },
}

impl Clone for Token {
    ghost is_clone = { λ token clone. clone.spelling ≡ token.spelling };

    fn clone(&self) -> Self {
        Token {
            facts: self.facts,
            spelling: self.spelling.clone(),
        }
    }
}

/// Whether a macro can take this token, which starts with this byte.
pub(crate) fn is_taken(kind: TokenKind, first: u8) -> bool
    ensures { result ≡ true → is_taken kind first ≡ true }
{
    (kind != TokenKind::End && kind != TokenKind::Unknown && kind != TokenKind::SlashStar)
        || first == b'$'
        || first == b'~'
}

impl Token {
    ghost { from Rattle.syntax.specs.Internal.Cursor use IsEdge };

    /// The token that a text starts with, if it starts with one that a macro can take.
    pub fn first(text: &str) -> Option<Token>
        ensures {
            IfSome result
              λ token. (0 < length token.spelling) × IsEdge text.now (length token.spelling)
        }
    {
        let (kind, len) = scan::token(text.as_bytes());
        let (spelling, rest) = (text.get(..len)?, text.get(len..)?);
        if !is_taken(kind, scan::byte_at(text.as_bytes(), 0)) {
            return None;
        }

        let is_joint = scan::trivia_len(rest.as_bytes()) == 0;
        Some(Token::new(Kind::Plain(kind), Bracket::Unseen, spelling, is_joint))
    }

    /// Where the next token of a text starts, and what [`Token::first`] gives there.
    pub fn after(text: &str, position: usize) -> (usize, Option<Token>) {
        let position = position.min(text.len());
        let start = position + scan::trivia_len(&text.as_bytes()[position..]);
        match text.get(start..) {
            Some(rest) => (start, Token::first(rest)),
            None => (start, None),
        }
    }

    /// The `{` of a `$b:block`.
    pub fn open_block() -> Token {
        Token::new(
            Kind::Plain(TokenKind::OpenBlock),
            Bracket::Unseen,
            "{",
            true,
        )
    }

    #[inline]
    pub fn open(fragment: Fragment, bracket: Bracket) -> Token {
        Token::new(Kind::Open(fragment), bracket, " ", true)
    }

    #[inline]
    pub fn close(bracket: Bracket) -> Token {
        Token::new(Kind::Close, bracket, " ", true)
    }

    #[inline]
    fn new(kind: Kind, bracket: Bracket, spelling: &str, is_joint: bool) -> Token
        requires { is_spelling (seen_as kind bracket) spelling.now ≡ true }
        ensures { result.spelling ≡ spelling.now }
    {
        Token::of(
            Facts {
                kind,
                bracket,
                origin: Origin::Source,
                is_joint,
                trace: 0,
            },
            spelling,
        )
    }

    #[inline]
    pub(crate) fn of(facts: Facts, spelling: &str) -> Token
        requires { is_spelling (seen_as facts.kind facts.bracket) spelling.now ≡ true }
        ensures { result.spelling ≡ spelling.now }
    {
        Token {
            facts,
            spelling: Name::new(spelling),
        }
    }

    #[inline]
    pub fn with(self, origin: Origin, is_joint: bool) -> Token {
        let Token { facts, spelling } = self;
        Token {
            facts: Facts {
                origin,
                is_joint,
                ..facts
            },
            spelling,
        }
    }

    /// Makes a name of an `ensures`, a `gen`, a `ghost` or a `requires`. Any other token stays as it is.
    pub fn into_name(self) -> Token {
        let Token { facts, spelling } = self;
        match facts.kind {
            Kind::Plain(kind) if kind.is_name_in_rs(spelling.as_str()) => Token {
                facts: Facts {
                    kind: Kind::Plain(TokenKind::Identifier),
                    ..facts
                },
                spelling,
            },
            _ => Token { facts, spelling },
        }
    }

    #[inline]
    pub fn with_trace(self, trace: Trace) -> Token {
        let Token { facts, spelling } = self;
        Token {
            facts: Facts { trace, ..facts },
            spelling,
        }
    }

    #[inline]
    pub fn trace(&self) -> Trace {
        self.facts.trace
    }

    #[inline]
    pub fn kind(&self) -> Kind {
        self.facts.kind
    }

    #[inline]
    pub fn bracket(&self) -> Bracket {
        self.facts.bracket
    }

    #[inline]
    pub fn spelling(&self) -> &str
        ensures { result.now ≡ self.now.spelling }
    {
        self.spelling.as_str()
    }

    #[inline]
    pub fn origin(&self) -> Origin {
        self.facts.origin
    }

    /// Whether it was written with no space after it.
    #[inline]
    pub fn is_joint(&self) -> bool {
        self.facts.is_joint
    }
}
