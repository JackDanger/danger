// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A macro, as an interface holds it.

ghost { from Rattle.encoding.specs.Format use ◌>>=◌ };
ghost { from Rattle.expansion.specs.Formats.SavedSavedMacro use format as format_of_SavedMacro };
ghost { from Rattle.expansion.specs.Formats.SavedSavedToken use format as format_of_SavedToken };

use base::{ItemId, Name};
use encoding::{DecodeError, Decoder, Encode, Encoder, SharedBytes};
use syntax::{Bracket, Fragment, Kind, Origin, Token, TokenKind};

/// A name that is spelled like a keyword.
const NAME: u8 = 252;

const BLOCK: u8 = 253;

const PLAIN: u8 = 254;

const CLOSE: u8 = 255;

/// Most dependents call few macros, so its tokens stay bytes.
#[derive(Clone, Drop)]
pub struct SavedMacro {
    /// Whether its own tokens may start an item.
    pub(crate) writes: bool,
    /// Whether they call `line!`, `column!` or `file!`.
    pub(crate) asks: bool,
    /// Each name in its rules but for variables', with spaces between.
    pub(crate) names: Name,
    tokens: SharedBytes,
}

impl SavedMacro {
    pub(crate) fn new(writes: bool, asks: bool, names: &str, tokens: &[SavedToken]) -> Self {
        SavedMacro {
            writes,
            asks,
            names: Name::new(names),
            tokens: SharedBytes::from_vec(encoding::list_to_bytes(tokens, 0)),
        }
    }

    /// It is `None` if the compiler didn't write the interface.
    pub(crate) fn tokens(&self) -> Option<Vec<SavedToken>> {
        encoding::list_from_bytes(self.tokens.as_slice()).ok()
    }

    pub fn is_same(&self, other: &SavedMacro) -> bool {
        self.tokens.as_slice() == other.tokens.as_slice()
    }
}

#[derive(Drop)]
pub(crate) struct SavedToken {
    /// One of the four above, or else the number of the fragment that it opens.
    kind: u8,
    bracket: u8,
    spelling: Name,
    mark: Option<u32>,
    krate: Option<ItemId>,
    is_joint: bool,
}

impl SavedToken {
    pub(crate) fn of(token: &Token) -> SavedToken {
        let kind = match token.kind() {
            Kind::Plain(TokenKind::OpenBlock) => BLOCK,
            Kind::Plain(TokenKind::Identifier) if is_name_in_rs(token.spelling()) => NAME,
            Kind::Plain(_) => PLAIN,
            Kind::Open(fragment) => fragment as u8,
            Kind::Close => CLOSE,
        };
        let (mark, krate) = match token.origin() {
            Origin::Source => (None, None),
            Origin::Mark(mark) | Origin::Local { mark, .. } => (Some(mark), None),
            Origin::Rooted(mark, root) => (Some(mark), Some(root)),
            Origin::Crate(root) => (None, Some(root)),
        };
        SavedToken {
            kind,
            bracket: token.bracket() as u8,
            spelling: Name::new(token.spelling()),
            mark,
            krate,
            is_joint: token.is_joint(),
        }
    }

    pub(crate) fn with_joint(mut self, is_joint: bool) -> Self {
        self.is_joint = is_joint;
        self
    }

    /// It is `None` if the compiler didn't write the interface.
    pub(crate) fn load(&self) -> Option<Token> {
        let bracket = bracket_numbered(self.bracket)?;
        let token = match self.kind {
            NAME => Token::first(self.spelling.as_str())?.into_name(),
            BLOCK => Token::open_block(),
            PLAIN => Token::first(self.spelling.as_str())?,
            CLOSE => Token::close(bracket),
            number => Token::open(fragment_numbered(number)?, bracket),
        };
        let origin = match (self.mark, self.krate) {
            (None, None) => Origin::Source,
            (Some(mark), None) => Origin::Mark(mark),
            (None, Some(root)) => Origin::Crate(root),
            (Some(mark), Some(root)) => Origin::Rooted(mark, root),
        };
        Some(token.with(origin, self.is_joint))
    }
}

fn is_name_in_rs(spelling: &str) -> bool {
    syntax::first_token(spelling.as_bytes())
        .0
        .is_name_in_rs(spelling)
}

fn bracket_numbered(number: u8) -> Option<Bracket> {
    use Bracket::{BlockLike, Expression, Path, Pattern, Type, Unseen};

    for bracket in [Unseen, BlockLike, Expression, Path, Pattern, Type] {
        if bracket as u8 == number {
            return Some(bracket);
        }
    }
    None
}

fn fragment_numbered(number: u8) -> Option<Fragment> {
    use Fragment::{Block, Expr, Item, Literal, Meta, Pat, PatParam, Path, Stmt, Ty, Vis};

    // The others never get brackets.
    for fragment in [
        Block, Expr, Item, Literal, Meta, Pat, PatParam, Path, Stmt, Ty, Vis,
    ] {
        if fragment as u8 == number {
            return Some(fragment);
        }
    }
    None
}

impl Encode for SavedMacro {
    ghost format = { format_of_SavedMacro };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.writes.encode(out);
        self.asks.encode(out);
        self.names.encode(out);
        self.tokens.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(SavedMacro {
            writes: bool::decode(input)?,
            asks: bool::decode(input)?,
            names: Name::decode(input)?,
            tokens: SharedBytes::decode(input)?,
        })
    }
}

impl Encode for SavedToken {
    ghost format = { format_of_SavedToken };

    #[total]
    fn encode(&self, out: &mut Encoder) {
        self.kind.encode(out);
        self.bracket.encode(out);
        self.spelling.encode(out);
        self.mark.encode(out);
        self.krate.encode(out);
        self.is_joint.encode(out);
    }

    #[total]
    fn decode(input: &mut Decoder<'_>) -> Result<Self, DecodeError> {
        Ok(SavedToken {
            kind: u8::decode(input)?,
            bracket: u8::decode(input)?,
            spelling: Name::decode(input)?,
            mark: Option::decode(input)?,
            krate: Option::decode(input)?,
            is_joint: bool::decode(input)?,
        })
    }
}
