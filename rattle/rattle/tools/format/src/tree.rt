// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tree with every token and comment of a file.
//!
//! The parser's tree leaves out bodies, parentheses, and most keywords and punctuation. But each of
//! its nodes has a span, so the missing tokens are found by lexing the text between its children.

use crate::Error;
use std::mem;
use syntax::{AnyNode, BodyText, File, Form, Reader, Scratch, Step, TokenKind};
use walk::Preorder;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Token(TokenKind),
    /// The `!` after a macro's name.
    MacroBang,
    /// Text that antt or a macro reads. It is kept as it is written.
    Verbatim,
    Parenthesized,
    /// An attribute that the parser leaves out, such as a statement's.
    Hint,
    WhereClause,
    /// A `logic l` with no `where` before it.
    LogicClause,
    /// A `List` with no delimiters gets no node: its parts belong to its parent. So do those of the
    /// inner links of a chain like `a.b()?.c`.
    Syntax(Form),
}

pub(crate) struct Node<'a> {
    pub(crate) kind: Kind,
    pub(crate) first: Token<'a>,
    pub(crate) last: TokenKind,
    pub(crate) contains_comment: bool,
    pub(crate) parts: Vec<Node<'a>>,
}

/// Drops the nodes in a loop, so that a deep tree can't overflow the stack.
impl Drop for Node<'_> {
    fn drop(&mut self) {
        while let Some(mut part) = self.parts.pop() {
            self.parts.append(&mut part.parts);
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Token<'a> {
    pub(crate) kind: TokenKind,
    /// How many tokens come before it.
    pub(crate) position: usize,
    /// The white space and comments before it.
    pub(crate) trivia: &'a [u8],
    pub(crate) text: &'a [u8],
}

impl<'a> Token<'a> {
    fn new(kind: TokenKind, trivia: &'a str, text: &'a str) -> Self {
        Token {
            kind,
            position: 0,
            trivia: trivia.as_bytes(),
            text: text.as_bytes(),
        }
    }
}

impl Node<'_> {
    pub(crate) fn is(&self, token: TokenKind) -> bool {
        self.kind == Kind::Token(token)
    }

    pub(crate) fn has_form(&self, form: Form) -> bool {
        self.kind == Kind::Syntax(form)
    }

    pub(crate) fn follows_comment(&self) -> bool {
        self.first.trivia.contains(&b'/')
    }
}

/// A file's items, and then an `End` token.
pub(crate) fn read<'a>(file: &'a File<'a>) -> Result<Vec<Node<'a>>, Error> {
    if let Some(&(span, error)) = file.errors().first() {
        return Err(Error::Syntax {
            origin: 0,
            span,
            error,
        });
    }

    let mut builder = Builder {
        parts: Vec::new(),
        open: Vec::new(),
        before_body: None,
        count: 0,
    };
    let mut reader = file.reader();
    while let Some(body) = builder.read_to_body(&mut reader) {
        builder.body(body)?;
    }

    let items = mem::replace(&mut builder.parts, Vec::new());
    push_form(&mut builder.parts, file.root().form(), items);
    let end = Token::new(TokenKind::End, reader.rest().as_str(), "");
    builder.push(Kind::Token(TokenKind::End), end);
    Ok(mem::replace(&mut builder.parts, Vec::new()))
}

#[derive(Drop)]
struct Builder<'a> {
    /// Those of the innermost unfinished node.
    parts: Vec<Node<'a>>,
    open: Vec<Open<'a>>,
    /// The space and comments before a body, until its `{` is read.
    before_body: Option<&'a [u8]>,
    /// Of the tokens so far.
    count: usize,
}

/// A node that the reader is inside.
#[derive(Drop)]
enum Open<'a> {
    Own {
        siblings: Vec<Node<'a>>,
        text: &'a [u8],
    },
    /// Its parts belong to its parent.
    Flat,
}

impl<'a> Builder<'a> {
    /// Reads a file until it has passed a function's body, which is left to the caller.
    fn read_to_body(&mut self, reader: &mut Reader<'a, 'a>) -> Option<BodyText<'a>> {
        loop {
            let step = reader.step()?;
            self.lex(reader);
            if let Some(body) = step.body() {
                self.before_body = Some(take_leaf(reader, TokenKind::OpenBrace).trivia);
                return Some(body);
            }
            self.follow(step, reader);
        }
    }

    fn body(&mut self, text: BodyText<'a>) -> Result<(), Error> {
        let origin = text.span().start();
        let body = match syntax::parse_body_text(text, &mut Scratch::new()) {
            Ok(body) => body,
            Err((span, error)) => {
                return Err(Error::Syntax {
                    origin,
                    span,
                    error,
                });
            }
        };

        self.enter(text.as_str());
        let mut reader = body.reader();
        while let Some(step) = reader.step() {
            self.lex(&mut reader);
            self.follow(step, &mut reader);
        }
        Ok(())
    }

    fn follow<'t>(&mut self, step: Step<'t, 'a>, reader: &mut Reader<'t, 'a>) {
        match step {
            Step::Enter { node, .. } if node.form() == Form::Token => {
                let token = node.token();
                let kind = if is_opener(token) {
                    Kind::Verbatim
                } else {
                    Kind::Token(token)
                };
                self.push(kind, take_leaf(reader, token));
            }
            Step::Enter { node, parent, .. } if continues_chain(node, parent) => {
                self.open.push(Open::Flat)
            }
            Step::Enter { written, .. } => self.enter(written.as_str()),
            Step::Leave(node) => self.leave(node.form()),
        }
    }

    fn enter(&mut self, text: &'a str) {
        let siblings = mem::replace(&mut self.parts, Vec::new());
        self.open.push(Open::Own {
            siblings,
            text: text.as_bytes(),
        });
    }

    /// A file's root is never open.
    fn leave(&mut self, form: Form) {
        if let Some(Open::Own { siblings, text }) = self.open.pop() {
            let mut parts = mem::replace(&mut self.parts, siblings);
            if form == Form::Item
                && (calls_derive_macro(parts.as_slice()) || is_skipped(parts.as_slice()))
            {
                parts = as_written(parts.as_slice(), text);
            }
            if form != Form::Attribute {
                parts = with_hints(parts);
            }
            push_form(&mut self.parts, form, parts);
        }
    }

    /// Pushes the tokens that the reader has gone past.
    fn lex<'t>(&mut self, reader: &mut Reader<'t, 'a>) {
        while let Some(found) = reader.take_token() {
            let kind = match found.kind {
                // The parser keeps every other `!` in its tree.
                TokenKind::Bang => Kind::MacroBang,
                token => Kind::Token(token),
            };
            self.push(kind, Token::new(found.kind, found.trivia, found.text));
            if found.kind == TokenKind::CloseParen {
                close_parentheses(&mut self.parts);
            }
        }
    }

    fn push(&mut self, kind: Kind, mut token: Token<'a>) {
        if let Some(trivia) = self.before_body.take() {
            token.trivia = trivia;
        }
        token.position = self.count;
        self.count = self.count.saturating_add(1);
        self.parts.push(leaf(kind, token));
    }
}

fn take_leaf<'t, 'a>(reader: &mut Reader<'t, 'a>, kind: TokenKind) -> Token<'a> {
    let trivia = reader.take().as_str();
    reader.pass();
    let text = reader.take().as_str();
    Token::new(kind, trivia, text)
}

fn leaf<'a>(kind: Kind, first: Token<'a>) -> Node<'a> {
    Node {
        kind,
        first,
        last: first.kind,
        contains_comment: false,
        parts: Vec::new(),
    }
}

fn continues_chain(node: AnyNode<'_>, parent: AnyNode<'_>) -> bool {
    is_postfix(parent.form())
        && is_postfix(node.form())
        && node.span().start() == parent.span().start()
}

/// A macro sees every token of the item that it derives for, even a trailing comma.
fn calls_derive_macro(item: &[Node<'_>]) -> bool {
    for attribute in item {
        if attribute.has_form(Form::Attribute)
            && let [head @ .., arguments, _] = attribute.parts.as_slice()
            && has_word(head, "derive")
            && !are_built_in(arguments.parts.as_slice())
        {
            return true;
        }
    }
    false
}

/// Whether it has an attribute like `#[rattlefmt::skip]`, with any tool's name.
fn is_skipped(item: &[Node<'_>]) -> bool {
    for attribute in item {
        if attribute.has_form(Form::Attribute) && names_skip(attribute) {
            return true;
        }
    }
    false
}

fn names_skip(attribute: &Node<'_>) -> bool {
    let (mut walk, mut follows_colons) = (Preorder::new(attribute), false);
    while let Some(node) = walk.next() {
        if !node.parts.is_empty() {
            walk.enter_refs(node.parts.as_slice());
        } else if follows_colons && node.first.text == b"skip" {
            return true;
        } else {
            follows_colons = node.is(TokenKind::ColonColon);
        }
    }
    false
}

fn has_word(nodes: &[Node<'_>], word: &str) -> bool {
    for node in nodes {
        if node.first.text == word.as_bytes() {
            return true;
        }
    }
    false
}

fn are_built_in(derives: &[Node<'_>]) -> bool {
    for part in derives {
        let is_plain = match std::str::from_utf8(part.first.text) {
            Ok("(" | "," | ")" | "Clone" | "Copy" | "Drop" | "Eq" | "PartialEq") => {
                part.parts.is_empty()
            }
            _ => false,
        };
        if !is_plain {
            return false;
        }
    }
    true
}

/// Replaces some nodes with one that has all their text.
fn as_written<'a>(nodes: &[Node<'a>], text: &'a [u8]) -> Vec<Node<'a>> {
    let mut whole = Vec::new();
    if let [first, .., last] = nodes {
        whole.push(Node {
            kind: Kind::Verbatim,
            first: Token {
                text,
                ..first.first
            },
            last: last.last,
            contains_comment: false,
            parts: Vec::new(),
        });
    }
    whole
}

fn push_form<'a>(out: &mut Vec<Node<'a>>, form: Form, mut parts: Vec<Node<'a>>) {
    match parts.first().map(|part| part.kind) {
        // The parentheses were this node's own, as a tuple's are.
        Some(Kind::Parenthesized) if parts.len() == 1 && !encloses_bound(&parts[0]) => {
            parts[0].kind = Kind::Syntax(form);
            out.append(&mut parts);
        }
        Some(Kind::Token(TokenKind::Where)) => push_parent(out, Kind::WhereClause, parts),
        Some(Kind::Syntax(Form::Logic)) if form == Form::List => {
            push_parent(out, Kind::LogicClause, parts)
        }
        Some(first) if form == Form::List && !opens_list(first) => out.append(&mut parts),
        _ => push_parent(out, Kind::Syntax(form), parts),
    }
}

fn encloses_bound(parentheses: &Node<'_>) -> bool {
    matches!(parentheses.parts.get(1), Some(inner) if inner.has_form(Form::TraitBound))
}

/// Makes one node of each `#[..]` among the tokens.
fn with_hints<'a>(parts: Vec<Node<'a>>) -> Vec<Node<'a>> {
    let (mut out, mut hint) = (Vec::with_capacity(parts.len()), Vec::new());
    for part in parts {
        let is_last = part.is(TokenKind::CloseBracket);
        if hint.is_empty() && !part.is(TokenKind::Pound) {
            out.push(part);
        } else {
            hint.push(part);
        }
        if is_last {
            push_parent(&mut out, Kind::Hint, mem::replace(&mut hint, Vec::new()));
        }
    }
    out.append(&mut hint);
    out
}

/// Makes one node of everything from the last `(` on.
fn close_parentheses(nodes: &mut Vec<Node<'_>>) {
    let mut parts = Vec::new();
    while let Some(node) = nodes.pop() {
        let is_first = node.is(TokenKind::OpenParen);
        parts.push(node);
        if is_first {
            break;
        }
    }
    parts.reverse();
    push_parent(nodes, Kind::Parenthesized, with_hints(parts));
}

/// A form with no tokens gets no node.
fn push_parent<'a>(out: &mut Vec<Node<'a>>, kind: Kind, parts: Vec<Node<'a>>) {
    if !parts.is_empty() {
        out.push(Node {
            kind,
            first: parts[0].first,
            last: parts[parts.len() - 1].last,
            contains_comment: contain_comment(parts.as_slice()),
            parts,
        });
    }
}

/// Whether a comment lies in or between these nodes.
pub(crate) fn contain_comment(nodes: &[Node<'_>]) -> bool {
    for index in 0..nodes.len() {
        if nodes[index].contains_comment || (index > 0 && nodes[index].follows_comment()) {
            return true;
        }
    }
    false
}

pub(crate) fn is_opener(token: TokenKind) -> bool {
    matches!(
        token,
        TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace
    )
}

fn opens_list(kind: Kind) -> bool {
    match kind {
        Kind::Token(TokenKind::Lt | TokenKind::Or | TokenKind::OrOr | TokenKind::For) => true,
        Kind::Token(token) => is_opener(token),
        _ => false,
    }
}

pub(crate) fn is_postfix(form: Form) -> bool {
    matches!(
        form,
        Form::Call | Form::MethodCall | Form::FieldAccess | Form::Try | Form::Await
    )
}
