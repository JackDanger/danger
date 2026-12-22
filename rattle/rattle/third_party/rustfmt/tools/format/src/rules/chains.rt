// Modified by Anthropic, 2026-12-14

//! Chains of operators and of method calls, which break before each link.

use super::lists::CALL_WIDTH;
use super::plan::{Plan, Step};
use super::{Rules, split_at_token};
use crate::document::{Gap, INDENT, Mark, Piece, TOO_WIDE};
use crate::tree::Kind::{Parenthesized, Syntax};
use crate::tree::Node;
use syntax::{Form, TokenKind};

/// The widest chain of methods and fields that stays on one line.
const CHAIN_WIDTH: usize = 60;

/// How far a chain of methods and fields has got.
#[derive(Clone, Copy)]
pub(super) struct Chain<'a> {
    group: Mark,
    /// A link is indented if this broke.
    moved: Mark,
    /// The links that are left.
    links: &'a [Node<'a>],
    may_break: bool,
    /// Whether a part took several lines. Then the dots line up with its last.
    is_aligned: bool,
    /// Where the latest arguments start, if they are long.
    long_arguments: Option<Mark>,
}

impl<'a> Plan<'a> {
    /// Repeats of one operator share a group, so they break together. `next` is the one after this node.
    pub(super) fn operands(&mut self, node: &'a Node<'a>, next: Option<TokenKind>) {
        let (Syntax(Form::Binary), [left, operator, right]) = (node.kind, node.parts.as_slice())
        else {
            return self.node(node);
        };
        if matches!(next, Some(token) if !operator.is(token)) {
            return self.node(node);
        }

        self.add(Step::Operands(left, Some(operator.last)));
        if left.has_form(Form::Let) || right.has_form(Form::Let) {
            self.new_line();
        }
        let line = Piece::BreakPast(Gap::Space, INDENT);
        self.add(Step::MovablePair(line, operator, right));
    }

    fn link(&mut self, part: &'a Node<'a>) {
        match part.kind {
            Syntax(Form::List) => self.list(Form::Call, part.parts.as_slice()),
            _ => self.node(part),
        }
    }
}

impl<'a> Rules<'a> {
    pub(super) fn operators(&mut self, node: &'a Node<'a>) {
        let group = self.document.open();
        self.then.operands(node, None);
        self.then.close(group);
    }

    pub(super) fn alternatives(&mut self, parts: &'a [Node<'a>]) {
        let group = self.document.open();
        for part in parts {
            if part.is(TokenKind::Or) {
                self.then.push(Piece::Break(Gap::Space));
                self.then.node(part);
                self.then.space();
            } else {
                self.then.node(part);
            }
        }
        self.then.close(group);
    }

    /// A chain with two dots or more may break before each.
    pub(super) fn postfix(&mut self, parts: &'a [Node<'a>]) {
        let (receiver, links) = split_at_token(parts, TokenKind::Dot);
        let group = self.document.open();
        let moved = self.document.open();
        for part in receiver {
            self.then.link(part);
        }

        let chain = Chain {
            group,
            moved,
            links,
            may_break: has_two_dots(links),
            is_aligned: false,
            long_arguments: None,
        };
        self.then.add(Step::AfterReceiver(chain, receiver));
    }

    pub(super) fn after_receiver(&mut self, mut chain: Chain<'a>, receiver: &'a [Node<'a>]) {
        chain.is_aligned = self.document.width_since(chain.group) >= TOO_WIDE;
        if chain.is_aligned
            && let [.., last] = receiver
            && matches!(last.kind, Parenthesized | Syntax(Form::Index))
        {
            self.document.close(chain.moved);
        }
        chain.may_break |=
            matches!(chain.links, [dot, ..] if chain.is_aligned || dot.follows_comment());
        self.next_link(chain);
    }

    fn next_link(&mut self, mut chain: Chain<'a>) {
        let [part, rest @ ..] = chain.links else {
            return self.close_chain(chain);
        };
        chain.links = rest;

        if chain.may_break && part.is(TokenKind::Dot) {
            if chain.is_aligned {
                self.push(Piece::Break(Gap::Nothing));
            } else {
                chain.moved = self.break_before(part, Piece::BreakPast(Gap::Nothing, INDENT));
            }
        }

        let start = self.document.here();
        self.document.push_if_broken(chain.moved, Piece::Indent);
        self.then.link(part);
        self.then.add(Step::AfterLink(chain, part, start));
    }

    pub(super) fn after_link(&mut self, mut chain: Chain<'a>, part: &'a Node<'a>, start: Mark) {
        self.document.push_if_broken(chain.moved, Piece::Dedent);

        if !part.is(TokenKind::Question) {
            let width = self.document.width_since(start);
            let is_long = part.has_form(Form::List) && width > CALL_WIDTH;
            chain.long_arguments = if is_long { Some(start) } else { None };
            chain.is_aligned |= is_long && width >= TOO_WIDE;
        }
        self.next_link(chain);
    }

    /// If the last call's arguments break anyway, the chain is measured without them.
    fn close_chain(&mut self, chain: Chain<'a>) {
        let limit = CHAIN_WIDTH.saturating_sub(self.overhang);
        match chain.long_arguments {
            _ if !chain.may_break => {}
            Some(end) => self.document.close_at(chain.group, end, limit, 0),
            None => self.document.close_within(chain.group, CHAIN_WIDTH),
        }
    }
}

pub(super) fn has_two_dots(parts: &[Node<'_>]) -> bool {
    match split_at_token(parts, TokenKind::Dot).1 {
        [_, rest @ ..] => !split_at_token(rest, TokenKind::Dot).1.is_empty(),
        [] => false,
    }
}

/// Whether this is a call that can break only between its arguments.
pub(super) fn is_plain_call(node: &Node<'_>) -> bool {
    matches!(
        node.kind,
        Syntax(Form::Call | Form::MethodCall | Form::Macro)
    ) && node.first.kind != TokenKind::OpenParen
        && !has_two_dots(node.parts.as_slice())
}
