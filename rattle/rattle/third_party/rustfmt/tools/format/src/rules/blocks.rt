// Modified by Anthropic, 2026-12-14

//! Blocks, lists of items, and the expressions that end in a block.

use super::chains::is_plain_call;
use super::plan::{Plan, Step};
use super::{BlankLine, Rules, is_closer, split_at_token};
use crate::document::{Gap, INDENT, Mark, Piece, TOO_WIDE};
use crate::tree::Kind::{Parenthesized, Syntax};
use crate::tree::Node;
use syntax::{Form, TokenKind};

/// The widest `if` or `let` with an `else` that stays on one line.
const ELSE_WIDTH: usize = 50;

/// A `let` with an `else`, written as far as its `=`.
#[derive(Clone, Copy)]
pub(super) struct LetElse<'a> {
    whole: Mark,
    before_else: Mark,
    value: &'a Node<'a>,
}

impl<'a> Plan<'a> {
    fn braces(&mut self, node: &'a Node<'a>, may_join: bool) {
        let [opener, entries @ .., closer] = node.parts.as_slice() else {
            return self.sequence(Form::Block, node.parts.as_slice());
        };
        let line = if may_join {
            Piece::Break(Gap::Space)
        } else {
            Piece::Gap(Gap::Line)
        };

        self.node(opener);
        self.push(Piece::Indent);
        self.entries(entries, line);
        self.comments(closer, BlankLine::Drop);
        self.push(Piece::Dedent);

        if !entries.is_empty() {
            self.push(line);
        }
        self.node(closer);
    }

    pub(super) fn entries(&mut self, entries: &'a [Node<'a>], line: Piece<'a>) {
        for index in 0..entries.len() {
            let entry = &entries[index];
            if !entry.is(TokenKind::Comma) {
                self.push(line);
            }

            if entry.is(TokenKind::End) {
                return self.comments(entry, BlankLine::Drop);
            }
            if index > 0 {
                self.comments(entry, blank_line(&entries[index - 1], entry));
            }
            self.add(Step::Statement(entry, index + 1 == entries.len()));
        }
    }
}

impl<'a> Rules<'a> {
    /// A block that is a value, and so may stay on one line.
    pub(super) fn block(&mut self, node: &'a Node<'a>) {
        let group = self.document.open();
        self.then.braces(node, is_one_expression(node));
        self.then.close(group);
        self.then.add(Step::SetLastGroup(group));
    }

    /// Statements, arms or items, each on a line of its own.
    pub(super) fn body(&mut self, node: &'a Node<'a>) {
        let group = self.document.open();
        self.then.braces(node, false);
        self.then.add(Step::SetLastGroup(group));
    }

    pub(super) fn statement(&mut self, node: &'a Node<'a>, is_value: bool) {
        match node.kind {
            Syntax(Form::Block) => self.body(node),
            Syntax(Form::If) => self.if_else(node, is_value),
            Syntax(Form::Statement) => {
                for part in node.parts.as_slice() {
                    self.then.add(Step::Statement(part, false));
                }
            }
            _ => self.node(node),
        }
    }

    pub(super) fn if_else(&mut self, node: &'a Node<'a>, is_value: bool) {
        let [keyword, condition, block, rest @ ..] = node.parts.as_slice() else {
            return self.then.sequence(Form::If, node.parts.as_slice());
        };
        let may_join = is_value
            && is_one_expression(block)
            && matches!(rest, [_, otherwise] if is_one_expression(otherwise));

        self.comments(node, BlankLine::Drop);
        let group = self.document.open();
        self.then.node(keyword);
        self.then.add(Step::Condition(Form::If, condition));
        self.then.braces(block, may_join);

        if let [keyword, otherwise] = rest {
            self.then.spaced(keyword);
            self.then.space();
            match otherwise.kind {
                Syntax(Form::If) => self.then.add(Step::ElseIf(otherwise)),
                _ => self.then.braces(otherwise, may_join),
            }
        }
        if may_join {
            self.then.add(Step::CloseWithin(group, ELSE_WIDTH));
        }
    }

    /// If a condition breaks, its `{` moves down, unless the last line is as short as `})`.
    pub(super) fn condition(&mut self, parent: Form, node: &'a Node<'a>) {
        self.space();
        self.comments(node, BlankLine::Drop);

        let group = self.document.open();
        self.then.operands(node, None);
        let short_line = if parent == Form::Match {
            2 * INDENT
        } else {
            INDENT
        };
        self.then.push(Piece::BreakPast(Gap::Space, short_line));
        self.then.close(group);
    }

    /// What an arm has before its `=>`.
    pub(super) fn guarded_pattern(&mut self, parts: &'a [Node<'a>]) {
        let (pattern, guard) = split_at_token(parts, TokenKind::If);
        let group = self.document.open();
        self.then.sequence(Form::Arm, pattern);

        if let [keyword, condition] = guard {
            let ends_in_list = matches!(pattern, [.., end] if is_closer(end.last));
            let line = Piece::BreakPast(Gap::Space, if ends_in_list { INDENT } else { 0 });
            self.then.add(Step::MovablePair(line, keyword, condition));
            self.then.close(group);
        }
    }

    pub(super) fn let_statement(&mut self, parts: &'a [Node<'a>]) {
        let (head, otherwise) = split_at_token(parts, TokenKind::Else);
        let (pattern, initializer) = split_at_token(head, TokenKind::Eq);
        let ([equals, value], [keyword, block, semicolon]) = (initializer, otherwise) else {
            return self.then.sequence(Form::LetStatement, parts);
        };

        let whole = self.document.open();
        let before_else = self.document.open();
        self.then.sequence(Form::LetStatement, pattern);
        self.then.spaced(equals);
        self.then.add(Step::LetValue(LetElse {
            whole,
            before_else,
            value,
        }));

        self.then.node(keyword);
        self.then.space();
        self.then.braces(block, is_one_expression(block));
        self.then.node(semicolon);
        self.then.add(Step::CloseWithin(whole, ELSE_WIDTH));
    }

    pub(super) fn let_value(&mut self, statement: LetElse<'a>) {
        let value = statement.value;
        let pattern_breaks = self.document.width_since(statement.whole) >= TOO_WIDE;
        self.value(value);

        let is_list = matches!(
            value.kind,
            Parenthesized | Syntax(Form::Tuple | Form::Array)
        );
        let group = if !pattern_breaks && (is_list || is_plain_call(value)) {
            None
        } else {
            Some(statement.before_else)
        };
        self.then.add(Step::BreakBeforeElse(group));
    }

    /// Without a group to end, the break gets one of its own, so `) else {` stays together.
    pub(super) fn break_before_else(&mut self, group: Option<Mark>) {
        let group = match group {
            Some(open) => open,
            None => self.document.open(),
        };
        self.push(Piece::Break(Gap::Space));
        self.document.close(group);
    }
}

fn is_one_expression(node: &Node<'_>) -> bool {
    node.has_form(Form::Block)
        && !node.contains_comment
        && node.parts.len() == 3
        && !matches!(
            node.parts[1].kind,
            Syntax(Form::Statement | Form::LetStatement | Form::ItemStatement)
        )
}

fn blank_line(previous: &Node<'_>, next: &Node<'_>) -> BlankLine {
    match (next.kind, short_item(previous), short_item(next)) {
        (_, Some(above), Some(below)) if above == below => BlankLine::Drop,
        _ if has_no_body(previous) && has_no_body(next) => BlankLine::Keep,
        (Syntax(Form::Item | Form::Attribute), _, _) => BlankLine::Add,
        _ => BlankLine::Keep,
    }
}

/// Whether it is a member or a declaration that ends in `;`, like a constant.
fn has_no_body(node: &Node<'_>) -> bool {
    node.last == TokenKind::Semicolon
        && matches!(
            node.parts.last(),
            Some(Node {
                kind: Syntax(
                    Form::Ghost | Form::Const | Form::Static | Form::TypeAlias | Form::Function
                ),
                ..
            })
        )
}

/// The form of a `#![..]`, a `use` or a `mod name;`.
fn short_item(node: &Node<'_>) -> Option<Form> {
    match (node.kind, node.parts.last()?.kind) {
        (Syntax(Form::Attribute), _) => Some(Form::Attribute),
        (_, Syntax(form @ (Form::GhostUse | Form::Use | Form::Module)))
            if node.last == TokenKind::Semicolon => Some(form),
        _ => None,
    }
}
