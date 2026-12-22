// Modified by Anthropic, 2026-12-14

//! The layout rules, which turn a tree into a document.
//!
//! A rule writes to the document, and then plans what follows. Once it has planned something, or
//! called a rule that may have, it has to plan the rest too, since a write would come too early.

mod blocks;
mod chains;
mod lists;
mod plan;

use crate::document::{Document, Gap, Mark, Piece};
use crate::tree::Kind::{LogicClause, MacroBang, Syntax, Token, Verbatim, WhereClause};
use crate::tree::{Kind, Node, is_opener, is_postfix};
use plan::{Plan, Step};
use syntax::{Form, TokenKind};

pub(crate) fn lay_out(file: &[Node<'_>]) -> Vec<u8> {
    let document = Document::new();
    let mut rules = Rules {
        then: Plan::for_file(file),
        position: 0,
        previous: None,
        last_group: document.here(),
        overhang: 0,
        document,
    };
    while let Some(step) = rules.then.next() {
        rules.run(step);
    }
    rules.document.print()
}

#[derive(Drop)]
struct Rules<'a> {
    document: Document<'a>,
    /// What runs after the current step.
    then: Plan<'a>,
    /// The tokens before this have had their comments written.
    position: usize,
    /// The token that the document ends in, unless it is empty or ends in a comment.
    previous: Option<TokenKind>,
    /// The group of the list or block that ended last.
    last_group: Mark,
    /// How much of the last list is on its first line, if its last element hangs below that.
    overhang: usize,
}

/// What to do about a blank line before a token.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BlankLine {
    Drop,
    Keep,
    Add,
}

/// How far a sequence has got.
#[derive(Clone, Copy)]
struct Sequence<'a> {
    form: Form,
    /// The part that was written last, and those after it.
    parts: &'a [Node<'a>],
    bounds: Mark,
    has_bounds: bool,
}

impl<'a> Rules<'a> {
    fn run(&mut self, step: Step<'a>) {
        match step {
            Step::Push(piece) => self.push(piece),
            Step::PushIfBroken(mark, piece) => self.document.push_if_broken(mark, piece),
            Step::CloseWithin(group, limit) => self.document.close_within(group, limit),
            Step::SetLastGroup(group) => self.last_group = group,
            Step::Comments(node, blank_line) => self.comments(node, blank_line),
            Step::Node(node) => self.node(node),
            Step::Part(parent, node) => self.part(parent, node),
            Step::LaterParts(form, parts) => self.later_parts(form, parts),
            Step::NextPart(sequence) => self.next_part(sequence),
            Step::Value(node) => self.value(node),
            Step::MovablePair(line, first, second) => self.movable_pair(line, first, second),
            Step::Body(node) => self.body(node),
            Step::Statement(node, is_value) => self.statement(node, is_value),
            Step::ElseIf(node) => self.if_else(node, false),
            Step::Condition(parent, node) => self.condition(parent, node),
            Step::LetValue(statement) => self.let_value(statement),
            Step::BreakBeforeElse(group) => self.break_before_else(group),
            Step::Operands(node, next) => self.then.operands(node, next),
            Step::AfterReceiver(chain, receiver) => self.after_receiver(chain, receiver),
            Step::AfterLink(chain, link, start) => self.after_link(chain, link, start),
            Step::GroupedElements(form, inside, closer) => {
                self.grouped_elements(form, inside, closer)
            }
            Step::CloseList(group, limit, spare) => self.close_list(group, limit, spare),
            Step::HangingElements(elements) => self.hanging_elements(elements),
            Step::CloseHanging(hanging) => self.close_hanging(hanging),
        }
    }

    fn node(&mut self, node: &'a Node<'a>) {
        self.comments(node, BlankLine::Drop);
        let parts = node.parts.as_slice();

        match node.kind {
            Token(_) | MacroBang | Verbatim => {
                self.push(Piece::Text(node.first.text));
                self.previous = Some(if node.kind == Verbatim {
                    TokenKind::Unknown
                } else {
                    node.last
                });
            }
            Kind::Parenthesized => self.then.sequence(Form::Tuple, parts),
            Kind::Hint => self.then.sequence(Form::Attribute, parts),
            WhereClause => self.then.where_clause(parts, true),
            LogicClause => self.then.predicates(parts, Gap::Space, false),
            Syntax(form) => self.form(form, node),
        }
    }

    fn form(&mut self, form: Form, node: &'a Node<'a>) {
        let parts = node.parts.as_slice();
        match (form, parts) {
            (Form::Block, _) => self.block(node),
            (Form::If, _) => self.if_else(node, true),
            (Form::While | Form::For | Form::Match, [keywords @ .., condition, body]) => {
                self.then.sequence(form, keywords);
                self.then.add(Step::Condition(form, condition));
                self.then.add(Step::Body(body));
            }
            (Form::Arm, [head @ .., arrow, value]) => {
                self.guarded_pattern(head);
                self.then.spaced(arrow);
                self.then.add(Step::Value(value));
            }
            (Form::StructLiteral | Form::StructPattern, [name, fields @ ..]) => {
                self.then.node(name);
                self.then.space();
                self.then.list(form, fields);
            }
            // Its text in the syntax includes the white space after it.
            (Form::ItemStatement, _) => {
                self.then.sequence(form, parts);
                self.then.push(Piece::Join);
            }
            (Form::LetStatement, _) => self.let_statement(parts),
            (Form::Binary, [_, operator, _]) if !is_assignment(operator.kind) => {
                self.operators(node)
            }
            (Form::OrPattern, _) => self.alternatives(parts),
            _ if is_postfix(form) => self.postfix(parts),
            _ if lists::is_list(form, node.first.kind) => self.then.list(form, parts),
            _ => self.then.sequence(form, parts),
        }
    }

    /// All of a sequence's parts but the first.
    fn later_parts(&mut self, form: Form, parts: &'a [Node<'a>]) {
        self.next_part(Sequence {
            form,
            parts,
            bounds: self.document.here(),
            has_bounds: false,
        });
    }

    /// Picks the gap from the parts on either side.
    fn next_part(&mut self, mut sequence: Sequence<'a>) {
        let (form, [previous, rest @ ..]) = (sequence.form, sequence.parts) else {
            return;
        };
        let [part, after @ ..] = rest else {
            return;
        };

        match (previous.kind, part.kind) {
            (_, Syntax(Form::Clause)) => {
                self.push(Piece::Indent);
                self.new_line();
                if previous.kind == part.kind {
                    self.comments(part, BlankLine::Keep);
                }
                self.node(part);
                self.then.push(Piece::Dedent);
            }
            (_, WhereClause) => {
                self.new_line();
                let ends_item = matches!(after, [next, ..] if next.is(TokenKind::Semicolon));
                self.then.where_clause(part.parts.as_slice(), !ends_item);
            }
            (_, LogicClause) if form == Form::Function => {
                self.then
                    .predicates(part.parts.as_slice(), Gap::Line, false);
            }
            (_, Token(TokenKind::Semicolon)) => self.node(part),
            (LogicClause, _) if form == Form::Function => {
                self.new_line();
                self.part(form, part);
            }
            (Syntax(Form::Clause | Form::Attribute) | WhereClause, _) if !is_generic(form) => {
                self.new_line();
                self.part(form, part);
            }
            (operator, _) if is_assignment(operator) && assigns(form) => self.value(part),
            (_, Token(TokenKind::Plus)) => {
                if !sequence.has_bounds {
                    (sequence.bounds, sequence.has_bounds) = (self.document.open(), true);
                }
                self.then.indented(Piece::Break(Gap::Space), part);
            }
            (Token(TokenKind::Plus), _) => {
                self.then.indented(Piece::Gap(Gap::Space), part);
                self.then.close(sequence.bounds);
            }
            // Parameters break before a result type does.
            (Token(TokenKind::Arrow), _) if form != Form::Closure => {
                let parameters = self.last_group;
                self.then.spaced(part);
                self.then.close(parameters);
            }
            _ => {
                if needs_space(form, previous.kind, part) {
                    self.space();
                }
                self.part(form, part);
            }
        }

        sequence.parts = rest;
        self.then.add(Step::NextPart(sequence));
    }

    /// A node whose layout may depend on its parent.
    fn part(&mut self, parent: Form, node: &'a Node<'a>) {
        let is_braced = node.first.kind == TokenKind::OpenBrace;
        match (parent, node.kind) {
            (Form::Function | Form::Loop | Form::DoFinally, Syntax(Form::Block)) => self.body(node),
            (Form::Enum | Form::Variant, _) if is_braced => {
                self.then.list(parent, node.parts.as_slice())
            }
            (_, Syntax(Form::List)) if is_braced => self.body(node),
            _ => self.node(node),
        }
    }

    /// What follows a `=` or a `=>`. It moves down if its first line doesn't fit.
    fn value(&mut self, node: &'a Node<'a>) {
        let moved = self.document.open();
        self.break_before(node, Piece::Break(Gap::Space));
        self.document.close(moved);
        self.then.indented_if_broken(moved, node);
    }

    /// An operator or a keyword with what follows it. Both are indented if `line` breaks.
    fn movable_pair(&mut self, line: Piece<'a>, first: &'a Node<'a>, second: &'a Node<'a>) {
        let moved = self.break_before(first, line);
        self.then.indented_if_broken(moved, first);
        self.then.space();
        self.then.indented_if_broken(moved, second);
    }

    /// Writes the comments before a node, unless they are written already.
    fn comments(&mut self, node: &Node<'a>, mut blank_line: BlankLine) {
        if node.first.position < self.position {
            return;
        }
        self.position = node.first.position.saturating_add(1);

        let mut after_opener = starts_list(self.previous);
        let mut newlines: usize = 0;
        let mut rest = node.first.trivia;
        while let [byte, after @ ..] = rest {
            if *byte != b'/' {
                newlines = newlines.saturating_add((*byte == b'\n') as usize);
                rest = after;
                continue;
            }

            let (comment, later) = rest.split_at(syntax::unit_len(rest));
            if self.previous.is_some() && newlines == 0 {
                self.push(Piece::TrailingComment(comment));
            } else {
                let is_apart = newlines > 1 && !after_opener;
                self.push(Piece::Gap(if is_apart { Gap::BlankLine } else { Gap::Line }));
                self.push(Piece::Text(comment));
                blank_line = BlankLine::Keep;
                after_opener = false;
            }
            self.new_line();
            self.previous = None;
            newlines = 0;
            rest = later;
        }

        let is_apart = blank_line == BlankLine::Add
            || (blank_line == BlankLine::Keep && newlines > 1);
        if is_apart && !after_opener && !ends_element(node.first.kind) {
            self.push(Piece::Gap(Gap::BlankLine));
        }
    }

    /// A comment before the node forces the break.
    fn break_before(&mut self, node: &Node<'a>, piece: Piece<'a>) -> Mark {
        if node.follows_comment() {
            self.new_line();
        }
        let mark = self.document.here();
        self.push(piece);
        mark
    }

    fn space(&mut self) {
        self.push(Piece::Gap(Gap::Space));
    }

    fn new_line(&mut self) {
        self.push(Piece::Gap(Gap::Line));
    }

    fn push(&mut self, piece: Piece<'a>) {
        self.document.push(piece);
    }
}

fn needs_space(form: Form, left: Kind, right: &Node<'_>) -> bool {
    use TokenKind as T;

    match (left, right.kind) {
        // In antt, `--` starts a comment.
        (Token(T::Minus), _) => right.first.kind == T::Minus,
        (Token(T::Dot), _) => false,
        _ if right.first.kind == T::Dot => false,
        (Token(T::At), _) | (_, Token(T::Eq)) => true,
        (Token(T::Identifier), Kind::Parenthesized)
            if matches!(form, Form::Attribute | Form::Tuple) => { false }
        (MacroBang, Verbatim) => right.first.kind == T::OpenBrace,
        (_, MacroBang | Token(T::Comma | T::Colon | T::ColonColon | T::DotDot | T::DotDotEq)) => {
            false
        }
        (_, Token(T::CloseParen | T::OpenBracket | T::CloseBracket | T::Lt | T::Gt)) => false,
        (Token(T::OpenParen | T::OpenBracket | T::Lt | T::ColonColon | T::Pound), _) => false,
        (Token(T::And | T::Question | T::DotDot | T::DotDotEq), _) => false,
        (Token(T::Bang), _) if form == Form::Impl => right.first.kind == T::OpenBrace,
        (Token(T::Bang), _) => form != Form::Unary,
        (Token(T::Star), _) => form == Form::Clause,
        (_, Token(T::Star)) => form != Form::Clause,
        (Token(T::Or), _) | (_, Token(T::Or)) => form != Form::List,
        (_, Syntax(Form::List | Form::TupleFields)) =>
            !matches!(right.first.kind, T::OpenParen | T::Lt),
        _ => form != Form::Path && form != Form::Restricted,
    }
}

fn is_generic(form: Form) -> bool {
    matches!(
        form,
        Form::LifetimeParameter | Form::TypeParameter | Form::ConstParameter | Form::LevelParameter
    )
}

fn assigns(form: Form) -> bool {
    matches!(
        form,
        Form::Binary
            | Form::LetStatement
            | Form::Const
            | Form::Static
            | Form::TypeAlias
            | Form::Variant
    )
}

fn is_assignment(kind: Kind) -> bool {
    use TokenKind as T;

    matches!(
        kind,
        Token(T::Eq | T::PlusEq | T::MinusEq | T::StarEq | T::SlashEq | T::PercentEq)
            | Token(T::AndEq | T::OrEq | T::CaretEq | T::ShlEq | T::ShrEq)
    )
}

fn is_closer(token: TokenKind) -> bool {
    matches!(
        token,
        TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace
    )
}

fn starts_list(token: Option<TokenKind>) -> bool {
    match token {
        Some(token) => is_opener(token) || token == TokenKind::Lt,
        None => false,
    }
}

fn ends_element(token: TokenKind) -> bool {
    is_closer(token) || token == TokenKind::Gt || token == TokenKind::Comma
}

/// The parts before the first such token, and the rest.
fn split_at_token<'n, 'a>(
    parts: &'n [Node<'a>],
    token: TokenKind,
) -> (&'n [Node<'a>], &'n [Node<'a>]) {
    for index in 0..parts.len() {
        if parts[index].is(token) {
            return parts.split_at(index);
        }
    }
    parts.split_at(parts.len())
}
