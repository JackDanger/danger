// Modified by Anthropic, 2026-12-14

//! Lists with commas. A list that breaks has one element on each line, and a trailing comma.

use super::chains::{has_two_dots, is_plain_call};
use super::plan::{Plan, Step};
use super::{BlankLine, Rules, split_at_token};
use crate::document::{Gap, Mark, Piece, TOO_WIDE};
use crate::tree::Kind::{Syntax, Token};
use crate::tree::{Node, contain_comment};
use syntax::{Form, TokenKind};
use walk::Preorder;

// The most that a list on one line may have between its delimiters.
pub(super) const CALL_WIDTH: usize = 60;

const STRUCT_WIDTH: usize = 20;

const VARIANT_WIDTH: usize = 37;

/// Simple elements up to this wide can share a line.
const SHORT_ELEMENT_WIDTH: usize = 10;

/// A list whose last element may hang.
#[derive(Clone, Copy)]
pub(super) struct Hanging<'a> {
    elements: &'a [Node<'a>],
    /// The elements move down if this group breaks.
    moved: Mark,
    start: Mark,
}

impl<'a> Plan<'a> {
    /// `form` says what the list belongs to.
    pub(super) fn list(&mut self, form: Form, parts: &'a [Node<'a>]) {
        let [opener, inside @ .., closer] = parts else {
            return self.sequence(form, parts);
        };

        self.node(opener);
        if matches!(form, Form::Call | Form::Array)
            && !closer.follows_comment()
            && last_hangs(inside)
        {
            self.add(Step::HangingElements(split_comma(inside).0));
        } else {
            self.add(Step::GroupedElements(form, inside, closer));
        }
        self.node(closer);
    }

    /// A comma goes before any comment that it follows.
    fn elements(&mut self, elements: &'a [Node<'a>], separator: Piece<'a>, blank_line: BlankLine) {
        let mut follows_element = false;
        for element in elements {
            let is_comma = element.is(TokenKind::Comma);
            // The source may leave out the comma before `logic`.
            if is_comma || (follows_element && element.has_form(Form::Logic)) {
                self.push(Piece::Comma);
                self.push(separator);
            }
            follows_element = !is_comma;

            if is_comma {
                self.comments(element, BlankLine::Drop);
            } else {
                self.comments(element, blank_line);
                self.node(element);
            }
            if element.is(TokenKind::Or)
                || element.is(TokenKind::Colon)
                || element.kind == crate::tree::Kind::Hint
            {
                self.space();
            }
        }
    }

    pub(super) fn where_clause(&mut self, parts: &'a [Node<'a>], ends_in_comma: bool) {
        if let [keyword, predicates @ ..] = parts {
            self.node(keyword);
            self.predicates(predicates, Gap::Line, ends_in_comma);
        }
    }

    /// `gap` goes before each one.
    pub(super) fn predicates(&mut self, parts: &'a [Node<'a>], gap: Gap, ends_in_comma: bool) {
        let (predicates, comma) = split_comma(parts);

        self.push(Piece::Indent);
        self.push(Piece::Gap(gap));
        self.elements(predicates, Piece::Gap(gap), BlankLine::Drop);
        if ends_in_comma && matches!(predicates, [.., last] if !last.has_form(Form::Logic)) {
            self.push(Piece::Comma);
        }
        self.push(Piece::Dedent);
        if let Some(comma) = comma {
            self.comments(comma, BlankLine::Drop);
        }
    }
}

impl<'a> Rules<'a> {
    pub(super) fn grouped_elements(
        &mut self,
        form: Form,
        inside: &'a [Node<'a>],
        closer: &'a Node<'a>,
    ) {
        let (elements, comma) = split_comma(inside);
        let is_single = split_at_token(elements, TokenKind::Comma).1.is_empty();
        let (padding, limit) = match form {
            Form::StructLiteral | Form::StructPattern => (Gap::Space, STRUCT_WIDTH),
            Form::Variant => (Gap::Space, VARIANT_WIDTH),
            Form::NamedFields | Form::Enum => (Gap::Space, 0),
            Form::List | Form::TuplePattern | Form::ImportGroup => (Gap::Nothing, TOO_WIDE),
            _ => (Gap::Nothing, if is_single { TOO_WIDE } else { CALL_WIDTH }),
        };
        let edge = if elements.is_empty() {
            Piece::Gap(Gap::Nothing)
        } else {
            Piece::Break(padding)
        };

        let group = self.document.open();
        self.push(Piece::Indent);
        self.push(edge);
        if can_fill(form, elements) {
            let filled = self.document.open();
            self.then.elements(elements, Piece::Fill, BlankLine::Drop);
            self.then.close(filled);
        } else {
            let blank_line = if limit == 0 {
                BlankLine::Keep
            } else {
                BlankLine::Drop
            };
            self.then
                .elements(elements, Piece::Break(Gap::Space), blank_line);
        }

        // No comma may follow the `..` of a struct, and `(a)` isn't a tuple.
        let rest = split_at_token(elements, TokenKind::DotDot).1;
        let has_dots = !rest.is_empty() || ends_in_range(elements);
        let ends_in_rest = rest.len() == 1 || (form == Form::StructLiteral && has_dots);
        let is_tuple = matches!(form, Form::Tuple | Form::TupleType | Form::TuplePattern);
        if is_tuple && is_single && comma.is_some() {
            self.then.push(Piece::Comma);
        } else if !ends_in_rest && !elements.is_empty() {
            self.then.push(Piece::TrailingComma);
        }

        if let Some(comma) = comma {
            self.then.comments(comma, BlankLine::Drop);
        }
        self.then.comments(closer, BlankLine::Drop);
        self.then.push(Piece::Dedent);
        self.then.push(edge);

        let spare = if form == Form::ImportGroup { 2 } else { 0 };
        self.then.add(Step::CloseList(group, limit, spare));
    }

    pub(super) fn close_list(&mut self, group: Mark, limit: usize, spare: usize) {
        let end = self.document.here();
        self.document.close_at(group, end, limit, spare);
        self.last_group = group;
        self.overhang = 0;
    }

    /// The last element starts on the list's first line if it can, as in `f(x, |y| {` or `Ok(g(`.
    pub(super) fn hanging_elements(&mut self, elements: &'a [Node<'a>]) {
        let moved = self.document.open();
        self.document.push_if_broken(moved, Piece::Indent);
        self.push(Piece::Break(Gap::Nothing));

        let start = self.document.here();
        self.then
            .elements(elements, Piece::Break(Gap::Space), BlankLine::Drop);
        self.then.add(Step::CloseHanging(Hanging {
            elements,
            moved,
            start,
        }));
    }

    pub(super) fn close_hanging(&mut self, hanging: Hanging<'a>) {
        let Hanging {
            elements,
            moved,
            start,
        } = hanging;
        let first_line = match elements {
            [only] if !only.has_form(Form::Match) => {
                let width = self.document.first_line_width(start);
                let moves_whole = width > CALL_WIDTH || only.has_form(Form::Cast);
                let end = if moves_whole {
                    self.document.here()
                } else {
                    start
                };
                self.document.close_at(moved, end, TOO_WIDE, 0);
                width
            }
            _ => {
                let braces = self.last_group;
                let width = start.width_to(braces);
                self.document
                    .close_within(braces, CALL_WIDTH.saturating_sub(width));
                self.document.close_at(moved, braces, CALL_WIDTH - 1, 0);
                width.saturating_add(1)
            }
        };
        let hangs = elements.len() > 1 || self.document.width_since(start) >= TOO_WIDE;
        self.overhang = if hangs {
            first_line.saturating_add(1)
        } else {
            0
        };

        self.document.push_if_broken(moved, Piece::Comma);
        self.document.push_if_broken(moved, Piece::Dedent);
        self.document.push_if_broken(moved, Piece::Gap(Gap::Line));
    }
}

/// Takes off a list's trailing comma.
fn split_comma<'n, 'a>(inside: &'n [Node<'a>]) -> (&'n [Node<'a>], Option<&'n Node<'a>>) {
    match inside {
        [elements @ .., last] if last.is(TokenKind::Comma) => (elements, Some(last)),
        _ => (inside, None),
    }
}

fn last_hangs(inside: &[Node<'_>]) -> bool {
    let [before @ .., last] = split_comma(inside).0 else {
        return false;
    };
    for part in inside {
        if part.follows_comment() {
            return false;
        }
    }
    for element in before {
        if element.has_form(Form::Closure) {
            return false;
        }
    }

    let has_braces = last.has_form(Form::Closure)
        && matches!(last.parts.as_slice(), [.., body] if body.has_form(Form::Block) || body.has_form(Form::Match));
    (before.is_empty() || has_braces) && !contain_comment(before) && can_hang(last)
}

/// Whether an expression's first line can end in a delimiter of its own.
fn can_hang(expression: &Node<'_>) -> bool {
    let node = innermost_operand(expression);
    let Syntax(form) = node.kind else {
        return false;
    };

    match (form, node.parts.as_slice()) {
        (Form::Array | Form::Repeat | Form::Tuple | Form::StructLiteral, _) => true,
        (Form::Block | Form::ConstBlock | Form::Unsafe | Form::Async | Form::If | Form::Match, _) =>
            true,
        (Form::Loop | Form::While | Form::For, _) => true,
        (Form::Closure, [.., before_body, _]) => !before_body.has_form(Form::Clause),
        (Form::Try, [.., link, _]) => {
            link.has_form(Form::List)
                && node.first.kind != TokenKind::OpenParen
                && !has_two_dots(node.parts.as_slice())
        }
        _ => is_plain_call(node),
    }
}

/// The `a` of `&-a? as u8`. A chain like `a.b()?` stays whole.
fn innermost_operand<'n, 'a>(mut node: &'n Node<'a>) -> &'n Node<'a> {
    loop {
        node = match (node.kind, node.parts.as_slice()) {
            (Syntax(Form::Unary | Form::Borrow), [.., operand]) => operand,
            (Syntax(Form::Cast), [operand, ..]) => operand,
            (Syntax(Form::Try), [operand, _]) => operand,
            _ => return node,
        };
    }
}

fn can_fill(form: Form, elements: &[Node<'_>]) -> bool {
    if form == Form::Array && elements.iter().all(|it| is_in_table(it)) {
        return true;
    }
    for element in elements {
        let is_short = match form {
            Form::ImportGroup => element.last != TokenKind::CloseBrace,
            Form::Call | Form::Array | Form::Tuple => simple_width(element) <= SHORT_ELEMENT_WIDTH,
            _ => false,
        };
        if !is_short {
            return false;
        }
    }
    true
}

fn ends_in_range(elements: &[Node<'_>]) -> bool {
    matches!(elements.last(), Some(last) if last.has_form(Form::Range))
}

/// A number, perhaps negative, a character or a comma.
fn is_in_table(element: &Node<'_>) -> bool {
    let last = match (element.kind, element.parts.as_slice()) {
        (Syntax(Form::Unary), [_, operand]) => operand,
        _ => element,
    };
    last.is(TokenKind::Number)
        || last.is(TokenKind::Comma)
        || (last.is(TokenKind::Quoted) && last.first.text.last() == Some(&b'\''))
}

/// The width of an expression like `&self.a[0]`, which has no call or binary operator.
fn simple_width(expression: &Node<'_>) -> usize {
    let mut width: usize = 0;
    let mut walk = Preorder::new(expression);
    while let Some(node) = walk.next() {
        match node.kind {
            Token(TokenKind::As | TokenKind::Mut) => width = width.saturating_add(4),
            Token(_) => width = width.saturating_add(node.first.text.len()),
            Syntax(form) if is_simple(form) => walk.enter_refs(node.parts.as_slice()),
            _ => return TOO_WIDE,
        }
    }
    width
}

fn is_simple(form: Form) -> bool {
    matches!(
        form,
        Form::Unary | Form::Borrow | Form::Cast | Form::FieldAccess | Form::Index | Form::Try
    )
}

/// Whether a node is a list with commas, given its first token.
pub(super) fn is_list(form: Form, first: TokenKind) -> bool {
    match form {
        Form::List => first == TokenKind::OpenParen || first == TokenKind::Lt,
        Form::Tuple | Form::TupleType | Form::TuplePattern | Form::TupleFields => true,
        _ => matches!(
            form,
            Form::NamedFields | Form::Array | Form::SlicePattern | Form::ImportGroup
        ),
    }
}
