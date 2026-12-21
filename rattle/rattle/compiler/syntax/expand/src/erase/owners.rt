// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The second step, which finds what the marked attributes were on.

use super::find::Flat;
use super::nodes::{Found, Node};
use super::plan::{Cause, Mark};
use super::{Edit, Errors, Stretch, Text, at_start, blanked};
use crate::Error;
use crate::token::{Tokens, read, starts_word};
use base::Span;
use std::collections::HashMap;
use syntax::{Form, Fragment, Kind, TokenKind};

/// `positions` says where each edit of the first step is in the text.
pub(super) fn edits(
    text: Text<'_>,
    marks: &[Mark],
    positions: &[usize],
) -> Result<Vec<Edit>, Errors> {
    edits_with(text, None, marks, positions)
}

/// `file` has the text's tokens, if it is a file and they are known.
fn edits_with(
    text: Text<'_>,
    file: Option<&Flat>,
    marks: &[Mark],
    positions: &[usize],
) -> Result<Vec<Edit>, Errors> {
    let gaps = gaps(text, marks, positions);
    let Found { nodes, errors, .. } = Found::touching(text, &gaps);
    fail_on(errors)?;

    let (optional, mut owners, mut misplaced) = (optional_nodes(&nodes), Vec::new(), Vec::new());
    for (mark, gap) in marks.iter().zip(gaps.iter()) {
        let gap = from_bracket(text, &optional, *gap).unwrap_or(*gap);
        match owner(text, &nodes, optional_at(&optional, gap), mark.cause, gap) {
            Ok(found) => owners.push(found),
            Err(error) => misplaced.push((mark.attribute.span(), error)),
        }
    }

    let erased = outermost(owners);
    misplaced.append(&mut errors_in(text, file, &erased));
    fail_on(misplaced)?;
    Ok(erased.iter().map(|it| Edit::erasing(*it)).collect())
}

/// The same, but it parses a copy with spaces in place of the attributes, and of most of each table.
pub(super) fn edits_past_attributes(
    text: Text<'_>,
    flat: &Flat,
    marks: &[Mark],
    positions: &[usize],
) -> Result<Vec<Edit>, Errors> {
    let skipped = unmarked_attributes(flat, &gaps(text, marks, positions));
    let mut unread = skipped.clone();
    unread.extend_from_slice(&flat.rows);
    let spans: Vec<Span> = outermost(unread).iter().map(|it| it.span()).collect();
    let bare = text.reread(blanked(text.input, &spans).map_err(at_start)?);
    let bare = text.with(&bare).or_statements();
    let blanks: Vec<Edit> = skipped.iter().map(|it| Edit::erasing(*it)).collect();
    let file = text.is_file.then(|| flat.after(&blanks));

    let (mut all, mut next) = (Vec::new(), 0);
    for edit in &edits_with(bare, file.as_ref(), marks, positions)? {
        let Stretch { start, mut end } = edit.erased;
        while next < skipped.len() && skipped[next].start < end {
            let attribute = skipped[next];
            let owner = bare.next_token(attribute.start);

            // An item in a body takes in the spaces after it, but not the next one's attribute.
            if attribute.start >= start && owner >= end {
                end = attribute.start;
                break;
            }
            // A module's own `#![cfg(..)]` comes after its outer attributes.
            if attribute.start < start && owner >= start && !text.is_inner(attribute) {
                all.push(Edit::erasing(attribute));
            }
            next += 1;
        }
        all.push(with_comments(text, flat, Stretch { start, end }, &all));
    }
    Ok(all)
}

/// A derive would take the doc comments before an erased variant or field for the next one's.
fn with_comments(text: Text<'_>, flat: &Flat, erased: Stretch, earlier: &[Edit]) -> Edit {
    if !text.is_file {
        return Edit::erasing(erased);
    }

    let after_token = flat
        .end_before(text.input.as_str(), erased.start)
        .unwrap_or(0);
    let start = match earlier.last() {
        Some(last) => last.erased.end.max(after_token),
        None => after_token,
    };
    Edit::erasing(Stretch { start, ..erased })
}

/// One that follows a mark is a misplaced `#![..]`.
fn unmarked_attributes(flat: &Flat, gaps: &[Stretch]) -> Vec<Stretch> {
    let (mut found, mut next) = (Vec::new(), 0);
    for &attribute in &flat.attributes() {
        while next < gaps.len() && gaps[next].end <= attribute.start {
            next += 1;
        }
        if next >= gaps.len() || attribute.start < gaps[next].start {
            found.push(attribute);
        }
    }
    found
}

fn fail_on(mut errors: Errors) -> Result<(), Errors> {
    errors.sort_by_key(|it| it.0.start());
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// For each mark, the text from where its attributes were through the first byte of the next token.
fn gaps(text: Text<'_>, marks: &[Mark], positions: &[usize]) -> Vec<Stretch> {
    let mut gaps = Vec::new();
    for mark in marks {
        let start = positions.get(mark.edit).copied().unwrap_or(text.len());
        gaps.push(Stretch {
            start,
            end: text.next_token(start).saturating_add(1),
        });
    }
    gaps
}

/// A gap that starts a `$e:expr` takes in the bracket, if that fragment as a whole can be left out.
fn from_bracket(text: Text<'_>, optional: &HashMap<usize, Node>, gap: Stretch) -> Option<Stretch> {
    let start = gap.start.checked_sub(1)?;
    let tokens = Tokens::of(text.part(optional.get(&start)?.text).ok()?).ok()?;
    let first = tokens.at(0);
    let is_whole = first.after == tokens.len() || tokens.is(first.after, TokenKind::Semicolon);
    (first.kind == Kind::Open(Fragment::Expr) && is_whole).then_some(Stretch { start, ..gap })
}

fn owner(
    text: Text<'_>,
    nodes: &[Node],
    next: Option<Node>,
    cause: Cause,
    gap: Stretch,
) -> Result<Stretch, Error> {
    let found = match (cause, next) {
        (Cause::Test, Some(node)) if node.can_be_test => Stretch {
            end: node.text.end,
            ..gap
        },
        (Cause::Test, _) => return Err(Error::MisplacedTest),
        (Cause::Condition, Some(node)) if has_false_clause(text, node) => {
            return Err(Error::MisplacedCondition);
        }
        (Cause::Condition, Some(node)) if text.allows_any || is_item(node.form) => Stretch {
            end: node.text.end,
            ..gap
        },
        (Cause::InnerCondition, _) if text.allows_any => module_around(nodes, gap.start)?,
        _ => return Err(Error::MisplacedCondition),
    };

    let whole = if text.is_file {
        found
    } else {
        with_brackets(text, found)?
    };
    if text.input.kind_after(whole.end) == TokenKind::Comma {
        return Ok(Stretch {
            end: text.next_token(whole.end).saturating_add(1),
            ..whole
        });
    }
    Ok(whole)
}

/// In a file with no antt text, what parses as a clause is the item's body. The item then ends too late.
fn has_false_clause(text: Text<'_>, node: Node) -> bool {
    if node.form != Form::ItemStatement || !text.allows_any {
        return false;
    }
    let Ok(input) = text.part(node.text) else {
        return true;
    };
    match &syntax::parse_piece(syntax::Nonterminal::Item, input) {
        Ok(piece) => piece.has_contract(false),
        Err(_) => true,
    }
}

fn is_item(form: Form) -> bool {
    matches!(form, Form::Item | Form::ItemStatement | Form::MacroItem)
}

/// The outermost node that starts at each position, of those whose parents can do without them.
fn optional_nodes(nodes: &[Node]) -> HashMap<usize, Node> {
    let mut optional = HashMap::new();
    for &node in nodes.iter().rev() {
        if node.form != Form::List
            && matches!(
                node.parent,
                Form::Array | Form::Block | Form::List | Form::NamedFields | Form::TupleFields
            )
        {
            optional.insert(node.text.start, node);
        }
    }
    optional
}

fn optional_at(optional: &HashMap<usize, Node>, gap: Stretch) -> Option<Node> {
    for position in gap.start..gap.end {
        if let Some(&node) = optional.get(&position) {
            return Some(node);
        }
    }
    None
}

/// What a `#![cfg(..)]` leaves out: the `mod name { .. }` around it.
fn module_around(nodes: &[Node], position: usize) -> Result<Stretch, Error> {
    let (mut item, mut is_in_module) = (Stretch::one(position), false);
    for &node in nodes {
        if node.form != Form::List && node.text.start < position && position < node.text.end {
            is_in_module = node.form == Form::Module;
            if node.form == Form::Item {
                item = node.text;
            }
        }
    }
    if is_in_module {
        Ok(item)
    } else {
        Err(Error::MisplacedCondition)
    }
}

/// A node can end inside fragments, as in `#[cfg(test)] $item`. This takes in their closing brackets,
/// which are one byte each.
fn with_brackets(text: Text<'_>, node: Stretch) -> Result<Stretch, Error> {
    let mut open = 0usize;
    for (_, token) in &read(text.part(node)?)? {
        match token.kind() {
            Kind::Open(_) => open = open.saturating_add(1),
            Kind::Close => open = open.saturating_sub(1),
            Kind::Plain(_) => {}
        }
    }

    // This fails if a bracket is still unmatched.
    let mut whole = Stretch {
        end: node.end.saturating_add(open),
        ..node
    };
    Tokens::of(text.part(whole)?)?;

    // If it is all of an expression fragment, that goes too.
    while text.input.kind_after(whole.end) == TokenKind::CloseFragment
        && let Some(start) = whole.start.checked_sub(1)
        && let Some(before) = text.input.between(start, whole.start)
        && matches!(
            before.kind_after(0),
            TokenKind::OpenBlockLike | TokenKind::OpenExpression
        )
    {
        whole = Stretch {
            start,
            end: whole.end.saturating_add(1),
        };
    }
    Ok(whole)
}

/// Sorts them, and cuts from each what an earlier one covers. An item in a body takes in the spaces
/// after it, which is where the next one starts.
fn outermost(mut all: Vec<Stretch>) -> Vec<Stretch> {
    all.sort_by_key(|it| (it.start, usize::MAX - it.end));

    let (mut kept, mut end) = (Vec::new(), 0);
    for &it in &all {
        if it.end > end {
            kept.push(Stretch {
                start: it.start.max(end),
                end: it.end,
            });
            end = it.end;
        }
    }
    kept
}

/// The parser can be wrong about where a body or a macro's text ends, if that is malformed. Erasing
/// one unread could then take the next item with it.
fn errors_in(text: Text<'_>, file: Option<&Flat>, erased: &[Stretch]) -> Errors {
    if text.may_have_antt() {
        return errors_in_nodes(text, erased);
    }

    let mut errors = Vec::new();
    for &it in erased {
        if !has_matched_brackets(text, file, it) {
            errors.push((it.span(), Error::MisplacedCondition));
        }
    }
    errors
}

fn has_matched_brackets(text: Text<'_>, file: Option<&Flat>, part: Stretch) -> bool {
    match file.and_then(|it| it.is_part_balanced(text.input.as_str(), part)) {
        Some(is) => is,
        None =>
            matches!(text.part(part), Ok(input) if Flat::new(input, text.is_file).is_balanced()),
    }
}

fn errors_in_nodes(text: Text<'_>, erased: &[Stretch]) -> Errors {
    let Found {
        nodes,
        mut errors,
        ..
    } = Found::touching(text, erased);
    for &node in &nodes {
        if let Err(error) = check_tokens(text, node) {
            errors.push((node.text.span(), error));
        }
    }
    errors
}

/// Refuses a macro's text with a token that the lexer would split wrongly.
fn check_tokens(text: Text<'_>, node: Node) -> Result<(), Error> {
    match (node.parent, node.form) {
        (Form::MacroRules, _) => {
            // This is either the name or the rules.
            let written = text.part(node.text)?;
            if !starts_word(written.as_str().as_bytes().first().copied().unwrap_or(0)) {
                crate::check_rule_tokens(written)?;
            }
        }
        (_, Form::Macro | Form::MacroItem | Form::MacroPattern | Form::MacroType) => {
            Tokens::of(text.part(node.text)?)?;
        }
        _ => {}
    }
    Ok(())
}
