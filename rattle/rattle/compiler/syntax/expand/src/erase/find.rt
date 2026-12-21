// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding the attributes in a text, apart from those in a macro's rules or arguments.

use super::attribute::{Role, role_of};
use super::nodes::Found;
use super::tables::middle_rows;
use super::{Edit, Stretch, Text, members};
use crate::token::{closer_of, is_closer};
use syntax::{Form, Input, Kind, TokenKind};

/// It is false of most texts, and much quicker than finding their attributes.
pub(super) fn may_change(text: &str) -> bool {
    let mut rest = text;
    while let Some((_, after)) = rest.split_once('#') {
        if !matches!(role_after(after), None | Some(Role::Other)) {
            return true;
        }
        rest = after;
    }
    false
}

fn pounds(text: &str) -> Vec<Stretch> {
    let (bytes, mut found) = (text.as_bytes(), Vec::new());
    for index in 0..bytes.len() {
        if bytes[index] == b'#' {
            found.push(Stretch::one(index));
        }
    }
    found
}

/// The text follows a `#`.
fn role_after(text: &str) -> Option<Role> {
    let mut position = 0;
    let mut open = take(text, &mut position)?;
    if open == "!" {
        open = take(text, &mut position)?;
    }
    if open != "[" {
        return None;
    }
    Some(role_of(
        take(text, &mut position)?,
        take(text, &mut position)?,
        take(text, &mut position)?,
    ))
}

fn take<'a>(text: &'a str, position: &mut usize) -> Option<&'a str> {
    let (start, found) = syntax::token_after(text, *position);
    let (_, spelling) = found?;
    *position = start.saturating_add(spelling.len());
    Some(spelling)
}

fn byte_at(text: &str, position: usize) -> u8 {
    text.as_bytes().get(position).copied().unwrap_or(0)
}

#[derive(Drop)]
pub(super) struct Attributes {
    /// In the order of the text.
    pub(super) all: Vec<Stretch>,
    /// Where those of variants and fields start, also in order.
    pub(super) of_members: Vec<usize>,
    /// As [`Flat`] has it.
    pub(super) misread: Option<usize>,
    /// The text's tokens, if it is a file that can be read as such.
    pub(super) file: Option<Flat>,
}

pub(super) fn attributes(text: Text<'_>) -> Attributes {
    if !text.may_have_antt() {
        let flat = Flat::new(text.input, text.is_file);
        return Attributes {
            all: flat.attributes(),
            of_members: members::among_tokens(&flat.tokens),
            misread: flat.misread,
            file: text.is_file.then_some(flat),
        };
    }

    let (found, mut all) = (
        Found::touching(text, &pounds(text.input.as_str())),
        Vec::new(),
    );
    for node in &found.nodes {
        if node.form == Form::Attribute {
            all.push(node.text);
        }
    }
    Attributes {
        all,
        of_members: members::among_nodes(&found.nodes),
        misread: None,
        file: None,
    }
}

/// A text's tokens, up to any character that starts none. Their brackets needn't match.
#[derive(Drop)]
pub(super) struct Flat {
    /// Where each starts.
    tokens: Vec<(usize, Kind)>,
    /// Where a file first has something else, such as a literal with an unknown prefix.
    misread: Option<usize>,
    /// The rows of a file's tables whose tokens are left out, in order.
    pub(super) rows: Vec<Stretch>,
}

impl Flat {
    pub(super) fn new(input: Input<'_>, is_file: bool) -> Self {
        if is_file {
            return Flat::of_file(input.as_str());
        }

        let mut tokens = Vec::new();
        for (start, token) in &input.tokens().unwrap_or(Vec::new()) {
            tokens.push((*start, token.kind()));
        }
        Flat {
            tokens,
            misread: None,
            rows: Vec::new(),
        }
    }

    fn of_file(text: &str) -> Self {
        let (mut tokens, mut misread, mut end) = (Vec::new(), None, 0);
        let (mut rows, mut ahead) = (Vec::new(), None);
        loop {
            let (start, found) = syntax::kind_after(text.as_bytes(), end);
            let Some((kind, len)) = found else {
                return Flat {
                    tokens,
                    misread: misread.or((start < text.len()).then_some(start)),
                    rows,
                };
            };

            // Only a `.rs` file is read as tokens.
            end = start.saturating_add(len);
            let kind = if kind.is_name_in_rs(text.get(start..end).unwrap_or("")) {
                TokenKind::Identifier
            } else {
                kind
            };
            tokens.push((start, Kind::Plain(kind)));
            if matches!(kind, TokenKind::Identifier | TokenKind::Lifetime)
                && matches!(byte_at(text, end), b'"' | b'#' | b'\'')
            {
                misread = misread.or(Some(start));
            }

            if kind == TokenKind::Comma {
                ahead = ahead.or_else(|| middle_rows(text.as_bytes(), end));
                if let Some(middle) = ahead
                    && middle.start == end
                {
                    rows.push(middle);
                    (end, ahead) = (middle.end, None);
                }
            }
        }
    }

    /// A file's tokens after these edits, which are in order and erase whole tokens.
    pub(super) fn after(&self, edits: &[Edit]) -> Self {
        let (mut tokens, mut next, mut added) = (Vec::with_capacity(self.tokens.len()), 0, 0usize);
        let (mut rows, mut next_rows) = (Vec::new(), 0);
        for edit in edits {
            while let Some(&it) = self.rows.get(next_rows)
                && it.start < edit.erased.end
            {
                if it.end <= edit.erased.start {
                    rows.push(it.shifted(added));
                }
                next_rows += 1;
            }
            while let Some(&(start, kind)) = self.tokens.get(next)
                && start < edit.erased.end
            {
                if start < edit.erased.start {
                    tokens.push((start.saturating_add(added), kind));
                }
                next += 1;
            }
            for &kind in edit.filler.kinds() {
                tokens.push((edit.erased.end.saturating_add(added), Kind::Plain(kind)));
                added = added.saturating_add(1);
            }
        }
        for &(start, kind) in self.tokens.iter().skip(next) {
            tokens.push((start.saturating_add(added), kind));
        }
        for it in self.rows.iter().skip(next_rows) {
            rows.push(it.shifted(added));
        }
        Flat {
            tokens,
            misread: None,
            rows,
        }
    }

    /// How many tokens start before this position in the file, if it is between two of them.
    fn count_before(&self, file: &str, position: usize) -> Option<usize> {
        let count = self.tokens.partition_point(|it| it.0 < position);
        let next = self.tokens.get(count).map_or(file.len(), |it| it.0);
        let is_between = self.end_before(file, position).unwrap_or(0) <= position
            && syntax::token_after(file, position).0 == next;
        is_between.then_some(count)
    }

    /// Whether the brackets in this part of the file match, if it cuts no token or comment.
    pub(super) fn is_part_balanced(&self, file: &str, part: Stretch) -> Option<bool> {
        let (first, end) = (
            self.count_before(file, part.start)?,
            self.count_before(file, part.end)?,
        );
        Some(self.are_balanced(first, end))
    }

    /// Where the last token before this position ends, in the file that it is of.
    pub(super) fn end_before(&self, file: &str, position: usize) -> Option<usize> {
        let count = self.tokens.partition_point(|it| it.0 < position);
        let mut end = self.tokens.get(count.checked_sub(1)?)?.0;
        take(file, &mut end)?;
        Some(end)
    }

    pub(super) fn is_balanced(&self) -> bool {
        self.are_balanced(0, self.tokens.len())
    }

    fn are_balanced(&self, first: usize, end: usize) -> bool {
        let mut depth = 0;
        for index in first..end {
            let Some(next) = self.depth_after(index, depth) else {
                return false;
            };
            depth = next;
        }
        depth == 0
    }

    pub(super) fn attributes(&self) -> Vec<Stretch> {
        let (mut found, mut index) = (Vec::new(), 0);
        while index < self.tokens.len()
            && let Some(last) = self.pass(index, &mut found)
        {
            index = last.saturating_add(1);
        }
        found
    }

    /// Passes an attribute, a macro's text or one token, and gives the index where that ends.
    fn pass(&self, index: usize, found: &mut Vec<Stretch>) -> Option<usize> {
        let next = index.saturating_add(1);
        let has_bang = self.kind(next) == Kind::Plain(TokenKind::Bang);
        let open = if has_bang {
            next.saturating_add(1)
        } else {
            next
        };

        match self.kind(index) {
            Kind::Plain(TokenKind::Pound)
                if self.kind(open) == Kind::Plain(TokenKind::OpenBracket) => {
                let close = self.group_end(open)?;
                found.push(Stretch {
                    start: self.tokens.get(index)?.0,
                    end: self.tokens.get(close)?.0.saturating_add(1),
                });
                Some(close)
            }
            _ if has_bang && self.ends_name(index) => self.group_end(open),
            _ => Some(index),
        }
    }

    /// The name may be the last token of a fragment.
    fn ends_name(&self, mut index: usize) -> bool {
        while index > 0 && self.kind(index) == Kind::Close {
            index -= 1;
        }
        self.kind(index) == Kind::Plain(TokenKind::Identifier)
    }

    /// Where the first group from here on closes.
    fn group_end(&self, first: usize) -> Option<usize> {
        let mut depth = 0;
        for index in first..self.tokens.len() {
            let next = self.depth_after(index, depth)?;
            if depth > 0 && next == 0 {
                return Some(index);
            }
            depth = next;
        }
        None
    }

    /// The brackets of fragments don't count.
    fn depth_after(&self, index: usize, depth: usize) -> Option<usize> {
        let kind = self.kind(index);
        match kind {
            Kind::Plain(_) if closer_of(kind).is_some() => depth.checked_add(1),
            Kind::Plain(_) if is_closer(kind) => depth.checked_sub(1),
            _ => Some(depth),
        }
    }

    fn kind(&self, index: usize) -> Kind {
        match self.tokens.get(index) {
            Some(it) => it.1,
            None => Kind::Plain(TokenKind::End),
        }
    }
}
