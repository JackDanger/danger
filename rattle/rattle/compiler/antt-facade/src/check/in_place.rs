// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checks that read a file's lines know one module in each file.

use std::ops::Range;

use antt_elab::layout::layout;
use antt_elab::token::Rw;
use antt_elab::token::TokKind;
use antt_elab::token::lex;

use crate::library::Library;
use crate::report::Error;

/// An error for each named module that is written inside another's file.
pub(crate) fn modules_in_place(libraries: &[Library]) -> Vec<Error> {
    let mut errors = Vec::new();
    let files = libraries.iter().flat_map(Library::files);
    for (_, file) in files.filter(|(_, file)| may_have_one(&file.text)) {
        for range in names_in(&file.text).unwrap_or_default() {
            let message = "this module needs a file of its own";
            errors.push(Error::in_file(file.location_id, range, message));
        }
    }
    errors
}

/// It says no only if the text plainly has none, which spares most files the lexer.
fn may_have_one(text: &str) -> bool {
    let is_odd = |it: char| (it.is_control() || it.is_whitespace()) && !matches!(it, ' ' | '\n');
    if !text.contains("where") {
        return false;
    }
    text.contains("{-")
        || text.contains(is_odd)
        || text.match_indices("mod").any(|(at, _)| !is_plainly_none(text, at))
}

/// For the letters `mod`, in a text with no block comment and no space but blanks and line ends.
fn is_plainly_none(text: &str, at: usize) -> bool {
    let is_in_name = |it: char| it.is_ascii_alphanumeric() || it == '_';
    let before = text[..at].rsplit('\n').next().unwrap_or_default();
    let after = &text[at + "mod".len()..];
    let after = after.strip_prefix("ule").unwrap_or(after);

    let ends_a_name = before.strip_suffix(['-', '.']).unwrap_or(before).ends_with(is_in_name);
    let begins_a_name = after.strip_prefix('-').unwrap_or(after).starts_with(is_in_name);
    let is_in_comment = before.trim_start().starts_with("-- ") && !before.contains('"');
    if ends_a_name || begins_a_name || is_in_comment {
        return true;
    }

    let rest = after.trim_start_matches(' ');
    if rest.starts_with("_ ") || rest.starts_with(['{', '(', '⦃']) {
        return true;
    }

    // A name ends the line, and the next line begins another declaration.
    let below = rest.trim_start_matches(is_in_name);
    let next = below.trim_start_matches('\n');
    let begins_another = next.starts_with(is_in_name) && !next.starts_with("where");
    below.len() < rest.len() && (next.is_empty() || next.len() < below.len() && begins_another)
}

/// The name in each `mod NAME .. where` that has lines below it. With none, the line is the file's own. A
/// file that antt can't read has none, and checking it says why.
fn names_in(text: &str) -> Option<Vec<Range<u32>>> {
    let tokens = layout(text, lex(text).ok()?).ok()?;
    let kind = |index: usize| tokens.toks.get(index).map_or(TokKind::Eof, |it| it.kind);
    let ends_the_line = |index: &usize| {
        use TokKind::{Eof, VClose, VOpen, VSep};
        matches!(kind(*index), TokKind::Rw(Rw::Where) | VOpen | VSep | VClose | Eof)
    };

    let mut found = Vec::new();
    for index in 0..tokens.toks.len() {
        let begins = matches!(kind(index), TokKind::Rw(Rw::Mod | Rw::Module));
        if !begins || !matches!(kind(index + 1), TokKind::Name | TokKind::QName) {
            continue;
        }
        // A parameter's type can open a block of its own, by `do`.
        let mut depth = 0;
        let end = (index..tokens.toks.len()).find(|at| {
            depth += i32::from(kind(*at).opens_bracket()) - i32::from(kind(*at).closes_bracket());
            depth == 0 && ends_the_line(at)
        })?;
        if kind(end) == TokKind::Rw(Rw::Where) && kind(end + 2) != TokKind::VClose {
            let span = tokens.toks[index + 1].span;
            found.push(span.start..span.end);
        }
    }
    Some(found)
}
