// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the antt text among a macro's tokens.

use crate::Error;
use crate::contracts::is_source;
use crate::token::{Placed, read};
use base::Span;
use syntax::{Input, Kind, Token, TokenKind};

/// With its braces.
#[derive(Drop)]
pub(crate) struct AnttText {
    pub(crate) start: usize,
    pub(crate) text: String,
}

impl AnttText {
    /// Each run of letters, digits and `_`, with any `$` before it. Comments count too.
    pub(crate) fn words(&self) -> Vec<String> {
        let (mut words, mut word) = (Vec::new(), String::new());
        for &byte in self.text.as_bytes() {
            let is_letter = byte.is_ascii_alphanumeric() || byte == b'_';
            if !is_letter && !word.is_empty() {
                words.push(std::mem::replace(&mut word, String::new()));
            }
            if is_letter || byte == b'$' {
                word.push(byte as char);
            }
        }
        words
    }
}

/// Among the tokens, each antt text is just its two braces. Rules that a macro wrote have none.
pub(crate) fn read_around_antt(input: Input<'_>) -> Result<(Vec<Placed>, Vec<AnttText>), Error> {
    if !is_source(input) {
        return Ok((read(input)?, Vec::new()));
    }

    let mut finder = Finder {
        after: After::Other,
        depth: 0,
        header: None,
    };
    let (mut list, mut texts) = (Vec::new(), Vec::new());
    let (mut from, len) = (0usize, input.as_str().len());
    loop {
        let Some(start) = finder.find(input.as_str(), from) else {
            add_tokens(input, from, len, &mut list)?;
            return Ok((list, texts));
        };

        let rest = between(input, start, len)?.as_str();
        let end = start.saturating_add(syntax::antt_len(rest.as_bytes()).map_err(Error::Syntax)?);

        add_tokens(input, from, start.saturating_add(1), &mut list)?;
        add_tokens(input, end.saturating_sub(1), end, &mut list)?;
        let text = String::from(between(input, start, end)?.as_str());
        texts.push(AnttText { start, text });
        from = end;
    }
}

pub(crate) fn span_at(start: usize, len: usize) -> Result<Span, Error> {
    match (u32::try_from(start), u32::try_from(len)) {
        (Ok(start), Ok(len)) => Ok(Span::new(start, len)),
        _ => Err(Error::TooLarge),
    }
}

fn between(input: Input<'_>, start: usize, end: usize) -> Result<Input<'_>, Error> {
    input.between(start, end).ok_or(Error::MalformedRules)
}

fn add_tokens(
    input: Input<'_>,
    from: usize,
    to: usize,
    list: &mut Vec<Placed>,
) -> Result<(), Error> {
    for (start, token) in read(between(input, from, to)?)? {
        list.push((from.saturating_add(start), token));
    }
    Ok(())
}

/// What the last tokens were.
#[derive(Clone, Copy, PartialEq, Eq)]
enum After {
    Other,
    Dollar,
    /// One that a name has to follow, such as `->`.
    Prefix,
    Fn,
    /// A clause's keyword, and its `*` if it has one.
    Keyword,
    /// `for`, in a function's header.
    For,
    Ghost,
    GhostName,
    Prove,
    /// A clause's label, the `:` or `=` of a ghost, or the `!` of a `prove!`.
    Opening,
    Text,
}

/// A rule needn't parse, so this goes by the tokens. The parser has to agree, in what the rule writes.
#[derive(Clone, Copy)]
struct Finder {
    after: After,
    /// How many brackets are open.
    depth: usize,
    /// That of the function's header that it is in. Only there does a word such as `spec` start a clause.
    header: Option<usize>,
}

impl Finder {
    /// Where the next antt text starts.
    fn find(&mut self, text: &str, from: usize) -> Option<usize> {
        let mut position = from;
        loop {
            let (start, found) = Token::after(text, position);
            let token = found?;
            if token.spelling() == "{"
                && matches!(self.after, After::Keyword | After::Ghost | After::Opening)
            {
                self.after = After::Text;
                return Some(start);
            }
            self.pass(&token);
            position = start.saturating_add(token.spelling().len());
        }
    }

    fn pass(&mut self, token: &Token) {
        let (spelling, after) = (token.spelling(), self.after);
        let is_name = token.kind() == Kind::Plain(TokenKind::Identifier);
        let is_in_header = self.header == Some(self.depth);

        if after == After::Fn && (is_name || spelling == "$") {
            self.header = Some(self.depth);
        } else if is_in_header && matches!(spelling, ";" | "{" | "}" | ")" | "]") {
            self.header = None;
        }
        match spelling {
            "(" | "[" | "{" => self.depth = self.depth.saturating_add(1),
            ")" | "]" | "}" => self.depth = self.depth.saturating_sub(1),
            _ => {}
        }

        self.after = match spelling {
            "$" => After::Dollar,
            _ if after == After::Dollar && is_name => After::Other,
            "prove" if !matches!(after, After::Keyword | After::Ghost) => After::Prove,
            "!" if after == After::Prove => After::Opening,
            ":" if after == After::GhostName => After::Opening,
            "->" | ":" | "::" | "+" | "&" | "const" | "dyn" | "impl" | "mut" => After::Prefix,
            _ if after == After::Prefix && is_name => After::Other,
            "fn" => After::Fn,
            "ensures" | "requires" => After::Keyword,
            "always" | "canceled" | "panics_only_if" | "spec" | "total_if" if is_in_header =>
                After::Keyword,
            "for" if is_in_header => After::For,
            _ if after == After::For && spelling.starts_with("\"") => After::Opening,
            "ghost" if after != After::Dollar => After::Ghost,
            "*" if after == After::Keyword => After::Keyword,
            "=" if matches!(after, After::GhostName | After::Text) => After::Opening,
            _ if is_name && after == After::Keyword => After::Opening,
            _ if is_name && after == After::Ghost => After::GhostName,
            _ => After::Other,
        };
    }
}
