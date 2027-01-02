//! The claims a program makes, and the one status each ends a run with.
//!
//! The list comes from the source, never from an engine, so a claim that no engine answers stays
//! in it as `unchecked`.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use danger_rt::claims::{Answers, Claim, Claims, Growing, Kind, Outcome, Scope, Status};

use crate::ast::{Program, Verdict};
use crate::cli::quoted;
use crate::diag::{Error, Result};
use crate::lexer::Token;

pub(crate) const BUILT_IN: [Kind; 4] = [Kind::Panic, Kind::Overflow, Kind::Deadlock, Kind::Leak];

/// The source for a compiler that knows neither `accept` nor `expect .. => proved ..`, with
/// unsupported model items blanked or desugared in place so line numbers stay aligned.
#[cfg(test)]
pub(crate) fn plain(text: &str) -> Option<String> {
    plain_model(text)
}

/// Strip every top-level model-only claim item that Rattle erases in native builds, replacing
/// non-newline characters with ASCII spaces so every line and column number stays identical.
pub(crate) fn plain_native(text: &str) -> Option<String> {
    let s = Scanned::new(text);
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut i = 0;
    while i < s.len() {
        i = skip_inner_attrs(&s, i)?;
        if i >= s.len() {
            break;
        }
        let (attr_start, next_i) = collect_outer_attrs(&s, i)?;
        i = next_i;
        if i >= s.len() {
            break;
        }
        if s.is_punct(i, b';') {
            i += 1;
            continue;
        }
        let item_start = attr_start.unwrap_or(s.tokens[i].start);
        if let Some((end_byte, after)) = match_native_claim(&s, i)? {
            edits.push((
                item_start,
                end_byte,
                blank_preserving_newlines(&text[item_start..end_byte]),
            ));
            i = after;
        } else {
            i = skip_non_claim_item(&s, i);
        }
    }
    if edits.is_empty() {
        None
    } else {
        Some(apply_edits(text, edits))
    }
}

/// Strip or desugar top-level model items that Rattle's MIR explorer (`0.1.26`) does not parse
/// (`lemma`, `accept`, `cover`, `expect => proved|unproved`, `expect [...] spec ...`,
/// `[variant]` gates on `invariant`/`transition`, and unreferenced `(*mutex)` invariants).
pub(crate) fn plain_model(text: &str) -> Option<String> {
    let s = Scanned::new(text);
    let (mutex_shareds, array_shareds, expected_claims) = collect_model_context(&s);
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut i = 0;
    while i < s.len() {
        i = skip_inner_attrs(&s, i)?;
        if i >= s.len() {
            break;
        }
        let (attr_start, next_i) = collect_outer_attrs(&s, i)?;
        i = next_i;
        if i >= s.len() {
            break;
        }
        if s.is_punct(i, b';') {
            i += 1;
            continue;
        }
        let item_start = attr_start.unwrap_or(s.tokens[i].start);
        if s.is_word(i, "lemma") && s.is_ident(i + 1) {
            let semi = s.find_semi(i + 2)?;
            let end_byte = s.tokens[semi].end;
            edits.push((item_start, end_byte, blank_preserving_newlines(&text[item_start..end_byte])));
            i = semi + 1;
        } else if s.is_word(i, "accept") && s.is_ident(i + 1) && s.is_punct(i + 2, b':') {
            let semi = s.find_semi(i + 3)?;
            let end_byte = s.tokens[semi].end;
            edits.push((item_start, end_byte, blank_preserving_newlines(&text[item_start..end_byte])));
            i = semi + 1;
        } else if s.is_word(i, "cover") && s.is_ident(i + 1) {
            let semi = s.find_semi(i + 2)?;
            let end_byte = s.tokens[semi].end;
            edits.push((item_start, end_byte, blank_preserving_newlines(&text[item_start..end_byte])));
            i = semi + 1;
        } else if s.is_word(i, "expect") && s.is_open(i + 1, b'[') {
            let close_bracket = s.partner[i + 1]?;
            let semi = s.find_semi(close_bracket + 1)?;
            if expect_needs_blank_in_model(&s, close_bracket + 1, semi) {
                let end_byte = s.tokens[semi].end;
                edits.push((item_start, end_byte, blank_preserving_newlines(&text[item_start..end_byte])));
            }
            i = semi + 1;
        } else if let Some((kw_idx, is_invariant)) = claim_keyword_at(&s, i) {
            let semi = s.find_semi(kw_idx + 1)?;
            let gated = s.is_open(kw_idx + 1, b'[');
            let (name_idx, colon_idx) = if gated {
                let close_bracket = s.partner[kw_idx + 1]?;
                (close_bracket + 1, close_bracket + 2)
            } else {
                (kw_idx + 1, kw_idx + 2)
            };
            let unreferenced = s.is_ident(name_idx)
                && s.is_punct(colon_idx, b':')
                && !expected_claims.contains(s.slice(name_idx));
            let blank_for_rattle_mir = unreferenced
                && ((is_invariant
                    && ((!mutex_shareds.is_empty() && derefs_mutex(&s, colon_idx + 1, semi, &mutex_shareds))
                        || uses_rattle_unsupported_proc_method(&s, colon_idx + 1, semi)))
                    || (!is_invariant
                        && !array_shareds.is_empty()
                        && mentions_any(&s, colon_idx + 1, semi, &array_shareds)));
            if blank_for_rattle_mir {
                let end_byte = s.tokens[semi].end;
                edits.push((item_start, end_byte, blank_preserving_newlines(&text[item_start..end_byte])));
            } else if gated && s.is_ident(name_idx) && s.is_punct(colon_idx, b':') && colon_idx + 1 < semi {
                let close_bracket = s.partner[kw_idx + 1]?;
                if let Some(unless) = parse_variant_gate(&s, kw_idx + 2, close_bracket) {
                    let bracket_start = s.tokens[kw_idx + 1].start;
                    let bracket_end = s.tokens[close_bracket].end;
                    let preserved_newlines: String = text[bracket_start..bracket_end]
                        .chars()
                        .filter(|&c| c == '\n' || c == '\r')
                        .collect();
                    let preceded_by_ws = bracket_start > 0
                        && matches!(text.as_bytes()[bracket_start - 1], b' ' | b'\t' | b'\n' | b'\r');
                    let (remove_end, bracket_replacement) = if preceded_by_ws {
                        let mut end = bracket_end;
                        while end < text.len() && matches!(text.as_bytes()[end], b' ' | b'\t') {
                            end += 1;
                        }
                        (end, preserved_newlines)
                    } else {
                        let mut repl = preserved_newlines;
                        if repl.is_empty() {
                            repl.push(' ');
                        }
                        (bracket_end, repl)
                    };
                    edits.push((bracket_start, remove_end, bracket_replacement));
                    let expr_start = s.tokens[colon_idx + 1].start;
                    let expr_end = s.tokens[semi - 1].end;
                    edits.push((expr_start, expr_start, format!("{unless}(")));
                    edits.push((expr_end, expr_end, ")".to_owned()));
                }
            }
            i = semi + 1;
        } else if s.is_word(i, "spec") && s.is_ident(i + 1) && s.is_open(i + 2, b'{') {
            let close = s.partner[i + 2]?;
            strip_spec_body_for_model(&s, text, i + 3, close, &mut edits)?;
            i = close + 1;
        } else {
            i = skip_non_claim_item(&s, i);
        }
    }
    if edits.is_empty() {
        None
    } else {
        Some(apply_edits(text, edits))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ScanKind {
    Ident,
    Literal,
    Lifetime,
    Open(u8),
    Close(u8),
    Punct(u8),
    Other,
}

#[derive(Clone, Copy, Debug)]
struct ScanToken {
    kind: ScanKind,
    start: usize,
    end: usize,
}

struct Scanned<'a> {
    text: &'a str,
    tokens: Vec<ScanToken>,
    partner: Vec<Option<usize>>,
}

struct Scanner<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Scanner<'a> {
    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn peek_nth(&self, n: usize) -> Option<char> {
        self.rest().chars().nth(n)
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += c.len_utf8();
        Some(c)
    }
}

fn raw_string_prefix_len(rest: &str) -> Option<usize> {
    for prefix in ["br", "cr", "r"] {
        if let Some(after) = rest.strip_prefix(prefix) {
            if after.trim_start_matches('#').starts_with('"') {
                return Some(prefix.len());
            }
        }
    }
    None
}

impl<'a> Scanned<'a> {
    fn new(text: &'a str) -> Self {
        let mut scanner = Scanner { text, at: 0 };
        let mut tokens = Vec::new();
        while let Some(c) = scanner.peek() {
            if c.is_whitespace() {
                scanner.bump();
                continue;
            }
            if scanner.rest().starts_with("//") {
                if let Some(nl) = scanner.rest().find('\n') {
                    scanner.at += nl;
                } else {
                    scanner.at = text.len();
                }
                continue;
            }
            if scanner.rest().starts_with("/*") {
                scanner.at += 2;
                let mut depth = 1usize;
                while depth > 0 && scanner.at < text.len() {
                    if scanner.rest().starts_with("/*") {
                        scanner.at += 2;
                        depth += 1;
                    } else if scanner.rest().starts_with("*/") {
                        scanner.at += 2;
                        depth -= 1;
                    } else {
                        scanner.bump();
                    }
                }
                continue;
            }
            let start = scanner.at;
            if let Some(prefix_len) = raw_string_prefix_len(scanner.rest()) {
                scanner.at += prefix_len;
                let mut hashes = 0usize;
                while scanner.peek() == Some('#') {
                    scanner.bump();
                    hashes += 1;
                }
                scanner.bump(); // opening '"'
                let mut close = String::with_capacity(1 + hashes);
                close.push('"');
                for _ in 0..hashes {
                    close.push('#');
                }
                if let Some(off) = scanner.rest().find(&close) {
                    scanner.at += off + close.len();
                } else {
                    scanner.at = text.len();
                }
                tokens.push(ScanToken { kind: ScanKind::Literal, start, end: scanner.at });
                continue;
            }
            if c == '"' || ((c == 'b' || c == 'c') && scanner.peek_nth(1) == Some('"')) {
                if c != '"' {
                    scanner.bump();
                }
                scanner.bump(); // opening '"'
                while let Some(ch) = scanner.bump() {
                    if ch == '\\' {
                        scanner.bump();
                    } else if ch == '"' {
                        break;
                    }
                }
                tokens.push(ScanToken { kind: ScanKind::Literal, start, end: scanner.at });
                continue;
            }
            if c == 'b' && scanner.peek_nth(1) == Some('\'') {
                scanner.bump();
                scanner.bump();
                while let Some(ch) = scanner.bump() {
                    if ch == '\\' {
                        scanner.bump();
                    } else if ch == '\'' || ch == '\n' {
                        break;
                    }
                }
                tokens.push(ScanToken { kind: ScanKind::Literal, start, end: scanner.at });
                continue;
            }
            if c == '\'' {
                let next1 = scanner.peek_nth(1);
                let next2 = scanner.peek_nth(2);
                let is_char = next1 == Some('\\')
                    || (next1.is_some_and(|ch| ch != '\'' && ch != '\n') && next2 == Some('\''));
                scanner.bump();
                if is_char {
                    while let Some(ch) = scanner.bump() {
                        if ch == '\\' {
                            scanner.bump();
                        } else if ch == '\'' || ch == '\n' {
                            break;
                        }
                    }
                    tokens.push(ScanToken { kind: ScanKind::Literal, start, end: scanner.at });
                } else {
                    if scanner.rest().starts_with("r#") {
                        scanner.at += 2;
                    }
                    while scanner.peek().is_some_and(|ch| ch == '_' || ch.is_alphanumeric()) {
                        scanner.bump();
                    }
                    tokens.push(ScanToken { kind: ScanKind::Lifetime, start, end: scanner.at });
                }
                continue;
            }
            if scanner.rest().starts_with("r#")
                && scanner.peek_nth(2).is_some_and(|ch| ch == '_' || ch.is_alphabetic())
            {
                scanner.at += 2;
                while scanner.peek().is_some_and(|ch| ch == '_' || ch.is_alphanumeric()) {
                    scanner.bump();
                }
                tokens.push(ScanToken { kind: ScanKind::Ident, start, end: scanner.at });
                continue;
            }
            if c == '_' || c.is_alphabetic() {
                scanner.bump();
                while scanner.peek().is_some_and(|ch| ch == '_' || ch.is_alphanumeric()) {
                    scanner.bump();
                }
                tokens.push(ScanToken { kind: ScanKind::Ident, start, end: scanner.at });
                continue;
            }
            if c.is_ascii_digit() {
                scanner.bump();
                while scanner.peek().is_some_and(|ch| ch.is_ascii_alphanumeric() || ch == '_') {
                    scanner.bump();
                }
                tokens.push(ScanToken { kind: ScanKind::Literal, start, end: scanner.at });
                continue;
            }
            scanner.bump();
            let kind = match c {
                '(' | '[' | '{' => ScanKind::Open(c as u8),
                ')' => ScanKind::Close(b'('),
                ']' => ScanKind::Close(b'['),
                '}' => ScanKind::Close(b'{'),
                _ if c.is_ascii_punctuation() => ScanKind::Punct(c as u8),
                _ => ScanKind::Other,
            };
            tokens.push(ScanToken { kind, start, end: scanner.at });
        }
        let mut partner = vec![None; tokens.len()];
        let mut stack: Vec<(usize, u8)> = Vec::new();
        for (idx, tok) in tokens.iter().enumerate() {
            match tok.kind {
                ScanKind::Open(b) => stack.push((idx, b)),
                ScanKind::Close(b) => {
                    if let Some(pos) = stack.iter().rposition(|&(_, open_b)| open_b == b) {
                        let (open_idx, _) = stack.remove(pos);
                        partner[open_idx] = Some(idx);
                        partner[idx] = Some(open_idx);
                    }
                }
                _ => {}
            }
        }
        Self { text, tokens, partner }
    }

    fn len(&self) -> usize {
        self.tokens.len()
    }

    fn kind(&self, i: usize) -> Option<ScanKind> {
        self.tokens.get(i).map(|t| t.kind)
    }

    fn slice(&self, i: usize) -> &'a str {
        self.tokens.get(i).map_or("", |t| &self.text[t.start..t.end])
    }

    fn is_ident(&self, i: usize) -> bool {
        self.kind(i) == Some(ScanKind::Ident)
    }

    fn is_word(&self, i: usize, word: &str) -> bool {
        self.is_ident(i) && self.slice(i) == word
    }

    fn is_punct(&self, i: usize, byte: u8) -> bool {
        self.kind(i) == Some(ScanKind::Punct(byte))
    }

    fn is_open(&self, i: usize, byte: u8) -> bool {
        self.kind(i) == Some(ScanKind::Open(byte))
    }

    fn is_fat_arrow(&self, i: usize) -> bool {
        self.is_punct(i, b'=')
            && self.is_punct(i + 1, b'>')
            && self.tokens[i].end == self.tokens[i + 1].start
    }

    fn find_semi(&self, mut i: usize) -> Option<usize> {
        while i < self.len() {
            match self.kind(i)? {
                ScanKind::Open(_) => i = self.partner[i]? + 1,
                ScanKind::Close(_) => return None,
                ScanKind::Punct(b';') => return Some(i),
                _ => i += 1,
            }
        }
        None
    }
}

fn blank_preserving_newlines(slice: &str) -> String {
    slice
        .chars()
        .map(|c| match c {
            '\n' | '\r' => c,
            _ => ' ',
        })
        .collect()
}

fn apply_edits(text: &str, mut edits: Vec<(usize, usize, String)>) -> String {
    edits.sort_by_key(|(start, end, _)| (*start, *end));
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    for (start, end, replacement) in edits {
        out.push_str(&text[cursor..start]);
        out.push_str(&replacement);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    out
}

fn skip_inner_attrs(s: &Scanned<'_>, mut i: usize) -> Option<usize> {
    while s.is_punct(i, b'#') && s.is_punct(i + 1, b'!') && s.is_open(i + 2, b'[') {
        i = s.partner[i + 2]? + 1;
    }
    Some(i)
}

fn collect_outer_attrs(s: &Scanned<'_>, mut i: usize) -> Option<(Option<usize>, usize)> {
    let mut attr_start = None;
    while s.is_punct(i, b'#') && s.is_open(i + 1, b'[') {
        if attr_start.is_none() {
            attr_start = Some(s.tokens[i].start);
        }
        i = s.partner[i + 1]? + 1;
    }
    Some((attr_start, i))
}

/// Returns `Some((kw_idx, is_invariant))` if `i` starts an `invariant`, `local invariant`,
/// `assumed invariant`, or `transition` item.
fn claim_keyword_at(s: &Scanned<'_>, i: usize) -> Option<(usize, bool)> {
    if (s.is_word(i, "invariant") || s.is_word(i, "transition"))
        && (s.is_ident(i + 1) || s.is_open(i + 1, b'['))
    {
        return Some((i, s.is_word(i, "invariant")));
    }
    if (s.is_word(i, "local") || s.is_word(i, "assumed"))
        && s.is_word(i + 1, "invariant")
        && (s.is_ident(i + 2) || s.is_open(i + 2, b'['))
    {
        return Some((i + 1, true));
    }
    None
}

/// If `i` starts a top-level model-only claim item that Rattle erases in native builds,
/// returns `Ok(Some((end_byte, next_token_idx)))`. Returns `None` on malformed/unclosed input.
fn match_native_claim(s: &Scanned<'_>, i: usize) -> Option<Option<(usize, usize)>> {
    if (s.is_word(i, "lemma") || s.is_word(i, "property") || s.is_word(i, "cover")) && s.is_ident(i + 1) {
        let semi = s.find_semi(i + 2)?;
        return Some(Some((s.tokens[semi].end, semi + 1)));
    }
    if (s.is_word(i, "accept") || s.is_word(i, "requires") || s.is_word(i, "guarantees"))
        && s.is_ident(i + 1)
        && s.is_punct(i + 2, b':')
    {
        let semi = s.find_semi(i + 3)?;
        return Some(Some((s.tokens[semi].end, semi + 1)));
    }
    if s.is_word(i, "binds") && s.kind(i + 1) == Some(ScanKind::Literal) {
        let semi = s.find_semi(i + 2)?;
        return Some(Some((s.tokens[semi].end, semi + 1)));
    }
    if s.is_word(i, "expect") && s.is_open(i + 1, b'[') {
        let close_bracket = s.partner[i + 1]?;
        let semi = s.find_semi(close_bracket + 1)?;
        return Some(Some((s.tokens[semi].end, semi + 1)));
    }
    if let Some((kw_idx, _)) = claim_keyword_at(s, i) {
        let semi = s.find_semi(kw_idx + 1)?;
        return Some(Some((s.tokens[semi].end, semi + 1)));
    }
    if s.is_word(i, "fair") && (s.is_word(i + 1, "weak") || s.is_word(i + 1, "strong")) {
        let semi = s.find_semi(i + 2)?;
        return Some(Some((s.tokens[semi].end, semi + 1)));
    }
    if s.is_word(i, "recovery") {
        if s.is_open(i + 1, b'{') {
            let close = s.partner[i + 1]?;
            return Some(Some((s.tokens[close].end, close + 1)));
        }
        if s.is_ident(i + 1) && s.is_punct(i + 2, b':') {
            let semi = s.find_semi(i + 3)?;
            return Some(Some((s.tokens[semi].end, semi + 1)));
        }
    }
    if (s.is_word(i, "refines") || s.is_word(i, "spec")) && s.is_ident(i + 1) && s.is_open(i + 2, b'{') {
        let close = s.partner[i + 2]?;
        return Some(Some((s.tokens[close].end, close + 1)));
    }
    if s.is_word(i, "monitor") && s.is_ident(i + 1) && s.is_word(i + 2, "observes") {
        let mut k = i + 3;
        while k < s.len() {
            if s.is_open(k, b'{') {
                let close = s.partner[k]?;
                return Some(Some((s.tokens[close].end, close + 1)));
            }
            match s.kind(k)? {
                ScanKind::Open(_) => k = s.partner[k]? + 1,
                ScanKind::Close(_) | ScanKind::Punct(b';') => return Some(None),
                _ => k += 1,
            }
        }
        return None;
    }
    if s.is_word(i, "model") {
        if s.is_open(i + 1, b'{') {
            let close = s.partner[i + 1]?;
            return Some(Some((s.tokens[close].end, close + 1)));
        }
        if s.is_ident(i + 1) && s.is_open(i + 2, b'{') {
            let close = s.partner[i + 2]?;
            return Some(Some((s.tokens[close].end, close + 1)));
        }
    }
    Some(None)
}

fn skip_non_claim_item(s: &Scanned<'_>, mut i: usize) -> usize {
    let mut k = i;
    if s.is_word(k, "pub") {
        k += 1;
        if s.is_open(k, b'(') {
            if let Some(close) = s.partner[k] {
                k = close + 1;
            }
        }
    }
    while s.is_word(k, "default") || s.is_word(k, "unsafe") || s.is_word(k, "async") {
        k += 1;
    }
    let is_semi_item = s.is_word(k, "use")
        || s.is_word(k, "static")
        || s.is_word(k, "type")
        || s.is_word(k, "shared")
        || s.is_word(k, "aux")
        || s.is_word(k, "param")
        || s.is_word(k, "variant")
        || s.is_word(k, "invariant")
        || s.is_word(k, "transition")
        || s.is_word(k, "lemma")
        || s.is_word(k, "property")
        || s.is_word(k, "fair")
        || s.is_word(k, "cover")
        || s.is_word(k, "accept")
        || s.is_word(k, "expect")
        || s.is_word(k, "requires")
        || s.is_word(k, "guarantees")
        || s.is_word(k, "binds")
        || ((s.is_word(k, "local") || s.is_word(k, "assumed")) && s.is_word(k + 1, "invariant"))
        || (s.is_word(k, "const")
            && !s.is_word(k + 1, "fn")
            && !s.is_word(k + 1, "unsafe")
            && !s.is_word(k + 1, "extern"))
        || (s.is_word(k, "extern") && s.is_word(k + 1, "crate"));

    if is_semi_item {
        return s.find_semi(i).map_or(s.len(), |semi| semi + 1);
    }

    while i < s.len() {
        match s.kind(i) {
            Some(ScanKind::Open(b'{')) => {
                return s.partner[i].map_or(s.len(), |close| close + 1);
            }
            Some(ScanKind::Open(_)) => {
                i = match s.partner[i] {
                    Some(close) => close + 1,
                    None => return s.len(),
                };
            }
            Some(ScanKind::Punct(b';')) => return i + 1,
            _ => i += 1,
        }
    }
    s.len()
}

fn expect_needs_blank_in_model(s: &Scanned<'_>, after_bracket: usize, semi: usize) -> bool {
    let mut k = after_bracket;
    while k < semi {
        if s.is_fat_arrow(k) {
            return s.is_word(k + 2, "proved") || s.is_word(k + 2, "unproved");
        }
        if s.is_word(k, "spec") {
            return true;
        }
        k += 1;
    }
    false
}

fn collect_model_context<'a>(s: &Scanned<'a>) -> (HashSet<&'a str>, HashSet<&'a str>, HashSet<&'a str>) {
    let mut mutex_shareds = HashSet::new();
    let mut array_shareds = HashSet::new();
    let mut expected_claims = HashSet::new();
    let mut i = 0;
    while i < s.len() {
        let Some(next) = skip_inner_attrs(s, i) else { break };
        i = next;
        if i >= s.len() {
            break;
        }
        let Some((_, next)) = collect_outer_attrs(s, i) else { break };
        i = next;
        if i >= s.len() {
            break;
        }
        if s.is_punct(i, b';') {
            i += 1;
            continue;
        }
        if s.is_word(i, "shared") && s.is_ident(i + 1) && s.is_punct(i + 2, b':') {
            if let Some(semi) = s.find_semi(i + 3) {
                let ty = i + 3;
                let is_mutex = s.is_word(ty, "Mutex")
                    || (s.is_open(ty, b'[') && s.is_word(ty + 1, "Mutex"))
                    || (ty..semi).take_while(|&k| !s.is_punct(k, b'=') && !s.is_punct(k, b'<')).any(|k| s.is_word(k, "Mutex"));
                if is_mutex {
                    mutex_shareds.insert(s.slice(i + 1));
                } else if s.is_open(ty, b'[') {
                    array_shareds.insert(s.slice(i + 1));
                }
                i = semi + 1;
                continue;
            }
        }
        if s.is_word(i, "expect") && s.is_open(i + 1, b'[') {
            if let Some(close_bracket) = s.partner[i + 1] {
                if let Some(semi) = s.find_semi(close_bracket + 1) {
                    if !expect_needs_blank_in_model(s, close_bracket + 1, semi) {
                        let mut k = close_bracket + 1;
                        while k < semi {
                            if s.is_fat_arrow(k) && s.is_word(k + 2, "violates") {
                                let mut c = k + 3;
                                while c < semi {
                                    if s.is_ident(c) {
                                        expected_claims.insert(s.slice(c));
                                    }
                                    c += 1;
                                }
                                break;
                            }
                            k += 1;
                        }
                    }
                    i = semi + 1;
                    continue;
                }
            }
        }
        i = skip_non_claim_item(s, i);
    }
    (mutex_shareds, array_shareds, expected_claims)
}

fn mentions_any(s: &Scanned<'_>, from: usize, to: usize, names: &HashSet<&str>) -> bool {
    (from..to).any(|k| s.is_ident(k) && names.contains(s.slice(k)))
}

fn uses_rattle_unsupported_proc_method(s: &Scanned<'_>, from: usize, to: usize) -> bool {
    for k in from..to {
        if !s.is_punct(k, b'.') {
            continue;
        }
        if s.is_word(k + 1, "started") && s.is_open(k + 2, b'(') {
            return true;
        }
        if s.is_word(k + 1, "at") && s.is_open(k + 2, b'(') && s.kind(k + 3) == Some(ScanKind::Literal) {
            return true;
        }
    }
    false
}

fn derefs_mutex(s: &Scanned<'_>, from: usize, to: usize, mutexes: &HashSet<&str>) -> bool {
    for k in from..to {
        if !s.is_punct(k, b'*') {
            continue;
        }
        let is_binary_mul = k > from
            && matches!(
                s.kind(k - 1),
                Some(ScanKind::Ident | ScanKind::Literal | ScanKind::Close(b'(') | ScanKind::Close(b'['))
            );
        if is_binary_mul {
            continue;
        }
        let mut target = k + 1;
        while target < to && s.is_open(target, b'(') {
            target += 1;
        }
        if target < to && s.is_ident(target) && mutexes.contains(s.slice(target)) {
            return true;
        }
    }
    false
}

/// Parses `[VARIANT, !VARIANT]` between `open + 1` and `close`, returning the prefix
/// `(!VARIANT || VARIANT || )` matching `parser.rs`.
fn parse_variant_gate(s: &Scanned<'_>, mut i: usize, close: usize) -> Option<String> {
    let mut out = String::new();
    let mut count = 0usize;
    while i < close {
        let negated = s.is_punct(i, b'!');
        if negated {
            i += 1;
        }
        if !s.is_ident(i) || i >= close {
            return None;
        }
        let name = s.slice(i);
        if !negated {
            out.push('!');
        }
        out.push_str(name);
        out.push_str(" || ");
        count += 1;
        i += 1;
        if i < close {
            if !s.is_punct(i, b',') {
                return None;
            }
            i += 1;
        }
    }
    (count > 0).then_some(out)
}

fn strip_spec_body_for_model(
    s: &Scanned<'_>,
    text: &str,
    mut i: usize,
    close: usize,
    edits: &mut Vec<(usize, usize, String)>,
) -> Option<()> {
    while i < close {
        if (s.is_word(i, "lemma") || s.is_word(i, "cover")) && s.is_ident(i + 1) {
            let semi = s.find_semi(i + 2)?;
            if semi < close {
                let start = s.tokens[i].start;
                let end = s.tokens[semi].end;
                edits.push((start, end, blank_preserving_newlines(&text[start..end])));
                i = semi + 1;
                continue;
            }
        }
        match s.kind(i)? {
            ScanKind::Open(_) => i = s.partner[i]? + 1,
            _ => i += 1,
        }
    }
    Some(())
}

const UNANSWERED: &str = "no engine answered it";

fn unanswered(kind: Kind, id: &str, line: Option<u32>) -> Claim {
    Claim {
        kind,
        id: id.to_owned(),
        line,
        status: Status::Unchecked,
        reason: UNANSWERED.to_owned(),
        cause: None,
        next: String::new(),
        accepted: None,
    }
}

fn first(tokens: &[Token]) -> Option<u32> {
    tokens.first().map(|t| t.line)
}

/// Every claim of the program, or of its specification `spec`, before anything is known.
pub(crate) fn declared(program: &Program, spec: Option<&str>) -> Vec<Claim> {
    let property = |p: &crate::ast::Property| {
        unanswered(Kind::LeadsTo, &p.name, first(p.formula.parts()[0]))
    };
    let mut out = Vec::new();
    match spec {
        Some(name) => {
            for s in program.specs.iter().filter(|s| s.name == name) {
                out.extend(s.invariants.iter().map(|i| unanswered(Kind::Invariant, &i.name, first(&i.expr))));
                out.extend(s.properties.iter().map(property));
            }
        }
        None => {
            out.extend(program.invariants.iter().map(|i| unanswered(Kind::Invariant, &i.name, first(&i.expr))));
            out.extend(program.transitions.iter().map(|t| unanswered(Kind::Transition, &t.name, first(&t.expr))));
            out.extend(program.properties.iter().map(property));
            let hot = program.monitors.iter().filter(|m| m.states.iter().any(|s| s.hot));
            out.extend(hot.map(|m| unanswered(Kind::LeadsTo, &m.name, Some(m.line))));
            out.extend(program.refinements.iter().map(|r| unanswered(Kind::Refinement, &r.spec, Some(r.line))));
        }
    }
    out.extend(BUILT_IN.map(|kind| unanswered(kind, kind.slug(), None)));
    out
}

/// Two claims under one name would share their answers, and so would a claim named after a
/// built-in one.
pub(crate) fn distinct(program: &Program) -> Result<()> {
    let specs = program.specs.iter().map(|s| Some(s.name.as_str()));
    for spec in [None].into_iter().chain(specs) {
        let mut seen: BTreeMap<String, Kind> = BTreeMap::new();
        for claim in declared(program, spec).into_iter().rev() {
            let line = claim.line.unwrap_or(1);
            match seen.insert(claim.id.clone(), claim.kind) {
                Some(kind) if BUILT_IN.contains(&kind) => {
                    return Err(Error::at(line, format!("`{}` names a built-in claim: rename this {}", claim.id, claim.kind.slug())));
                }
                Some(kind) => {
                    return Err(Error::at(line, format!("`{}` is also the name of a {}: each claim needs its own name", claim.id, kind.slug())));
                }
                None => {}
            }
        }
    }
    for claim in program.invariants.iter().chain(&program.transitions).chain(program.specs.iter().flat_map(|s| &s.invariants)) {
        if let Some((name, _)) = claim.when.iter().find(|(name, _)| !program.variants.iter().any(|v| v.name == *name)) {
            let line = first(&claim.expr).unwrap_or(1);
            return Err(Error::at(line, format!("`{}` is claimed by `{name}`, which is no `variant` of this program", claim.name)));
        }
    }
    let own = (&program.invariants, &program.lemmas);
    for (n, (invariants, lemmas)) in [own].into_iter().chain(program.specs.iter().map(|s| (&s.invariants, &s.lemmas))).enumerate() {
        for claim in invariants.iter().chain(lemmas).chain(program.transitions.iter().filter(|_| n == 0)) {
            if let Some(missing) = claim.by.iter().flatten().find(|n| !invariants.iter().chain(lemmas).any(|c| c.name == **n)) {
                let line = first(&claim.expr).unwrap_or(1);
                return Err(Error::at(line, format!("`{}` rests on `{missing}`, which is no invariant or lemma beside it", claim.name)));
            }
        }
    }
    let claims = declared(program, None);
    for (k, accept) in program.acceptances.iter().enumerate() {
        // `danger audit` answers for these two: a break it makes, and a variant no `expect` runs.
        let audited = accept.claim.starts_with("break_") || program.variants.iter().any(|v| v.name == accept.claim);
        if !audited && !claims.iter().any(|c| c.id == accept.claim) {
            let known: Vec<&str> = claims.iter().map(|c| c.id.as_str()).collect();
            return Err(Error::at(accept.line, format!("`accept {}` names no claim of this program: its claims are {}", accept.claim, known.join(", "))));
        }
        if program.acceptances[..k].iter().any(|a| a.claim == accept.claim) {
            return Err(Error::at(accept.line, format!("`{}` is accepted twice", accept.claim)));
        }
    }
    for expect in &program.expectations {
        for verdict in [Some(&expect.verdict), expect.local_verdict.as_ref()].into_iter().flatten() {
            let (claim, given): (&String, &[String]) = match verdict {
                Verdict::Proved { claim, given, .. } => (claim, given),
                Verdict::Unproved(claim) => (claim, &[]),
                _ => continue,
            };
            // A claim of a spec, which `danger test` proves of that spec.
            let of_spec = |id: &str| program.specs.iter().any(|s| s.invariants.iter().chain(&s.lemmas).any(|i| i.name == id));
            if let Some(unknown) = [claim].into_iter().chain(given).find(|id| !claims.iter().any(|c| c.id == **id) && !of_spec(id)) {
                return Err(Error::at(expect.line, format!("`{unknown}` in this `expect` names no claim of this program")));
            }
        }
    }
    Ok(())
}

/// How a run ends, across every engine and claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Overall {
    Settled,
    Accepted,
    Undecided,
    /// Undecided, and the program may have behaviors that the search does not explore.
    Refused,
    Broken,
    /// The source accepts a gap that is not there.
    Stale,
}

impl Overall {
    pub(crate) fn slug(self) -> &'static str {
        match self {
            Self::Settled => "settled",
            Self::Accepted => "accepted",
            Self::Undecided => "undecided",
            Self::Refused => "refused",
            Self::Broken => "broken",
            Self::Stale => "stale_acceptance",
        }
    }

    pub(crate) fn code(self) -> u8 {
        match self {
            Self::Settled | Self::Accepted => 0,
            Self::Broken => 1,
            Self::Undecided => 2,
            Self::Refused => 3,
            Self::Stale => 4,
        }
    }
}

/// Every claim of one run, with what each engine said.
#[derive(Clone, Debug, Default)]
pub(crate) struct Report {
    file: String,
    claims: Claims,
    order: Vec<String>,
    refused: Option<String>,
    /// The search failed, and its output does not say which claim that breaks.
    unnamed: Option<String>,
    /// Whether an acceptance must still be needed: only the default case decides that.
    default: bool,
    proving: bool,
    cut_short: bool,
    states: Option<u64>,
    growing: Vec<Growing>,
    /// These are a specification's claims, which `--prove` and `accept` do not cover.
    spec: bool,
    /// The lemmas, which a search does not read.
    lemmas: Vec<String>,
    /// Each specification that makes claims, with their names. Only a run with `--spec` tries them.
    specs: Vec<(String, Vec<String>)>,
    /// The claims that this selection of variants does not make.
    off: BTreeSet<String>,
    /// The claims that no answer settles, though a run may break them.
    unheard: Vec<crate::discipline::Unheard>,
    /// Faults in how the model is written, each with its line, that break no claim by themselves.
    warnings: Vec<(u32, String)>,
}

/// A claim as a reader sees it: one status, one reason, one thing to do.
pub(crate) struct Row {
    pub claim: Claim,
    pub outcome: Outcome,
}

fn listed(ids: &[&str]) -> String {
    ids.iter().map(|id| format!("`{id}`")).collect::<Vec<_>>().join(" and ")
}

impl Report {
    /// The claims of a `.dg` program under one selection, all still open.
    pub(crate) fn of(program: &Program, file: &str, spec: Option<&str>, variants: &[String], default: bool) -> Self {
        let mut report = Report { file: file.to_owned(), default: default && spec.is_none(), spec: spec.is_some(), ..Report::default() };
        report.lemmas = program.lemmas.iter().map(|l| l.name.clone()).collect();
        let claims = |s: &crate::ast::Spec| s.invariants.iter().map(|i| &i.name).chain(s.properties.iter().map(|p| &p.name)).cloned().collect::<Vec<_>>();
        report.specs = program.specs.iter().map(|s| (s.name.clone(), claims(s))).filter(|(_, all)| !all.is_empty()).collect();
        if spec.is_none() {
            report.warnings = crate::apart::warnings(program);
            report.unheard.clone_from(&program.discipline.unheard);
        }
        if spec.is_none() {
            let off = program.invariants.iter().chain(&program.transitions).filter(|c| !c.claimed(variants));
            report.off = off.map(|c| c.name.clone()).collect();
        }
        for mut claim in declared(program, spec) {
            if spec.is_none() {
                claim.accepted = program.acceptances.iter().find(|a| a.claim == claim.id).map(|a| a.reason.clone());
            }
            report.add(claim);
        }
        report
    }

    /// The claims of a program that declares none of its own.
    pub(crate) fn built_in(file: &str) -> Self {
        let mut report = Report { file: file.to_owned(), ..Report::default() };
        BUILT_IN.into_iter().for_each(|kind| report.add(unanswered(kind, kind.slug(), None)));
        report
    }

    fn add(&mut self, mut claim: Claim) {
        if self.off.contains(&claim.id) && !matches!(claim.status, Status::Broken { .. }) {
            return;
        }
        if let Some(limit) = self.unheard.iter().find(|u| u.claim == claim.id) {
            let declined = claim.reason.starts_with(&limit.why);
            if declined || matches!(claim.status, Status::Proved { .. } | Status::Checked { .. }) {
                (claim.status, claim.reason) = (Status::Unchecked, limit.why.clone());
            }
            if matches!(claim.status, Status::Unchecked | Status::Unproved { elsewhere: false, .. }) && claim.reason != UNANSWERED {
                claim.next.clone_from(&limit.next);
            }
        }
        if !self.order.contains(&claim.id) {
            self.order.push(claim.id.clone());
        }
        self.claims.add(claim);
    }

    pub(crate) fn searched(&mut self, answers: &Answers) {
        self.refused.clone_from(&answers.refused);
        self.cut_short = answers.stopped;
        self.states = answers.states;
        self.growing.clone_from(&answers.growing);
        answers.claims.iter().cloned().for_each(|c| self.add(c));
    }

    pub(crate) fn proved(&mut self, answers: &[Claim]) {
        self.proving = true;
        answers.iter().cloned().for_each(|c| self.add(c));
    }

    pub(crate) fn states(&self) -> Option<usize> {
        self.states.and_then(|n| n.try_into().ok())
    }

    /// Whether the last search left states out because of a bound on their number.
    pub(crate) fn stopped_at_bound(&self) -> bool {
        self.cut_short
    }

    /// Whether every claim is settled without the search that is still to come. An accepted claim
    /// is not: the search could find the run that breaks it.
    pub(crate) fn needs_no_search(&self) -> bool {
        self.order.iter().all(|id| self.claims.settled(id).is_some())
    }

    pub(crate) fn failed_without_a_name(&mut self, why: &str) {
        self.unnamed = Some(why.to_owned());
    }

    pub(crate) fn ids(&self) -> impl Iterator<Item = (Kind, &str)> {
        self.order.iter().filter_map(|id| Some((self.claims.answers(id).first()?.kind, id.as_str())))
    }

    /// The claims that hold in every state at the model's values.
    pub(crate) fn exhausted(&self) -> impl Iterator<Item = (Kind, &str)> {
        self.ids().filter(|(_, id)| self.claims.settled(id) == Some(Scope::Model))
    }

    /// Whether some claim holds for no more than the model's values.
    pub(crate) fn could_reach_further(&self) -> bool {
        self.ids().any(|(kind, id)| crate::search::lasting(kind) && self.claims.settled(id).is_none_or(|scope| scope <= Scope::Model))
    }

    /// The answer that `expect .. => proved CLAIM given ..;` asks about, and whether it is for every size.
    pub(crate) fn proofs(&self, id: &str) -> impl Iterator<Item = (&BTreeSet<String>, bool)> {
        self.claims.answers(id).iter().filter_map(|c| match &c.status {
            Status::Proved { scope, given } => Some((given, *scope >= Scope::Limited)),
            _ => None,
        })
    }

    /// Whether the claim has no proof, and the prover failed to prove it or a run breaks it: what
    /// `expect [BUG] => unproved CLAIM;` asks.
    pub(crate) fn refuted(&self, id: &str) -> bool {
        let answers = self.claims.answers(id);
        self.proofs(id).next().is_none() && answers.iter().any(|c| matches!(c.status, Status::Unproved { .. } | Status::Broken { .. }))
    }

    /// The claims that a run breaks.
    pub(crate) fn broken(&self) -> Vec<String> {
        self.order.iter().filter(|id| self.claims.outcome(id) == Outcome::Broken).cloned().collect()
    }

    pub(crate) fn overall(&self) -> Overall {
        if self.unnamed.is_some() {
            return Overall::Broken;
        }
        match self.claims.verdict() {
            Outcome::Broken => Overall::Broken,
            _ if !self.stale().is_empty() => Overall::Stale,
            Outcome::Settled => Overall::Settled,
            Outcome::Accepted => Overall::Accepted,
            Outcome::Undecided if self.refused.is_some() => Overall::Refused,
            Outcome::Undecided => Overall::Undecided,
        }
    }

    /// Accepted claims that this run settles.
    fn stale(&self) -> Vec<&str> {
        let accepted = |id: &&String| self.claims.answers(id).iter().any(|c| c.accepted.is_some());
        let ids = self.order.iter().filter(|_| self.default).filter(accepted);
        ids.filter(|id| self.claims.settled(id).is_some()).map(String::as_str).collect()
    }

    /// Whether all that keeps the claims open is a left side that no run reached.
    pub(crate) fn vacuous(&self) -> bool {
        let open: Vec<Row> = self.rows().into_iter().filter(|r| r.outcome == Outcome::Undecided).collect();
        !open.is_empty() && open.iter().all(|r| r.claim.reason.contains("never put to the test") || r.claim.reason.contains("no processes"))
    }

    pub(crate) fn rows(&self) -> Vec<Row> {
        self.order.iter().map(|id| self.row(id)).collect()
    }

    fn row(&self, id: &str) -> Row {
        let outcome = self.claims.outcome(id);
        let answers = self.claims.answers(id);
        let mut claim = self.claims.telling(id).cloned().expect("a listed claim has an answer");
        claim.line = answers.iter().find_map(|c| c.line.filter(|_| matches!(c.status, Status::Broken { .. }))).or(answers[0].line).or(claim.line);
        claim.accepted = answers.iter().find_map(|c| c.accepted.clone());
        let elsewhere = answers.iter().find(|c| matches!(c.status, Status::Unproved { elsewhere: true, .. }));
        let failed = answers.iter().find(|c| matches!(c.status, Status::Unproved { .. }));
        let open = |c: &&Claim| matches!(c.status, Status::Unchecked) && c.reason != UNANSWERED;
        let mut undecided: Vec<&Claim> = Vec::new();
        for c in answers.iter().filter(open) {
            if !undecided.iter().any(|u| u.reason == c.reason) {
                undecided.push(c);
            }
        }
        if let (Some(settled), Status::Proved { scope, .. } | Status::Checked { scope }) = (self.claims.settled(id), &mut claim.status) {
            *scope = settled;
        }
        match (&claim.status, outcome) {
            (_, Outcome::Undecided) if elsewhere.is_some() => {
                claim = elsewhere.cloned().unwrap_or(claim);
                claim.line = answers[0].line.or(claim.line);
            }
            (_, Outcome::Broken) => {
                if claim.next.is_empty() {
                    claim.next = format!("fix the program so that no run breaks `{id}`: the trace is a real run");
                }
            }
            (Status::Proved { given, .. }, _) if !given.is_empty() => {
                let given: Vec<&str> = given.iter().map(String::as_str).collect();
                let missing: Vec<&str> = given.iter().copied().filter(|g| self.claims.settled(g).is_none()).collect();
                claim.reason.push_str(&format!(", given {}", listed(&given)));
                claim.next.clear();
                if !missing.is_empty() {
                    let word = if missing.len() == 1 { "is" } else { "are" };
                    claim.reason.push_str(&format!(", but {} {word} not settled", listed(&missing)));
                    claim.next = format!("settle {}", listed(&missing));
                }
            }
            (Status::Checked { .. }, Outcome::Settled) => {
                claim.next.clear();
                if let Some(failed) = failed {
                    claim.reason.push_str(&format!("; no proof reaches further: {}", failed.reason));
                }
            }
            (Status::Unproved { .. }, _) => {
                let search: Vec<&str> = undecided.iter().map(|c| c.reason.as_str()).collect();
                claim.reason = [&[claim.reason.as_str()], search.as_slice()].concat().join("; ");
                if claim.next.is_empty() {
                    claim.next = "state the fact that rules out the stuck step as `lemma NAME: ..;`, and check again with --prove".into();
                }
            }
            (Status::Unchecked, _) => {
                if !undecided.is_empty() {
                    claim.reason = undecided.iter().map(|c| c.reason.as_str()).collect::<Vec<_>>().join("; ");
                }
                // The prover answers last, and knows better than a search that was cut short.
                claim.next = undecided.iter().rev().map(|c| c.next.as_str()).find(|n| !n.is_empty()).unwrap_or_default().to_owned();
                if claim.next.is_empty() {
                    claim.next = self.beyond_search();
                }
            }
            _ => claim.next.clear(),
        }
        if outcome == Outcome::Accepted {
            claim.next.clear();
        }
        Row { claim, outcome }
    }

    /// What to do for a claim that a longer search is no help with.
    fn beyond_search(&self) -> String {
        if !self.proving && !self.spec {
            return "check again with --prove, which covers runs of every length".into();
        }
        if self.growing.is_empty() {
            return "give the params small values in a `model { .. }` block, and check again".into();
        }
        let bound = danger_rt::claims::bounds(&self.growing);
        if self.spec { bound } else { format!("{bound}, or write `accept CLAIM: \"REASON\";` for a gap that is acceptable") }
    }

    fn place(&self, line: Option<u32>) -> String {
        line.map_or_else(String::new, |line| format!("  {}:{line}", self.file))
    }

    /// One line for each claim, then what is known of each one still open.
    pub(crate) fn text(&self) -> String {
        let rows = self.rows();
        let width = rows.iter().map(|r| r.claim.id.len()).max().unwrap_or(0);
        let mut out = String::from("\nclaims\n");
        for Row { claim, outcome } in &rows {
            let mark = match outcome {
                Outcome::Settled => "ok",
                Outcome::Accepted => "accepted",
                Outcome::Undecided => "OPEN",
                Outcome::Broken => "BROKEN",
            };
            let what = match (&claim.status, outcome) {
                (Status::Proved { scope, given }, _) => {
                    let given: Vec<&str> = given.iter().map(String::as_str).collect();
                    let given = if given.is_empty() { String::new() } else { format!(", given {}", listed(&given)) };
                    let limits = claim.reason.split_once(crate::formal::claims::WHERE).filter(|_| matches!(scope, Scope::Limited | Scope::Capped));
                    let limits = limits.map(|(_, all)| format!(" where {}", all.split(", ").next().unwrap_or(all)));
                    format!("proved, {}{}{given}", if limits.is_some() { runs(Scope::Every) } else { runs(*scope) }, limits.unwrap_or_default())
                }
                (Status::Checked { scope }, _) => match claim.reason.split_once(crate::formal::claims::FOR).filter(|_| *scope > Scope::Model) {
                    Some((_, params)) => format!("checked, every value of {params}"),
                    None => format!("checked, {}", runs(*scope)),
                },
                (status, _) => status.slug().to_owned(),
            };
            let line = format!("  {mark:<8}  {:<width$}  {what}{}", claim.id, self.place(claim.line));
            out.push_str(line.trim_end());
            out.push('\n');
        }
        let mut told: Vec<(Vec<&str>, &Row)> = Vec::new();
        for row in rows.iter().filter(|r| r.outcome != Outcome::Settled) {
            let same = |other: &Row| {
                other.outcome == row.outcome && other.claim.accepted == row.claim.accepted
                    && other.claim.status == row.claim.status && other.claim.reason == row.claim.reason && other.claim.next == row.claim.next
            };
            match told.iter_mut().find(|(_, first)| same(first)) {
                Some((ids, _)) => ids.push(&row.claim.id),
                None => told.push((vec![&row.claim.id], row)),
            }
        }
        let several = rows.iter().filter(|r| r.outcome == Outcome::Broken).count() > 1;
        for (ids, Row { claim, .. }) in told {
            out.push_str(&format!("\n{}{}\n", ids.join(", "), if ids.len() == 1 { self.place(claim.line) } else { String::new() }));
            out.push_str(&format!("  why: {}\n", claim.reason));
            if let Some(accepted) = &claim.accepted {
                out.push_str(&format!("  accepted in the source: {accepted}\n"));
            }
            match &claim.status {
                Status::Unproved { stuck: Some(stuck), elsewhere: true } => {
                    out.push_str(&format!("  the prover's run ends in:\n{}\n", indented(stuck)));
                }
                Status::Unproved { stuck: Some(stuck), .. } => {
                    out.push_str(&format!("  stuck step, which the program may never take, so it is no evidence of a bug:\n{}\n", indented(stuck)));
                }
                Status::Broken { trace: Some(trace) } if several => {
                    out.push_str(&format!("  trace: above, from the line \"{}\"\n", trace.lines().next().unwrap_or_default()));
                }
                Status::Broken { trace: Some(_) } => out.push_str("  trace: the counterexample above\n"),
                _ => {}
            }
            if !claim.next.is_empty() {
                out.push_str(&format!("  next: {}\n", claim.next));
            }
        }
        if let Some(unread) = self.unread() {
            out.push_str(&format!("\nnot checked: {unread}\n"));
        }
        for (line, warning) in &self.warnings {
            out.push_str(&format!("\nwarning: {}:{line}: {warning}\n", self.file));
        }
        for id in self.stale() {
            out.push_str(&format!("\nerror: `accept {id}` accepts a gap that this run closes\n  next: delete the `accept {id}` line\n"));
        }
        if let Some(why) = &self.unnamed {
            out.push_str(&format!("\nThe search failed: {why}\n"));
        }
        out
    }

    /// The claims of the file that this run says nothing about: its lemmas, and those of its specs.
    fn unread(&self) -> Option<String> {
        if self.spec {
            return None;
        }
        let names = |all: &[String]| listed(&all.iter().map(String::as_str).collect::<Vec<_>>());
        let mut out = Vec::new();
        if !self.proving && !self.lemmas.is_empty() {
            let (verb, one) = if self.lemmas.len() == 1 { ("is a lemma", "it") } else { ("are lemmas", "one") };
            out.push(format!("{} {verb}, which only `danger prove` reads. To check {one}, write it as an `invariant`", names(&self.lemmas)));
        }
        for (spec, claims) in &self.specs {
            let (verb, them) = if claims.len() == 1 { ("is a claim", "it") } else { ("are claims", "them") };
            out.push(format!("{} {verb} of `spec {spec}`, which this run did not try. To check {them}, add `--spec {spec}`", names(claims)));
        }
        (!out.is_empty()).then(|| out.join(". "))
    }

    /// `2 of 5 claims settled`, with the accepted ones, and those that wait only for another claim.
    pub(crate) fn tally(&self) -> String {
        let outcomes: Vec<Outcome> = self.order.iter().map(|id| self.claims.outcome(id)).collect();
        let count = |o: Outcome| outcomes.iter().filter(|x| **x == o).count();
        let mut out = format!("{} of {} claims settled", count(Outcome::Settled), outcomes.len());
        if count(Outcome::Accepted) > 0 {
            out.push_str(&format!(", {} accepted", count(Outcome::Accepted)));
        }
        let mut waiting: BTreeMap<BTreeSet<String>, Vec<String>> = BTreeMap::new();
        for Row { claim, .. } in self.rows().into_iter().filter(|r| r.outcome == Outcome::Undecided) {
            if let Status::Proved { given, .. } = claim.status {
                waiting.entry(given).or_default().push(claim.id);
            }
        }
        for (given, ids) in waiting {
            let given: Vec<&str> = given.iter().map(String::as_str).collect();
            let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
            let what = if ids.len() > 3 { format!("{} claims", ids.len()) } else { listed(&ids) };
            out.push_str(&format!("; {what} proved given {}", listed(&given)));
        }
        out
    }

    /// `"overall":..,"claims":[..]`, and the acceptances that have to go.
    pub(crate) fn json(&self) -> String {
        let rows: Vec<String> = self.rows().iter().map(|r| json(r, &self.file)).collect();
        let stale: Vec<String> = self.stale().into_iter().map(quoted).collect();
        let mut out = format!("\"overall\":{},\"claims\":[{}]", quoted(self.overall().slug()), rows.join(","));
        if !stale.is_empty() {
            out.push_str(&format!(",\"stale_acceptances\":[{}]", stale.join(",")));
        }
        if let Some(unread) = self.unread() {
            out.push_str(&format!(",\"not_checked\":{}", quoted(&unread)));
        }
        if !self.warnings.is_empty() {
            let warnings: Vec<String> = self.warnings.iter().map(|(line, text)| format!("{{\"line\":{line},\"text\":{}}}", quoted(text))).collect();
            out.push_str(&format!(",\"warnings\":[{}]", warnings.join(",")));
        }
        out
    }
}

fn runs(scope: Scope) -> &'static str {
    match scope {
        Scope::Every => "every value of the params",
        Scope::Model => "the model's values",
        Scope::Limited | Scope::Capped => "more values of the params than the model's",
        Scope::Constrained => "only within the model's constraints",
    }
}

fn indented(text: &str) -> String {
    text.trim_matches('\n').lines().map(|l| format!("    {}", l.trim_start_matches("    "))).collect::<Vec<_>>().join("\n")
}

fn json(Row { claim, outcome }: &Row, file: &str) -> String {
    let text = |value: Option<&str>| value.map_or_else(|| "null".to_owned(), quoted);
    let (scope, given, evidence) = match &claim.status {
        Status::Proved { scope, given } => (Some(scope.slug()), given.iter().map(|g| quoted(g)).collect(), None),
        Status::Checked { scope } => (Some(scope.slug()), Vec::new(), None),
        Status::Broken { trace } => (None, Vec::new(), Some(("trace", trace.as_deref()))),
        Status::Unproved { stuck, .. } => (None, Vec::new(), Some(("stuck", stuck.as_deref()))),
        Status::Unchecked => (None, Vec::new(), None),
    };
    let mut out = format!(
        "{{\"id\":{},\"kind\":{},\"file\":{},\"line\":{},\"outcome\":{},\"status\":{},\"scope\":{},\"given\":[{}],\"reason\":{},\"next\":{},\"accepted\":{}",
        quoted(&claim.id),
        quoted(claim.kind.slug()),
        quoted(file),
        claim.line.map_or_else(|| "null".to_owned(), |l| l.to_string()),
        quoted(outcome.slug()),
        quoted(claim.status.slug()),
        text(scope),
        given.join(","),
        quoted(&claim.reason),
        text(Some(claim.next.as_str()).filter(|n| !n.is_empty())),
        text(claim.accepted.as_deref()),
    );
    if let Some((name, value)) = evidence {
        out.push_str(&format!(",\"{name}\":{}", text(value)));
    }
    if let Some(cause) = claim.cause {
        out.push_str(&format!(",\"cause\":{}", quoted(cause.slug())));
    }
    out.push('}');
    out
}

#[cfg(test)]
mod tests {
    use crate::{lexer, parser};

    fn refusal(source: &str) -> String {
        parser::parse(lexer::lex(source).unwrap()).err().map(|e| e.message).unwrap_or_default()
    }

    #[test]
    fn the_new_lines_are_blanked_in_place_for_the_other_compiler() {
        let text = "shared x: u8 = 0;\naccept overflow: \"at most; 2\"; // why\nexpect [] => proved a\n    given overflow;\nexpect [] => pass;\n";
        let plain = super::plain(text).unwrap();
        assert_eq!(plain.len(), text.len());
        assert_eq!(plain.lines().map(str::trim).collect::<Vec<_>>(), ["shared x: u8 = 0;", "// why", "", "", "expect [] => pass;"]);
        assert_eq!(super::plain("expect [] => pass;"), None);
    }

    #[test]
    fn an_acceptance_names_one_claim_and_gives_a_reason() {
        let model = "shared x: u8 = 0; proc p { store x = 1; } invariant a: x <= 1;";
        assert_eq!(refusal(&format!("{model} accept overflow: \"rare\";")), "");
        assert!(refusal(&format!("{model} accept b: \"rare\";")).contains("names no claim of this program: its claims are a, panic"));
        assert!(refusal(&format!("{model} accept a: \"x\"; accept a: \"y\";")).contains("accepted twice"));
        assert!(refusal(&format!("{model} expect [] => proved b;")).contains("names no claim"));
        assert!(refusal(&format!("{model} expect [] => proved a given b;")).contains("names no claim"));
        for bad in ["accept a: \"  \";", "accept a: 3;", "accept a: ;"] {
            assert!(parser::parse(lexer::lex(bad).unwrap()).unwrap_err().message.contains("say why"), "{bad}");
        }
    }

    #[test]
    fn no_claim_can_take_the_name_of_another_or_of_a_built_in_one() {
        let model = "shared x: u8 = 0; proc p { store x = 1; }";
        assert!(refusal(&format!("{model} invariant overflow: x <= 1;")).contains("built-in claim"));
        assert!(refusal(&format!("{model} property deadlock: eventually (x == 1);")).contains("built-in claim"));
        assert!(refusal(&format!("{model} invariant a: x <= 1; transition a: old.x <= x;")).contains("also the name"));
        assert!(refusal(&format!("{model} invariant a: x <= 1; invariant a: x <= 2;")).contains("also the name"));
        assert_eq!(refusal(&format!("{model} invariant a: x <= 1; transition b: old.x <= x;")), "");
    }

    #[test]
    fn plain_native_blanks_all_model_claims_and_preserves_rust_and_line_counts() {
        let text = concat!(
            "use std::sync::Arc;\n",
            "#[path = \"buckets.dg\"]\n",
            "mod buckets;\n",
            "pub use self::buckets::first_pending_task;\n",
            "param N: usize = 2;\n",
            "variant buggy;\n",
            "variant other;\n",
            "model {\n",
            "    N = 2;\n",
            "    constraint N >= 1;\n",
            "}\n",
            "model small {\n",
            "    N = 1;\n",
            "}\n",
            "pub struct Helper<'a> {\n",
            "    pub label: &'a str,\n",
            "    pub sep: char,\n",
            "}\n",
            "impl<'a> Helper<'a> {\n",
            "    pub fn new(label: &'a str) -> Self {\n",
            "        // invariant inside fn must stay: /* nested /* comment */ */\n",
            "        let _raw = r#\"lemma fake: true;\"#;\n",
            "        Self { label, sep: ';' }\n",
            "    }\n",
            "}\n",
            "shared lock: Mutex<u64> = 0;\n",
            "aux seen: bool = false;\n",
            "proc Worker[w in 0..N] {\n",
            "    lock g = lock { *g += 1; }\n",
            "}\n",
            "spec Abstract {\n",
            "    var count: u64 = 0;\n",
            "    action step() { count += 1; }\n",
            "    invariant ok: count <= N as u64;\n",
            "}\n",
            "monitor Watch observes Msg {\n",
            "    start state Init {\n",
            "        on _ => {}\n",
            "    }\n",
            "}\n",
            "refines Abstract {\n",
            "    count: (*lock),\n",
            "}\n",
            "lemma helper_lemma: forall i in 0..N {\n",
            "    let _s = \"semi; inside\";\n",
            "    i < N\n",
            "};\n",
            "#[inductive]\n",
            "invariant [!buggy, !other] lock_ok:\n",
            "    forall i in 0..N {\n",
            "        (*lock) <= N as u64\n",
            "    };\n",
            "local invariant local_ok: seen || !seen;\n",
            "assumed invariant assumed_ok: true;\n",
            "transition [!buggy] mono: old.seen == seen || seen;\n",
            "property done: always eventually Worker[0].done();\n",
            "fair weak Worker;\n",
            "cover hit: seen;\n",
            "requires pre: N >= 1;\n",
            "guarantees post: true;\n",
            "binds \"foo::bar\";\n",
            "recovery {\n",
            "    seen = false;\n",
            "}\n",
            "accept overflow: \"bounded; safe\";\n",
            "#[expect_local(deadlock)]\n",
            "expect [buggy] => violates done;\n",
            "pub fn kept_at_end() -> usize { 42 }\n",
        );
        let stripped = super::plain_native(text).unwrap();
        assert_eq!(stripped.len(), text.len());
        assert_eq!(stripped.lines().count(), text.lines().count());
        assert!(stripped.contains("use std::sync::Arc;"));
        assert!(stripped.contains("#[path = \"buckets.dg\"]\nmod buckets;"));
        assert!(stripped.contains("pub struct Helper<'a>"));
        assert!(stripped.contains("let _raw = r#\"lemma fake: true;\"#;"));
        assert!(stripped.contains("Self { label, sep: ';' }"));
        assert!(stripped.contains("shared lock: Mutex<u64> = 0;"));
        assert!(stripped.contains("proc Worker[w in 0..N]"));
        assert!(stripped.contains("pub fn kept_at_end() -> usize { 42 }"));
        for forbidden in [
            "model {",
            "model small",
            "spec Abstract",
            "monitor Watch",
            "refines Abstract",
            "lemma helper_lemma",
            "#[inductive]",
            "invariant [!buggy",
            "local_ok",
            "assumed_ok",
            "transition [!buggy]",
            "property done",
            "fair weak",
            "cover hit",
            "requires pre",
            "guarantees post",
            "binds \"foo::bar\"",
            "recovery {",
            "accept overflow",
            "#[expect_local",
            "expect [buggy]",
        ] {
            assert!(!stripped.contains(forbidden), "should have blanked `{forbidden}`:\n{stripped}");
        }
    }

    #[test]
    fn plain_native_returns_none_for_pure_rust_dg_file() {
        let pure = "pub const X: usize = { let model = 1; model };\npub fn f<'a>(s: &'a str) -> char { ';' }\n";
        assert_eq!(super::plain_native(pure), None);
    }

    #[test]
    fn plain_model_desugars_variant_gates_and_blanks_unsupported_items() {
        let text = concat!(
            "variant a;\n",
            "variant b;\n",
            "shared x: u8 = 0;\n",
            "shared lock: Mutex<u8> = 0;\n",
            "lemma l1: x <= 10;\n",
            "invariant [!a, b] bounded: x <= 10;\n",
            "invariant [!a] multi:\n",
            "    x <= 10 // trailing comment\n",
            ";\n",
            "transition [!a] mono: old.x <= x;\n",
            "invariant mutex_only: (*lock) <= 1;\n",
            "invariant mutex_expected: (*lock) <= 2;\n",
            "spec S {\n",
            "    var v: u8 = 0;\n",
            "    lemma sl: v <= 1;\n",
            "    cover sc: v == 1;\n",
            "    action step() { v = 1; }\n",
            "    invariant si: v <= 1;\n",
            "}\n",
            "accept overflow: \"ok\";\n",
            "cover c1: x == 1;\n",
            "expect [] => proved bounded;\n",
            "expect [a] => unproved bounded;\n",
            "expect [] spec S => pass;\n",
            "#[expect_local(deadlock)]\n",
            "expect [a] => violates mutex_expected;\n",
            "expect [] => pass;\n",
        );
        let model = super::plain_model(text).unwrap();
        assert_eq!(model.lines().count(), text.lines().count());
        assert!(!model.contains("lemma l1"));
        assert!(!model.contains("lemma sl"));
        assert!(!model.contains("cover sc"));
        assert!(!model.contains("cover c1"));
        assert!(!model.contains("accept overflow"));
        assert!(!model.contains("proved bounded"));
        assert!(!model.contains("unproved bounded"));
        assert!(!model.contains("spec S => pass"));
        assert!(!model.contains("mutex_only"));
        assert!(model.contains("invariant bounded: a || !b || (x <= 10);"));
        assert!(model.contains("invariant multi:\n    a || (x <= 10) // trailing comment\n;"));
        assert!(model.contains("transition mono: a || (old.x <= x);"));
        assert!(model.contains("invariant mutex_expected: (*lock) <= 2;"));
        assert!(model.contains("#[expect_local(deadlock)]\nexpect [a] => violates mutex_expected;"));
        assert!(model.contains("invariant si: v <= 1;"));
        assert!(model.contains("expect [] => pass;"));
    }
}
