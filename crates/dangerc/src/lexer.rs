use std::cell::Cell;

use crate::diag::{Error, Result};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Ident,
    Literal,
    Lifetime,
    Punct,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: Kind,
    pub text: String,
    pub line: u32,
}

impl Token {
    pub fn is(&self, text: &str) -> bool {
        self.text == text && self.kind != Kind::Literal
    }

    pub fn is_ident(&self) -> bool {
        self.kind == Kind::Ident
    }

    /// The names that it may read: its own, or those in a string, where `{x:>w$}` reads two variables.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        let text = if self.is_ident() || self.kind == Kind::Literal && self.text.contains('{') { self.text.as_str() } else { "" };
        text.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|name| !name.is_empty())
    }
}

const PUNCTS: &[&str] = &[
    "..=", "...", "<<=", ">>=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "..", "+=", "-=", "*=", "/=",
    "%=", "^=", "&=", "|=", "<<", ">>", "+", "-", "*", "/", "%", "^", "!", "&", "|", "=", "<", ">", "@", ".",
    ",", ";", ":", "#", "$", "?", "~", "(", ")", "[", "]", "{", "}",
];

pub fn lex(source: &str) -> Result<Vec<Token>> {
    let chars: Vec<char> = source.chars().collect();
    let mut tokens: Vec<Token> = Vec::new();
    let mut at = 0;
    let mut line = 1u32;
    let peek = |i: usize| chars.get(i).copied().unwrap_or('\0');
    while at < chars.len() {
        let c = chars[at];
        if c == '\n' {
            line += 1;
            at += 1;
            continue;
        }
        if c.is_whitespace() {
            at += 1;
            continue;
        }
        if c == '/' && peek(at + 1) == '/' {
            while at < chars.len() && chars[at] != '\n' {
                at += 1;
            }
            continue;
        }
        if c == '/' && peek(at + 1) == '*' {
            let mut depth = 0;
            while at < chars.len() {
                if chars[at] == '/' && peek(at + 1) == '*' {
                    depth += 1;
                    at += 2;
                } else if chars[at] == '*' && peek(at + 1) == '/' {
                    depth -= 1;
                    at += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    if chars[at] == '\n' {
                        line += 1;
                    }
                    at += 1;
                }
            }
            continue;
        }
        let start = at;
        let start_line = line;
        let kind;
        if c.is_ascii_digit() {
            let after_dot = tokens.last().is_some_and(|t| t.is("."));
            while at < chars.len() && (chars[at].is_ascii_alphanumeric() || chars[at] == '_') {
                at += 1;
            }
            if !after_dot && peek(at) == '.' && peek(at + 1).is_ascii_digit() {
                at += 1;
                while at < chars.len() && (chars[at].is_ascii_alphanumeric() || chars[at] == '_') {
                    at += 1;
                }
            }
            kind = Kind::Literal;
        } else if (c == 'r' && (peek(at + 1) == '"' || (peek(at + 1) == '#' && matches!(peek(at + 2), '"' | '#'))))
            || (c == 'b' && peek(at + 1) == 'r' && matches!(peek(at + 2), '"' | '#'))
        {
            at += if c == 'b' { 2 } else { 1 };
            let mut hashes = 0;
            while peek(at) == '#' {
                hashes += 1;
                at += 1;
            }
            at += 1;
            loop {
                if at >= chars.len() {
                    return Err(Error::at(start_line, "unterminated raw string"));
                }
                if chars[at] == '\n' {
                    line += 1;
                }
                if chars[at] == '"' && (0..hashes).all(|h| peek(at + 1 + h) == '#') {
                    at += 1 + hashes;
                    break;
                }
                at += 1;
            }
            kind = Kind::Literal;
        } else if c == '"' || (c == 'b' && peek(at + 1) == '"') {
            at += if c == 'b' { 2 } else { 1 };
            while at < chars.len() && chars[at] != '"' {
                if chars[at] == '\\' {
                    at += 1;
                }
                if chars[at] == '\n' {
                    line += 1;
                }
                at += 1;
            }
            if at >= chars.len() {
                return Err(Error::at(start_line, "unterminated string"));
            }
            at += 1;
            kind = Kind::Literal;
        } else if c == 'b' && peek(at + 1) == '\'' {
            // A byte literal, `b'_'` or `b'\n'`: one token, so it prints back without a space.
            at += 2;
            while at < chars.len() && chars[at] != '\'' {
                if chars[at] == '\\' {
                    at += 1;
                }
                at += 1;
            }
            if at >= chars.len() {
                return Err(Error::at(start_line, "unterminated byte literal"));
            }
            at += 1;
            kind = Kind::Literal;
        } else if c == '\'' {
            let is_char = peek(at + 1) == '\\' || peek(at + 2) == '\'';
            if is_char {
                at += 1;
                while at < chars.len() && chars[at] != '\'' {
                    if chars[at] == '\\' {
                        at += 1;
                    }
                    at += 1;
                }
                at += 1;
                kind = Kind::Literal;
            } else {
                at += 1;
                while at < chars.len() && (chars[at].is_alphanumeric() || chars[at] == '_') {
                    at += 1;
                }
                kind = Kind::Lifetime;
            }
        } else if c.is_alphabetic() || c == '_' {
            while at < chars.len() && (chars[at].is_alphanumeric() || chars[at] == '_') {
                at += 1;
            }
            kind = Kind::Ident;
        } else if !c.is_ascii() {
            at += 1;
            kind = Kind::Punct;
        } else {
            let rest: String = chars[at..(at + 3).min(chars.len())].iter().collect();
            let Some(punct) = PUNCTS.iter().find(|p| rest.starts_with(**p)) else {
                return Err(Error::at(line, format!("unexpected character `{c}`")));
            };
            at += punct.chars().count();
            kind = Kind::Punct;
        }
        tokens.push(Token { kind, text: chars[start..at].iter().collect(), line: start_line });
    }
    Ok(tokens)
}

thread_local! {
    static MARKED: Cell<bool> = const { Cell::new(false) };
}

/// Runs `generate` with every rendered token's source line marked by a comment, `/*dg:LINE*/`, so
/// that an error rustc finds in the result can name its line in the source.
pub fn with_line_marks<T>(generate: impl FnOnce() -> T) -> T {
    MARKED.set(true);
    let result = generate();
    MARKED.set(false);
    result
}

/// The marker of `line`, or nothing outside `with_line_marks`.
pub fn line_mark(line: u32) -> String {
    if MARKED.get() && line > 0 {
        format!("/*dg:{line}*/ ")
    } else {
        String::new()
    }
}

pub fn render(tokens: &[Token]) -> String {
    let marked = MARKED.get();
    let mut out = String::new();
    for (i, token) in tokens.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        if marked && (i == 0 || tokens[i - 1].line != token.line) {
            out.push_str(&line_mark(token.line));
        }
        out.push_str(&token.text);
    }
    out
}

/// Renders tokens the way a person would write them, for counterexample traces.
pub fn pretty(tokens: &[Token]) -> String {
    let mut out = String::new();
    for (i, token) in tokens.iter().enumerate() {
        if i > 0 {
            let previous = &tokens[i - 1];
            let tight_before = matches!(token.text.as_str(), "," | ";" | "." | ")" | "]" | "?" | "::")
                || (matches!(token.text.as_str(), "(" | "[") && (previous.is_ident() || previous.is(")") || previous.is("]") || previous.is("!")))
                || (token.is("!") && previous.is_ident() && tokens.get(i + 1).is_some_and(|t| t.is("(")));
            let tight_after = matches!(previous.text.as_str(), "(" | "[" | "." | "::") && previous.kind == Kind::Punct;
            if !tight_before && !tight_after {
                out.push(' ');
            }
        }
        out.push_str(&token.text);
    }
    out
}
