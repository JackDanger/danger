// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The S-expression stream the Agda side (agda/Agda2Antt.agda) prints: atoms, strings in
//! Agda's primShowString escaping, bracketed names ["Q.name" m i], and lists.

use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Sexp {
    Atom(String),
    Str(String),
    /// A qualified Agda name with its internal identity (index, module hash): distinct
    /// definitions can share a printed name (every pattern lambda of a module prints as
    /// M..extendedlambda0), the pair never does.
    Name(String, u64, u64),
    List(Vec<Sexp>),
}

#[derive(Debug)]
pub struct ParseError {
    pub offset: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "s-expression parse error at byte {}: {}",
            self.offset, self.message
        )
    }
}

impl std::error::Error for ParseError {}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
}

impl Parser<'_> {
    fn err(&self, message: impl Into<String>) -> ParseError {
        ParseError {
            offset: self.pos,
            message: message.into(),
        }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn skip_ws(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.pos += c.len_utf8();
            } else {
                break;
            }
        }
    }

    fn string(&mut self) -> Result<String, ParseError> {
        // pos is at the opening quote; Agda's show escapes like Haskell's: \" \\ \n \t, decimal
        // \NNN (possibly followed by \& to terminate), and \& as an empty separator.
        self.pos += 1;
        let mut out = String::new();
        loop {
            let c = self.peek().ok_or_else(|| self.err("unterminated string"))?;
            self.pos += c.len_utf8();
            match c {
                '"' => return Ok(out),
                '\\' => {
                    let e = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
                    if e.is_ascii_digit() {
                        let start = self.pos;
                        while self.peek().is_some_and(|d| d.is_ascii_digit()) {
                            self.pos += 1;
                        }
                        let n: u32 = self.src[start..self.pos]
                            .parse()
                            .map_err(|_| self.err("bad numeric escape"))?;
                        out.push(char::from_u32(n).ok_or_else(|| self.err("bad code point"))?);
                    } else {
                        self.pos += e.len_utf8();
                        match e {
                            'n' => out.push('\n'),
                            't' => out.push('\t'),
                            'r' => out.push('\r'),
                            '\\' => out.push('\\'),
                            '"' => out.push('"'),
                            '\'' => out.push('\''),
                            '&' => {}
                            // Haskell's mnemonic escapes (\DEL, \NUL, ...) do not occur in names
                            // or in the library's string literals; refuse rather than guess.
                            other => return Err(self.err(format!("unsupported escape \\{other}"))),
                        }
                    }
                }
                c => out.push(c),
            }
        }
    }

    fn atom(&mut self) -> String {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_whitespace() || matches!(c, '(' | ')' | '[' | ']' | '"') {
                break;
            }
            self.pos += c.len_utf8();
        }
        self.src[start..self.pos].to_string()
    }

    fn number(&mut self) -> Result<u64, ParseError> {
        let a = self.atom();
        a.parse()
            .map_err(|_| self.err(format!("expected a number, found {a:?}")))
    }

    fn sexp(&mut self) -> Result<Sexp, ParseError> {
        self.skip_ws();
        match self.peek() {
            None => Err(self.err("unexpected end of input")),
            Some('(') => {
                self.pos += 1;
                let mut items = Vec::new();
                loop {
                    self.skip_ws();
                    match self.peek() {
                        Some(')') => {
                            self.pos += 1;
                            return Ok(Sexp::List(items));
                        }
                        None => return Err(self.err("unterminated list")),
                        _ => items.push(self.sexp()?),
                    }
                }
            }
            Some('[') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() != Some('"') {
                    return Err(self.err("expected a quoted name after ["));
                }
                let name = self.string()?;
                self.skip_ws();
                let i = self.number()?;
                self.skip_ws();
                let m = self.number()?;
                self.skip_ws();
                if self.peek() != Some(']') {
                    return Err(self.err("expected ] closing a name"));
                }
                self.pos += 1;
                Ok(Sexp::Name(name, i, m))
            }
            Some('"') => Ok(Sexp::Str(self.string()?)),
            Some(')') | Some(']') => Err(self.err("unexpected closing bracket")),
            Some(_) => Ok(Sexp::Atom(self.atom())),
        }
    }
}

/// Parse one S-expression occupying the whole of 'src' (trailing whitespace allowed).
pub fn parse(src: &str) -> Result<Sexp, ParseError> {
    let mut p = Parser { src, pos: 0 };
    let s = p.sexp()?;
    p.skip_ws();
    if p.pos != src.len() {
        return Err(p.err("trailing input after the expression"));
    }
    Ok(s)
}

impl Sexp {
    pub fn as_list(&self) -> Option<&[Sexp]> {
        match self {
            Sexp::List(items) => Some(items),
            _ => None,
        }
    }

    pub fn as_atom(&self) -> Option<&str> {
        match self {
            Sexp::Atom(a) => Some(a),
            _ => None,
        }
    }

    /// The head atom of a list, '(tag ...)'.
    pub fn tag(&self) -> Option<&str> {
        self.as_list()?.first()?.as_atom()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_names_strings_and_lists() {
        let s =
            parse(r#"(def ["M..extendedlambda0" 12 345] (arg hrw (var 0)) "a\"b\955")"#).unwrap();
        let items = s.as_list().unwrap();
        assert_eq!(s.tag(), Some("def"));
        assert_eq!(items[1], Sexp::Name("M..extendedlambda0".into(), 12, 345));
        assert_eq!(items[3], Sexp::Str("a\"bλ".into()));
    }

    #[test]
    fn rejects_trailing_input() {
        assert!(parse("(a) b").is_err());
    }
}
