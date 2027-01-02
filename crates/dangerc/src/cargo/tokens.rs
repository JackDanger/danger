//! Rust's tokens, with their places in the text, enough to find attributes and macro calls and to
//! cut the text at them. Whitespace and plain comments are skipped; a doc comment is a token,
//! since it is an attribute.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Ident,
    Lifetime,
    Literal,
    /// An outer doc comment, `///` or `/** */`.
    OuterDoc,
    /// An inner doc comment, `//!` or `/*! */`.
    InnerDoc,
    Punct(u8),
    /// An opaque non-ASCII operator in a Rattle contract or ghost block.
    Symbol,
    Open(u8),
    Close(u8),
}

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub kind: Kind,
    pub start: usize,
    pub end: usize,
}

/// A file's tokens, and for each bracket the index of its partner.
pub struct Tokens<'a> {
    pub text: &'a str,
    pub list: Vec<Token>,
    pub partner: Vec<usize>,
}

impl<'a> Tokens<'a> {
    pub fn lex(text: &'a str) -> Result<Tokens<'a>, String> {
        Self::with_symbols(text, false)
    }

    /// Rattle mixes Rust syntax with AnTT operators (≡, ∀, →, …). Keep
    /// them separate from identifiers and brackets during source discovery.
    pub(crate) fn rattle(text: &'a str) -> Result<Tokens<'a>, String> {
        Self::with_symbols(text, true)
    }

    fn with_symbols(text: &'a str, rattle: bool) -> Result<Tokens<'a>, String> {
        let list = lex(text, rattle)?;
        let mut partner = vec![usize::MAX; list.len()];
        let mut open = Vec::new();
        for (index, token) in list.iter().enumerate() {
            match token.kind {
                Kind::Open(_) => open.push(index),
                Kind::Close(close) => {
                    let start = open.pop().ok_or_else(|| format!("an unmatched `{}` at byte {}", close as char, token.start))?;
                    partner[start] = index;
                    partner[index] = start;
                }
                _ => {}
            }
        }
        if let Some(&start) = open.last() {
            return Err(format!("an unclosed bracket at byte {}", list[start].start));
        }
        Ok(Tokens { text, list, partner })
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn kind(&self, index: usize) -> Option<Kind> {
        self.list.get(index).map(|token| token.kind)
    }

    pub fn spelling(&self, index: usize) -> &'a str {
        match self.list.get(index) {
            Some(token) => &self.text[token.start..token.end],
            None => "",
        }
    }

    pub fn is_ident(&self, index: usize, word: &str) -> bool {
        self.kind(index) == Some(Kind::Ident) && self.spelling(index) == word
    }

    pub fn is_punct(&self, index: usize, byte: u8) -> bool {
        self.kind(index) == Some(Kind::Punct(byte))
    }

    /// The text from the start of one token to the end of another.
    pub fn slice(&self, first: usize, last: usize) -> &'a str {
        &self.text[self.list[first].start..self.list[last].end]
    }

    /// Whether `index` starts `::`.
    pub fn is_path_separator(&self, index: usize) -> bool {
        self.is_punct(index, b':') && self.is_punct(index + 1, b':') && self.list[index].end == self.list[index + 1].start
    }

    /// The path that starts at `index`, as its segments, and the index after it. A leading `::`
    /// gives an empty first segment.
    pub fn path(&self, mut index: usize) -> Option<(Vec<&'a str>, usize)> {
        let mut segments = Vec::new();
        if self.is_path_separator(index) {
            segments.push("");
            index += 2;
        }
        loop {
            if self.kind(index) != Some(Kind::Ident) {
                return None;
            }
            segments.push(self.spelling(index).trim_start_matches("r#"));
            index += 1;
            if self.is_path_separator(index) && self.kind(index + 2) == Some(Kind::Ident) {
                index += 2;
            } else {
                return Some((segments, index));
            }
        }
    }
}

fn is_ident_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn is_ident_continue(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

struct Lexer<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Lexer<'a> {
    fn peek(&self, ahead: usize) -> Option<char> {
        self.text[self.at..].chars().nth(ahead)
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.text[self.at..].chars().next()?;
        self.at += c.len_utf8();
        Some(c)
    }

    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }

    fn error(&self, what: &str) -> String {
        let line = self.text[..self.at].matches('\n').count() + 1;
        format!("{what} on line {line}")
    }

    fn block_comment(&mut self) -> Result<(), String> {
        self.at += 2;
        let mut depth = 1;
        while depth > 0 {
            if self.rest().starts_with("/*") {
                self.at += 2;
                depth += 1;
            } else if self.rest().starts_with("*/") {
                self.at += 2;
                depth -= 1;
            } else if self.bump().is_none() {
                return Err(self.error("an unclosed block comment"));
            }
        }
        Ok(())
    }

    fn quoted(&mut self, quote: char) -> Result<(), String> {
        loop {
            match self.bump() {
                None => return Err(self.error("an unclosed literal")),
                Some('\\') => {
                    self.bump();
                }
                Some(c) if c == quote => return Ok(()),
                Some(_) => {}
            }
        }
    }

    fn raw_string(&mut self) -> Result<(), String> {
        let mut hashes = 0;
        while self.peek(0) == Some('#') {
            self.bump();
            hashes += 1;
        }
        if self.bump() != Some('"') {
            return Err(self.error("a malformed raw string"));
        }
        let close = format!("\"{}", "#".repeat(hashes));
        match self.rest().find(&close) {
            Some(offset) => {
                self.at += offset + close.len();
                Ok(())
            }
            None => Err(self.error("an unclosed raw string")),
        }
    }

    fn suffix(&mut self) {
        while self.peek(0).is_some_and(is_ident_continue) {
            self.bump();
        }
    }
}

pub(crate) fn is_shebang(body: &str) -> bool {
    let Some(mut rest) = body.strip_prefix("#!") else {
        return false;
    };
    loop {
        rest = rest.trim_start();
        if let Some(after) = rest.strip_prefix("//") {
            rest = after.find('\n').map_or("", |i| &after[i + 1..]);
        } else if let Some(mut after) = rest.strip_prefix("/*") {
            let mut depth = 1usize;
            while !after.is_empty() && depth > 0 {
                if let Some(s) = after.strip_prefix("/*") {
                    depth += 1;
                    after = s;
                } else if let Some(s) = after.strip_prefix("*/") {
                    depth -= 1;
                    after = s;
                } else {
                    let ch = after.chars().next().unwrap();
                    after = &after[ch.len_utf8()..];
                }
            }
            if depth > 0 {
                return false;
            }
            rest = after;
        } else {
            return !rest.starts_with('[');
        }
    }
}

fn lex(text: &str, rattle: bool) -> Result<Vec<Token>, String> {
    let at = if text.starts_with('\u{FEFF}') { '\u{FEFF}'.len_utf8() } else { 0 };
    let mut lexer = Lexer { text, at };
    let mut list = Vec::new();
    if is_shebang(lexer.rest()) {
        lexer.at += lexer.rest().find('\n').unwrap_or(lexer.rest().len());
    }
    while let Some(c) = lexer.peek(0) {
        let start = lexer.at;
        let kind = if c.is_whitespace() {
            lexer.bump();
            continue;
        } else if lexer.rest().starts_with("//") {
            let rest = lexer.rest();
            let kind = if rest.starts_with("///") && !rest.starts_with("////") {
                Some(Kind::OuterDoc)
            } else if rest.starts_with("//!") {
                Some(Kind::InnerDoc)
            } else {
                None
            };
            lexer.at += rest.find('\n').unwrap_or(rest.len());
            match kind {
                Some(kind) => kind,
                None => continue,
            }
        } else if lexer.rest().starts_with("/*") {
            let rest = lexer.rest();
            let kind = if rest.starts_with("/**") && !rest.starts_with("/***") && !rest.starts_with("/**/") {
                Some(Kind::OuterDoc)
            } else if rest.starts_with("/*!") {
                Some(Kind::InnerDoc)
            } else {
                None
            };
            lexer.block_comment()?;
            match kind {
                Some(kind) => kind,
                None => continue,
            }
        } else if is_ident_start(c) {
            let rest = lexer.rest();
            let prefix_length = ["br", "cr", "r", "b", "c"].iter().find(|prefix| rest.starts_with(**prefix)).map_or(0, |prefix| prefix.len());
            let after = rest[prefix_length..].chars().next();
            if prefix_length > 0 && rest[..prefix_length].ends_with('r') && (after == Some('"') || (after == Some('#') && rest[prefix_length..].trim_start_matches('#').starts_with('"'))) {
                lexer.at += prefix_length;
                lexer.raw_string()?;
                lexer.suffix();
                Kind::Literal
            } else if prefix_length > 0 && !rest[..prefix_length].ends_with('r') && after == Some('"') {
                lexer.at += prefix_length + 1;
                lexer.quoted('"')?;
                lexer.suffix();
                Kind::Literal
            } else if rest.starts_with("b'") {
                lexer.at += 2;
                lexer.quoted('\'')?;
                Kind::Literal
            } else {
                if rest.starts_with("r#") {
                    lexer.at += 2;
                }
                lexer.bump();
                lexer.suffix();
                Kind::Ident
            }
        } else if c.is_ascii_digit() {
            lexer.bump();
            loop {
                match lexer.peek(0) {
                    Some(d) if is_ident_continue(d) => {
                        let is_exponent = matches!(d, 'e' | 'E') && matches!(lexer.peek(1), Some('+' | '-')) && !lexer.text[start..lexer.at].starts_with("0x");
                        lexer.bump();
                        if is_exponent {
                            lexer.bump();
                        }
                    }
                    Some('.') if lexer.peek(1).is_some_and(|d| d.is_ascii_digit()) => {
                        lexer.bump();
                    }
                    Some('.') if !lexer.peek(1).is_some_and(|d| d == '.' || is_ident_start(d)) && !lexer.text[start..lexer.at].contains('.') => {
                        lexer.bump();
                    }
                    _ => break,
                }
            }
            Kind::Literal
        } else if c == '"' {
            lexer.bump();
            lexer.quoted('"')?;
            lexer.suffix();
            Kind::Literal
        } else if c == '\'' {
            let is_char = matches!((lexer.peek(1), lexer.peek(2)), (Some('\\'), _) | (Some(_), Some('\'')));
            lexer.bump();
            if is_char {
                lexer.quoted('\'')?;
                Kind::Literal
            } else {
                if lexer.rest().starts_with("r#") {
                    lexer.at += 2;
                }
                lexer.suffix();
                Kind::Lifetime
            }
        } else {
            lexer.bump();
            match c {
                '(' | '[' | '{' => Kind::Open(c as u8),
                ')' => Kind::Close(b'('),
                ']' => Kind::Close(b'['),
                '}' => Kind::Close(b'{'),
                c if c.is_ascii_punctuation() => Kind::Punct(c as u8),
                c if rattle && !c.is_ascii() => Kind::Symbol,
                _ => return Err(lexer.error(&format!("an unexpected character `{c}`"))),
            }
        };
        list.push(Token { kind, start, end: lexer.at });
    }
    Ok(list)
}

#[cfg(test)]
mod tests {
    use super::{Kind, Tokens};

    fn kinds(text: &str) -> Vec<(Kind, String)> {
        let tokens = Tokens::lex(text).unwrap();
        (0..tokens.len()).map(|index| (tokens.kind(index).unwrap(), tokens.spelling(index).to_string())).collect()
    }

    #[test]
    fn reads_literals_lifetimes_and_comments() {
        let found = kinds("/// doc\nfn f<'a>(x: &'a str) -> char { /* a /* nested */ b */ let _ = r#\"q\"#; 'x' }");
        assert_eq!(found[0], (Kind::OuterDoc, "/// doc".to_string()));
        assert!(found.contains(&(Kind::Lifetime, "'a".to_string())));
        assert!(found.contains(&(Kind::Literal, "r#\"q\"#".to_string())));
        assert!(found.contains(&(Kind::Literal, "'x'".to_string())));
        assert!(!found.iter().any(|(_, text)| text.contains("nested")));
    }

    #[test]
    fn reads_numbers_and_ranges() {
        let found = kinds("0..1.5e-3 + 2.0f32 + x.0.1 + b'\\n' + br\"z\"");
        assert_eq!(found[0], (Kind::Literal, "0".to_string()));
        assert_eq!(found[1], (Kind::Punct(b'.'), ".".to_string()));
        assert_eq!(found[3], (Kind::Literal, "1.5e-3".to_string()));
        assert!(found.contains(&(Kind::Literal, "2.0f32".to_string())));
        assert!(found.contains(&(Kind::Literal, "b'\\n'".to_string())));
        assert!(found.contains(&(Kind::Literal, "br\"z\"".to_string())));
    }

    #[test]
    fn pairs_brackets_and_reads_paths() {
        let tokens = Tokens::lex("::a::b!(c [d])").unwrap();
        assert_eq!(tokens.partner[7], 12);
        assert_eq!(tokens.partner[9], 11);
        let (segments, after) = tokens.path(0).unwrap();
        assert_eq!(segments, vec!["", "a", "b"]);
        assert!(tokens.is_punct(after, b'!'));
    }
}
