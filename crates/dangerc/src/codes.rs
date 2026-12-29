//! Named codes: `codes NAME: TYPE { A = 0, B = 1, .. }`, a family of integer constants whose values
//! are unique and fit their type.
//!
//! A status, an operation or a kind of record is a small integer in a word. Written as loose
//! constants, two of them can get the same value (`BAD_PAGE_WORD = 10` beside another 10) and
//! nothing says so. A `codes` declaration refuses a repeated value, a repeated name and a value
//! that does not fit, and stands for plain Rust:
//!
//! ```text
//! codes Rs: u64 { OK = 0, NONODE = 1, BADVERSION = 2, ERR = 6 }
//! // pub const RS_OK: u64 = 0; .. pub const RS_ERR: u64 = 6;
//! // pub fn rs_known(c: u64) -> bool { c == 0 || c == 1 || c == 2 || c == 6 }
//! ```
//!
//! A record field `status: u3 of Rs` holds one of them: every code must fit its bits, and `pack`
//! and `set_status` refuse a value that is no code. `danger emit --records` and `--abi` also write
//! `rs_name(c)`, the name of each code, for logs and errors outside Danger.

use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};
use crate::records::snake;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Codes {
    pub name: String,
    /// `u8`, `u16`, `u32` or `u64`.
    pub ty: String,
    pub entries: Vec<(String, u64)>,
    pub line: u32,
}

impl Codes {
    pub fn prefix(&self) -> String {
        snake(&self.name)
    }

    pub fn max(&self) -> u64 {
        self.entries.iter().map(|(_, v)| *v).max().unwrap_or(0)
    }

    /// The condition that `v` is one of the codes, as Rust or C++.
    pub fn known_expr(&self, v: &str) -> String {
        self.entries.iter().map(|(_, c)| format!("{v} == {c}")).collect::<Vec<_>>().join(" || ")
    }

    /// The Rust items that the declaration stands for in the program.
    pub fn rust_items(&self) -> String {
        let (p, ty) = (self.prefix(), self.ty.as_str());
        let upper = p.to_uppercase();
        let mut out = String::new();
        for (n, v) in &self.entries {
            out.push_str(&format!("pub const {upper}_{n}: {ty} = {v};\n"));
        }
        out.push_str(&format!("pub fn {p}_known(c: {ty}) -> bool {{ {} }}\n", self.known_expr("c")));
        out
    }

    /// `NAME_name(c)`, for the files outside Danger.
    pub fn rust_name_fn(&self) -> String {
        let arms: String = self.entries.iter().map(|(n, v)| format!("{v} => \"{n}\", ")).collect();
        format!("pub fn {}_name(c: {}) -> &'static str {{ match c {{ {arms}_ => \"?\" }} }}\n", self.prefix(), self.ty)
    }

    pub fn cpp(&self) -> String {
        let (p, upper) = (self.prefix(), self.prefix().to_uppercase());
        let ty = format!("uint{}_t", width_of(&self.ty).unwrap_or(64));
        let mut out = format!("// codes {}: {}\n", self.name, self.ty);
        for (n, v) in &self.entries {
            out.push_str(&format!("constexpr {ty} {upper}_{n} = UINT64_C({v});\n"));
        }
        out.push_str(&format!("[[nodiscard]] constexpr bool {p}_known(uint64_t c) {{ return {}; }}\n", self.known_expr("c")));
        let arms: String = self.entries.iter().map(|(n, v)| format!("case {v}: return \"{n}\"; ")).collect();
        out.push_str(&format!("[[nodiscard]] constexpr const char * {p}_name(uint64_t c) {{ switch (c) {{ {arms}default: return \"?\"; }} }}\n\n"));
        out
    }
}

fn width_of(ty: &str) -> Option<u32> {
    match ty {
        "u8" => Some(8),
        "u16" => Some(16),
        "u32" => Some(32),
        "u64" => Some(64),
        _ => None,
    }
}

/// Puts the Rust items of each `codes` in its place, and returns the declarations.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Codes>)> {
    if !tokens.iter().any(|t| t.is("codes")) {
        return Ok((tokens, Vec::new()));
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut found: Vec<Codes> = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let starts = depth == 0 && t.is("codes") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|n| n.is(":"));
        if !starts {
            match t.text.as_str() {
                "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
                "}" | ")" | "]" if t.kind == Kind::Punct => depth -= 1,
                _ => {}
            }
            out.push(t.clone());
            i += 1;
            continue;
        }
        if out.last().is_some_and(|p: &Token| p.is("pub")) {
            out.pop();
        }
        let (codes, next) = parse(&tokens, i)?;
        if let Some(other) = found.iter().find(|c| c.prefix() == codes.prefix()) {
            return Err(Error::at(codes.line, format!("a second `codes {}`: line {} declares `{}` already", codes.name, other.line, other.name)));
        }
        out.extend(crate::lexer::lex(&codes.rust_items())?.into_iter().map(|mut t| {
            t.line = codes.line;
            t
        }));
        found.push(codes);
        i = next;
    }
    Ok((out, found))
}

fn parse(tokens: &[Token], start: usize) -> Result<(Codes, usize)> {
    let line = tokens[start].line;
    let name = tokens[start + 1].text.clone();
    let ty = tokens.get(start + 3).map(|t| t.text.clone()).unwrap_or_default();
    let Some(width) = width_of(&ty) else {
        return Err(Error::at(line, format!("`codes {name}: {ty}`: codes are u8, u16, u32 or u64")));
    };
    if !tokens.get(start + 4).is_some_and(|t| t.is("{")) {
        return Err(Error::at(line, format!("`codes {name}: {ty}` needs its codes in braces: {{ OK = 0, ERR = 1 }}")));
    }
    let mut at = start + 5;
    let mut entries: Vec<(String, u64)> = Vec::new();
    let mut lines: Vec<u32> = Vec::new();
    loop {
        let t = tokens.get(at).ok_or_else(|| Error::at(line, format!("`codes {name}` is not closed with `}}`")))?;
        if t.is("}") {
            at += 1;
            break;
        }
        let (n, eq, v) = (t, tokens.get(at + 1), tokens.get(at + 2));
        let value = v.filter(|v| v.kind == Kind::Literal).and_then(|v| crate::lint::int_value(&v.text));
        let (true, Some(true), Some(value)) = (n.is_ident(), eq.map(|e| e.is("=")), value) else {
            return Err(Error::at(t.line, format!("`codes {name}`: write each code as `NAME = 7`")));
        };
        if width < 64 && value >> width != 0 {
            return Err(Error::at(t.line, format!("`{name}.{}` = {value} does not fit in a {ty}", n.text)));
        }
        if let Some(k) = entries.iter().position(|(other, _)| *other == n.text) {
            return Err(Error::at(t.line, format!("`codes {name}` names `{}` twice (line {})", n.text, lines[k])));
        }
        if let Some(k) = entries.iter().position(|(_, c)| *c == value) {
            return Err(Error::at(t.line, format!("`{name}.{}` and `{name}.{}` are both {value}: each code of a `codes` is its own value", n.text, entries[k].0)));
        }
        entries.push((n.text.clone(), value));
        lines.push(t.line);
        at += 3;
        match tokens.get(at) {
            Some(t) if t.is(",") => at += 1,
            Some(t) if t.is("}") => {}
            Some(t) => return Err(Error::at(t.line, format!("`codes {name}`: expected `,` or `}}`, found `{}`", t.text))),
            None => return Err(Error::at(line, format!("`codes {name}` is not closed with `}}`"))),
        }
    }
    if entries.is_empty() {
        return Err(Error::at(line, format!("`codes {name}` has no codes")));
    }
    Ok((Codes { name, ty, entries, line }, at))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(s: &str) -> Result<(Vec<Token>, Vec<Codes>)> {
        expand(crate::lexer::lex(s).unwrap())
    }

    #[test]
    fn codes_are_constants_and_a_test_of_membership() {
        let (tokens, found) = read("codes Rs: u64 { OK = 0, NONODE = 1, ERR = 6 }\nconst A: u64 = 1;").unwrap();
        let text = crate::lexer::render(&tokens);
        assert!(text.contains("pub const RS_ERR : u64 = 6"), "{text}");
        assert!(text.contains("pub fn rs_known"), "{text}");
        assert_eq!(found[0].max(), 6);
    }

    #[test]
    fn a_repeated_value_a_repeated_name_or_a_wide_value_is_refused() {
        let e = read("codes Bad: u64 { PAGE_WORD = 10, READ = 12, LIST = 10 }").unwrap_err();
        assert!(e.message.contains("`Bad.LIST` and `Bad.PAGE_WORD` are both 10"), "{}", e.message);
        assert!(read("codes Bad: u64 { A = 1, A = 2 }").unwrap_err().message.contains("names `A` twice"));
        assert!(read("codes Op: u8 { BIG = 256 }").unwrap_err().message.contains("does not fit in a u8"));
    }
}
