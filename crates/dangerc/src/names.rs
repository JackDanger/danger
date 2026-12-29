//! Named string tables: `names NAME: TYPE as PREFIX { parts, blocks, "replica ids" as REPLICA_IDS }`.
//!
//! A table is an order of names, such as the containers of a codec, that the program indexes by
//! constant and the code outside Danger reads by string. Written by hand, the constants live in
//! the program and the strings in a script beside it, and nothing keeps the two in one order. A
//! `names` declaration stands for the constants, `PREFIX_PARTS = 0`, .. and `PREFIX_COUNT`, and
//! `danger emit --abi` writes the strings beside them in the same order:
//!
//! ```text
//! names table_containers: u64 as CONT { parts, blocks }
//! // pub const CONT_PARTS: u64 = 0; pub const CONT_BLOCKS: u64 = 1; pub const CONT_COUNT: u64 = 2;
//! // C++: inline constexpr std::array<std::string_view, 2> table_containers = {"parts", "blocks"};
//! ```
//!
//! Without `as PREFIX` the prefix is the table's name in upper case.

use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Names {
    pub name: String,
    /// `u8`, `u16`, `u32`, `u64` or `usize`.
    pub ty: String,
    pub prefix: String,
    /// Each entry: its string as a literal (quotes and escapes as written), and its constant's suffix.
    pub entries: Vec<(String, String)>,
    pub line: u32,
}

impl Names {
    /// The constants the table stands for in the program.
    pub fn rust_items(&self) -> String {
        let mut out = String::new();
        for (k, (_, suffix)) in self.entries.iter().enumerate() {
            out.push_str(&format!("pub const {}_{suffix}: {} = {k};\n", self.prefix, self.ty));
        }
        out.push_str(&format!("pub const {}_COUNT: {} = {};\n", self.prefix, self.ty, self.entries.len()));
        out
    }

    /// The strings, in order, as literals.
    pub fn literals(&self) -> String {
        self.entries.iter().map(|(s, _)| s.as_str()).collect::<Vec<_>>().join(", ")
    }
}

pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Names>)> {
    if !tokens.iter().any(|t| t.is("names")) {
        return Ok((tokens, Vec::new()));
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut found: Vec<Names> = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let starts = depth == 0 && t.is("names") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|n| n.is(":"));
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
        let (names, next) = parse(&tokens, i)?;
        if let Some(other) = found.iter().find(|n| n.prefix == names.prefix || n.name == names.name) {
            return Err(Error::at(names.line, format!("a second table `{}` or prefix `{}`: line {} declares `{}` already", names.name, names.prefix, other.line, other.name)));
        }
        out.extend(crate::lexer::lex(&names.rust_items())?.into_iter().map(|mut t| {
            t.line = names.line;
            t
        }));
        found.push(names);
        i = next;
    }
    Ok((out, found))
}

fn parse(tokens: &[Token], start: usize) -> Result<(Names, usize)> {
    let line = tokens[start].line;
    let name = tokens[start + 1].text.clone();
    let ty = tokens.get(start + 3).map(|t| t.text.clone()).unwrap_or_default();
    if !["u8", "u16", "u32", "u64", "usize"].contains(&ty.as_str()) {
        return Err(Error::at(line, format!("`names {name}: {ty}`: the indices of a table are u8, u16, u32, u64 or usize")));
    }
    let mut at = start + 4;
    let mut prefix = name.to_uppercase();
    if tokens.get(at).is_some_and(|t| t.is("as")) {
        prefix = tokens
            .get(at + 1)
            .filter(|t| t.is_ident())
            .ok_or_else(|| Error::at(line, format!("`names {name}: {ty} as PREFIX`: the prefix is a name")))?
            .text
            .to_uppercase();
        at += 2;
    }
    if !tokens.get(at).is_some_and(|t| t.is("{")) {
        return Err(Error::at(line, format!("`names {name}: {ty}` needs its names in braces: {{ parts, blocks }}")));
    }
    at += 1;
    let mut entries: Vec<(String, String)> = Vec::new();
    loop {
        let t = tokens.get(at).ok_or_else(|| Error::at(line, format!("`names {name}` is not closed with `}}`")))?;
        if t.is("}") {
            at += 1;
            break;
        }
        let entry = if t.kind == Kind::Literal && t.text.starts_with('"') {
            let suffix = match (tokens.get(at + 1), tokens.get(at + 2)) {
                (Some(a), Some(s)) if a.is("as") && s.is_ident() => s.text.clone(),
                _ => return Err(Error::at(t.line, format!("`names {name}`: a string names its constant, `{} as NAME`", t.text))),
            };
            at += 3;
            (t.text.clone(), suffix.to_uppercase())
        } else if t.is_ident() {
            at += 1;
            (format!("\"{}\"", t.text), t.text.to_uppercase())
        } else {
            return Err(Error::at(t.line, format!("`names {name}`: write each entry as a name, or as `\"text\" as NAME`")));
        };
        if entry.1 == "COUNT" {
            return Err(Error::at(t.line, format!("`names {name}`: `{prefix}_COUNT` is the number of names, not one of them")));
        }
        if let Some((other, _)) = entries.iter().find(|(s, x)| *s == entry.0 || *x == entry.1) {
            return Err(Error::at(t.line, format!("`names {name}` has {} twice (beside {other})", entry.0)));
        }
        entries.push(entry);
        match tokens.get(at) {
            Some(t) if t.is(",") => at += 1,
            Some(t) if t.is("}") => {}
            Some(t) => return Err(Error::at(t.line, format!("`names {name}`: expected `,` or `}}`, found `{}`", t.text))),
            None => return Err(Error::at(line, format!("`names {name}` is not closed with `}}`"))),
        }
    }
    if entries.is_empty() {
        return Err(Error::at(line, format!("`names {name}` has no names")));
    }
    let max_count: u64 = match ty.as_str() {
        "u8" => u8::MAX as u64,
        "u16" => u16::MAX as u64,
        "u32" => u32::MAX as u64,
        _ => u64::MAX,
    };
    if (entries.len() as u64) > max_count {
        return Err(Error::at(line, format!("`names {name}: {ty}` has {} entries, so `{prefix}_COUNT` does not fit in {ty}", entries.len())));
    }
    Ok((Names { name, ty, prefix, entries, line }, at))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(s: &str) -> Result<(Vec<Token>, Vec<Names>)> {
        expand(crate::lexer::lex(s).unwrap())
    }

    #[test]
    fn a_table_stands_for_its_indices_and_count() {
        let (tokens, tables) = read("names table_containers: u64 as CONT { parts, \"replica ids\" as REPLICA_IDS }\nfn f() {}").unwrap();
        let text = crate::lexer::render(&tokens);
        assert!(text.contains("pub const CONT_PARTS : u64 = 0 ;") && text.contains("pub const CONT_REPLICA_IDS : u64 = 1 ;") && text.contains("pub const CONT_COUNT : u64 = 2 ;"), "{text}");
        assert_eq!(tables[0].literals(), "\"parts\", \"replica ids\"");
    }

    #[test]
    fn a_repeated_name_or_count_is_refused() {
        assert!(read("names t: u64 { a, b, a }").is_err());
        assert!(read("names t: u64 { a, count }").is_err());
        assert!(read("names t: i64 { a }").is_err());
        assert!(read("names t: u64 { \"x\" }").is_err());
    }
}
