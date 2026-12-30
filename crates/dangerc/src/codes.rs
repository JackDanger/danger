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

fn match_close(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate().skip(open) {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(i);
                    }
                }
                _ => {}
            }
        }
    }
    None
}

fn match_arms(tokens: &[Token]) -> Vec<&[Token]> {
    let mut arms = Vec::new();
    let (mut start, mut depth, mut saw_arrow) = (0usize, 0i32, false);
    for (i, t) in tokens.iter().enumerate() {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => {
                    depth -= 1;
                    if depth == 0 && saw_arrow && t.text == "}" {
                        let next_comma = tokens.get(i + 1).is_some_and(|n| n.is(","));
                        if !next_comma {
                            arms.push(&tokens[start..=i]);
                            start = i + 1;
                            saw_arrow = false;
                        }
                    }
                }
                "=>" if depth == 0 => saw_arrow = true,
                "," if depth == 0 && saw_arrow => {
                    arms.push(&tokens[start..i]);
                    start = i + 1;
                    saw_arrow = false;
                }
                _ => {}
            }
        }
    }
    if start < tokens.len() && tokens[start..].iter().any(|t| !t.is(",")) {
        arms.push(&tokens[start..]);
    }
    arms
}

/// Checks every `match` over a `codes`-typed record field (or a local bound directly from its
/// getter) for exhaustiveness against the declared `codes` family. A match missing codes is
/// refused; a complete match without `_` gets `, _ => unreachable!(..)` injected so `rustc`
/// accepts it cleanly.
pub fn check_matches(tokens: Vec<Token>, codes: &[Codes], records: &[crate::records::Record]) -> Result<Vec<Token>> {
    if codes.is_empty() || records.is_empty() || !tokens.iter().any(|t| t.is("match")) {
        return Ok(tokens);
    }
    let mut getters: std::collections::BTreeMap<String, &Codes> = std::collections::BTreeMap::new();
    for r in records {
        let p = r.prefix();
        for f in &r.fields {
            if let Some((cname, _)) = &f.codes {
                if let Some(fam) = codes.iter().find(|c| c.name == *cname) {
                    getters.insert(format!("{p}_{}", f.name), fam);
                }
            }
        }
    }
    if getters.is_empty() {
        return Ok(tokens);
    }
    let mut scopes: Vec<std::collections::BTreeMap<String, &Codes>> = vec![std::collections::BTreeMap::new()];
    fn lookup_var<'a>(scopes: &[std::collections::BTreeMap<String, &'a Codes>], name: &str) -> Option<&'a Codes> {
        scopes.iter().rev().find_map(|s| s.get(name).copied())
    }
    let mut injections: Vec<(usize, u32, String, bool)> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.is("{") {
            scopes.push(std::collections::BTreeMap::new());
            i += 1;
            continue;
        }
        if t.is("}") {
            if scopes.len() > 1 {
                scopes.pop();
            }
            i += 1;
            continue;
        }
        if t.is("let") {
            let mut k = i + 1;
            if tokens.get(k).is_some_and(|x| x.is("mut")) {
                k += 1;
            }
            if let Some(var) = tokens.get(k).filter(|x| x.is_ident()) {
                let mut eq = k + 1;
                if tokens.get(eq).is_some_and(|x| x.is(":")) {
                    let mut d = 0i32;
                    while eq < tokens.len() {
                        if tokens[eq].is("<") || tokens[eq].is("(") || tokens[eq].is("[") {
                            d += 1;
                        } else if tokens[eq].is(">") || tokens[eq].is(")") || tokens[eq].is("]") {
                            d -= 1;
                        } else if d == 0 && (tokens[eq].is("=") || tokens[eq].is(";")) {
                            break;
                        }
                        eq += 1;
                    }
                }
                if tokens.get(eq).is_some_and(|x| x.is("=")) {
                    let fam = tokens.get(eq + 1).filter(|x| x.is_ident()).and_then(|x| {
                        if tokens.get(eq + 2).is_some_and(|p| p.is("(")) {
                            getters.get(&x.text).copied()
                        } else {
                            None
                        }
                    });
                    let top = scopes.last_mut().unwrap();
                    match fam {
                        Some(f) => { top.insert(var.text.clone(), f); }
                        None => { top.remove(&var.text); }
                    }
                }
            }
        }
        if t.is("match") {
            let match_line = t.line;
            if let Some(open) = (i + 1..tokens.len()).find(|&k| tokens[k].is("{")) {
                let scrut = &tokens[i + 1..open];
                let fam = match scrut {
                    [name] if name.is_ident() => lookup_var(&scopes, &name.text),
                    [fn_name, lp, .., rp] if fn_name.is_ident() && lp.is("(") && rp.is(")") && match_close(scrut, 1) == Some(scrut.len() - 1) => {
                        getters.get(&fn_name.text).copied()
                    }
                    _ => None,
                };
                if let Some(fam) = fam {
                    if let Some(close) = match_close(&tokens, open) {
                        let upper = fam.prefix().to_uppercase();
                        let const_map: std::collections::BTreeMap<String, &str> = fam
                            .entries
                            .iter()
                            .map(|(n, _)| (format!("{upper}_{n}"), n.as_str()))
                            .collect();
                        let val_map: std::collections::BTreeMap<u64, &str> = fam
                            .entries
                            .iter()
                            .map(|(n, v)| (*v, n.as_str()))
                            .collect();
                        let inner = &tokens[open + 1..close];
                        let mut covered: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
                        let mut has_wildcard = false;
                        for arm in match_arms(inner) {
                            let mut d = 0i32;
                            let Some(arrow) = arm.iter().position(|tok| {
                                if tok.kind == Kind::Punct {
                                    match tok.text.as_str() {
                                        "{" | "(" | "[" => d += 1,
                                        "}" | ")" | "]" => d -= 1,
                                        "=>" if d == 0 => return true,
                                        _ => {}
                                    }
                                }
                                false
                            }) else {
                                continue;
                            };
                            let pat = &arm[..arrow];
                            if pat.iter().any(|tok| tok.is("if")) {
                                continue;
                            }
                            for alt in crate::sugar::split_top(pat, "|") {
                                match alt.as_slice() {
                                    [x] if x.is("_") => has_wildcard = true,
                                    [x] if x.is_ident() => {
                                        if let Some(&entry) = const_map.get(&x.text) {
                                            covered.insert(entry);
                                        } else {
                                            has_wildcard = true;
                                        }
                                    }
                                    [x] if x.kind == Kind::Literal => {
                                        if let Some(v) = crate::lint::int_value(&x.text) {
                                            if let Some(&entry) = val_map.get(&v) {
                                                covered.insert(entry);
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        if !has_wildcard {
                            let missing: Vec<String> = fam
                                .entries
                                .iter()
                                .filter(|(n, _)| !covered.contains(n.as_str()))
                                .map(|(n, _)| format!("{upper}_{n}"))
                                .collect();
                            if !missing.is_empty() {
                                return Err(Error::at(
                                    match_line,
                                    format!("match on `{}` does not cover: {} (name every code or add `_`)", fam.name, missing.join(", ")),
                                ));
                            }
                            let needs_comma = inner.last().is_some_and(|tok| !tok.is(",") && !tok.is("}"));
                            injections.push((close, tokens[close].line, fam.name.clone(), needs_comma));
                        }
                    }
                }
            }
        }
        i += 1;
    }
    if injections.is_empty() {
        return Ok(tokens);
    }
    let mut out = tokens;
    injections.sort_by_key(|(pos, _, _, _)| std::cmp::Reverse(*pos));
    for (pos, line, fam_name, needs_comma) in injections {
        let prefix = if needs_comma { ", " } else { "" };
        let snippet = format!("{prefix}_ => unreachable!(\"unknown `{fam_name}` code\"), ");
        let extra: Vec<Token> = crate::lexer::lex(&snippet)?
            .into_iter()
            .map(|mut tok| { tok.line = line; tok })
            .collect();
        out.splice(pos..pos, extra);
    }
    Ok(out)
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

    #[test]
    fn match_on_codes_field_requires_exhaustiveness_and_inserts_unreachable() {
        let head = "codes Rs: u8 { OK = 0, NONODE = 1, ERR = 2 }\nrecord Slot packs u64 { status: u3 of Rs }\n";
        let parse_with = |body: &str| {
            let toks = crate::lexer::lex(&format!("{head}{body}")).unwrap();
            let (toks, c) = expand(toks).unwrap();
            let (toks, r) = crate::records::expand(toks, &c).unwrap();
            check_matches(toks, &c, &r)
        };
        let ok = parse_with("fn f(w: u64) -> u64 { match slot_status(w) { RS_OK => 1, RS_NONODE => 2, RS_ERR => 3 } }").unwrap();
        assert!(crate::lexer::render(&ok).contains("unreachable !"), "{}", crate::lexer::render(&ok));
        let err = parse_with("fn f(w: u64) -> u64 { let st = slot_status(w); match st { RS_OK => 1, RS_NONODE => 2 } }").unwrap_err();
        assert!(err.message.contains("RS_ERR"), "{}", err.message);
        let guarded = parse_with("fn f(w: u64, ok: bool) -> u64 { match slot_status(w) { RS_OK if ok => 1, RS_NONODE => 2, RS_ERR => 3 } }").unwrap_err();
        assert!(guarded.message.contains("RS_OK"), "{}", guarded.message);
        let wild = parse_with("fn f(w: u64) -> u64 { match slot_status(w) { RS_OK => 1, _ => 0 } }").unwrap();
        assert!(!crate::lexer::render(&wild).contains("unreachable !"));
    }
}
