//! Fresh handles: `fresh NAME: TYPE in PLACE, ..;` and `fresh!(NAME, EXPR)`.
//!
//! A handle (an object key, a statement id, a tombstone, a mutation id) must not name a thing that
//! is still live or that a snapshot still holds. A model that reuses one passes every claim that does
//! not happen to compare the two owners, which is how such bugs pass. A pool says where its handles
//! live, and each place that makes a new one says so:
//!
//! ```text
//! spec Store {
//!     var objects: [u64; 3] = [0; 3];      // the key of each live object, 0 for none
//!     var snapshot: [u64; 3] = [0; 3];     // the keys a snapshot holds
//!     fresh Key: u64 in objects, snapshot;
//!     action put(i in 0..3usize) when objects[i] == 0 { objects[i] = fresh!(Key, next); next += 1; }
//! }
//! ```
//!
//! `fresh!(Key, EXPR)` is `EXPR`, after an `assert!` that no place of the pool holds it: a handle
//! that aliases a live or held one breaks `panic` with ``"`Key` handle is still live or held"``, in
//! the checker, the prover and a native build alike. A place is a variable that holds one handle, or
//! an array of them; `in` may also name `|k| EXPR`, any condition on the state that says `k` is in
//! use. `fresh NAME: T in .. except V;` names a value, such as 0, that means "no handle" and is not
//! itself one. The pool adds nothing to a state: it reads the places the model already has.

use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

#[derive(Debug, Clone)]
pub struct Pool {
    pub name: String,
    pub ty: Vec<Token>,
    /// The condition, over the state and `fresh_handle`, that `fresh_handle` is in use.
    pub busy: Vec<Token>,
    pub line: u32,
}

fn tok(kind: Kind, text: &str, line: u32) -> Token {
    Token { kind, text: text.to_owned(), line }
}

/// The length tokens of an array variable `NAME: [T; LEN]` declared anywhere in `tokens`.
fn array_len(tokens: &[Token], name: &str) -> Option<Vec<Token>> {
    (0..tokens.len().saturating_sub(3)).find_map(|i| {
        let decl = i > 0 && matches!(tokens[i - 1].text.as_str(), "var" | "shared" | "atomic" | "aux" | "mut" | "let");
        if !(decl && tokens[i].is_ident() && tokens[i].text == name && tokens[i + 1].is(":")) {
            return None;
        }
        if !tokens[i + 2].is("[") {
            return Some(Vec::new());
        }
        let mut depth = 0;
        let mut semi = None;
        for k in i + 2..tokens.len() {
            match tokens[k].text.as_str() {
                "[" => depth += 1,
                "]" => {
                    depth -= 1;
                    if depth == 0 {
                        return semi.map(|s: usize| tokens[s + 1..k].to_vec());
                    }
                }
                ";" if depth == 1 => semi = Some(k),
                _ => {}
            }
        }
        None
    })
}

fn parse(tokens: &[Token], at: usize) -> Result<(Pool, usize)> {
    let line = tokens[at].line;
    let name = tokens[at + 1].text.clone();
    let usage = |what: &str| Error::at(line, format!("`fresh {name}`: {what}. Write `fresh {name}: u64 in PLACE, PLACE [except 0];`"));
    let end = (at..tokens.len()).find(|&k| tokens[k].is(";")).ok_or_else(|| usage("it needs a `;`"))?;
    let within = (at + 3..end).find(|&k| tokens[k].is("in")).ok_or_else(|| usage("say where its handles live, after `in`"))?;
    let ty = tokens[at + 3..within].to_vec();
    if ty.is_empty() {
        return Err(usage("it needs a type"));
    }
    let except_at = (within..end).find(|&k| tokens[k].is("except"));
    let places = &tokens[within + 1..except_at.unwrap_or(end)];
    let except = except_at.map(|k| tokens[k + 1..end].to_vec());
    let k = tok(Kind::Ident, "fresh_handle", line);
    let mut busy: Vec<Token> = Vec::new();
    let or = |busy: &mut Vec<Token>| {
        if !busy.is_empty() {
            busy.push(tok(Kind::Punct, "||", line));
        }
    };
    if places.first().is_some_and(|t| t.is("|")) {
        // `|k| EXPR`: the condition itself, with its parameter renamed.
        let (Some(param), Some(bar)) = (places.get(1), places.get(2)) else { return Err(usage("write `|k| CONDITION`")) };
        if !(param.is_ident() && bar.is("|")) {
            return Err(usage("write `|k| CONDITION`"));
        }
        busy.push(tok(Kind::Punct, "(", line));
        busy.extend(places[3..].iter().map(|t| if t.is_ident() && t.text == param.text { k.clone() } else { t.clone() }));
        busy.push(tok(Kind::Punct, ")", line));
    } else {
        for place in places.split(|t| t.is(",")) {
            let [p] = place else { return Err(usage("each place is the name of a variable")) };
            if !p.is_ident() {
                return Err(usage("each place is the name of a variable"));
            }
            or(&mut busy);
            let len = array_len(tokens, &p.text).ok_or_else(|| usage(&format!("no variable `{}` is declared", p.text)))?;
            let text = if len.is_empty() {
                format!("({} == fresh_handle)", p.text)
            } else {
                // A loop, which the checker and the prover both follow.
                format!("{{ let mut fresh_hit: bool = false; for fresh_i in 0..({}) as usize {{ if {}[fresh_i] == fresh_handle {{ fresh_hit = true; }} }} fresh_hit }}", crate::lexer::render(&len), p.text)
            };
            busy.extend(crate::lexer::lex(&text)?.into_iter().map(|mut t| {
                t.line = line;
                t
            }));
        }
    }
    if busy.is_empty() {
        return Err(usage("name at least one place"));
    }
    if let Some(except) = except {
        if except.is_empty() {
            return Err(usage("`except` takes a value, such as `except 0`"));
        }
        // `except V`: V is no handle, and is free whatever holds it.
        let mut guarded = crate::lexer::lex("fresh_handle != ")?;
        if except.len() > 1 {
            guarded.push(tok(Kind::Punct, "(", line));
            guarded.extend(except);
            guarded.push(tok(Kind::Punct, ")", line));
        } else {
            guarded.extend(except);
        }
        guarded.push(tok(Kind::Punct, "&&", line));
        guarded.push(tok(Kind::Punct, "(", line));
        guarded.extend(busy);
        guarded.push(tok(Kind::Punct, ")", line));
        busy = guarded;
    }
    Ok((Pool { name, ty, busy, line }, end + 1))
}

/// Takes each `fresh NAME: T in ..;` out of `tokens`, and puts the check in place of each
/// `fresh!(NAME, EXPR)`.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Pool>)> {
    if !tokens.iter().any(|t| t.is("fresh")) {
        return Ok((tokens, Vec::new()));
    }
    let mut kept = Vec::with_capacity(tokens.len());
    let mut pools: Vec<Pool> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let at_start = i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "{" | "}");
        if at_start && t.is("fresh") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|n| n.is(":")) {
            let (pool, next) = parse(&tokens, i)?;
            if pools.iter().any(|p| p.name == pool.name) {
                return Err(Error::at(pool.line, format!("a second `fresh {}`", pool.name)));
            }
            pools.push(pool);
            i = next;
            continue;
        }
        kept.push(t.clone());
        i += 1;
    }
    let mut out = Vec::with_capacity(kept.len());
    let mut i = 0;
    while i < kept.len() {
        let t = &kept[i];
        let call = t.is("fresh") && kept.get(i + 1).is_some_and(|n| n.is("!")) && kept.get(i + 2).is_some_and(|n| n.is("("));
        if !call {
            out.push(t.clone());
            i += 1;
            continue;
        }
        let line = t.line;
        let name = kept.get(i + 3).map(|n| n.text.clone()).unwrap_or_default();
        let pool = pools.iter().find(|p| p.name == name).ok_or_else(|| Error::at(line, format!("`fresh!({name}, ..)` names no `fresh {name}` pool")))?;
        if !kept.get(i + 4).is_some_and(|n| n.is(",")) {
            return Err(Error::at(line, format!("write `fresh!({name}, EXPR)`")));
        }
        let mut depth = 0;
        let mut close = None;
        for (k, token) in kept.iter().enumerate().skip(i + 2) {
            match token.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(k);
                        break;
                    }
                }
                _ => {}
            }
        }
        let close = close.ok_or_else(|| Error::at(line, "`fresh!(..)` is not closed"))?;
        let value = &kept[i + 5..close];
        let mut block = crate::lexer::lex(&format!("{{ let fresh_handle: {} = ", crate::lexer::render(&pool.ty)))?;
        block.extend(value.iter().cloned());
        block.extend(crate::lexer::lex("; assert!(!(")?);
        block.extend(pool.busy.iter().cloned());
        block.extend(crate::lexer::lex(&format!("), \"`{name}` handle is still live or held\"); fresh_handle }}"))?);
        out.extend(block.into_iter().map(|mut t| {
            t.line = line;
            t
        }));
        i = close + 1;
    }
    Ok((out, pools))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(s: &str) -> Result<(Vec<Token>, Vec<Pool>)> {
        expand(crate::lexer::lex(s).unwrap())
    }

    #[test]
    fn a_fresh_handle_is_checked_against_each_place_of_its_pool() {
        let (tokens, pools) = read("spec S { var objs: [u64; 3] = [0; 3]; var last: u64 = 0; fresh Key: u64 in objs, last except 0; action a() { last = fresh!(Key, 2); } }").unwrap();
        let text = crate::lexer::render(&tokens);
        assert_eq!(pools.len(), 1);
        assert!(!text.contains("fresh !") && !text.contains("fresh Key"), "{text}");
        assert!(text.contains("assert !"), "{text}");
        assert!(text.contains("objs [ fresh_i ] == fresh_handle"), "{text}");
        assert!(text.contains("( last == fresh_handle )") && text.contains("fresh_handle != 0"), "{text}");
    }

    #[test]
    fn a_pool_must_say_where_its_handles_are() {
        assert!(read("fresh Key: u64;").is_err());
        assert!(read("fresh Key: u64 in nowhere;").unwrap_err().message.contains("no variable `nowhere`"));
        assert!(read("fn f() -> u64 { fresh!(Key, 1) }").unwrap_err().message.contains("names no `fresh Key` pool"));
    }
}
