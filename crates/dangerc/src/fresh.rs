//! Fresh handles: `fresh NAME: TYPE [in PLACE, ..] [except V];` and `fresh!(NAME, EXPR)`.
//!
//! A handle (an object key, a statement id, a tombstone, a mutation id) must not name a thing that
//! is still live or that a snapshot or message still holds. A pool says where its handles live
//! (explicitly after `in`, or automatically wherever `Handle<NAME>` appears in variables or
//! mailbox message enums), and each place that makes a new one calls `fresh!(NAME, EXPR)`.
//!
//! `shared` atomic places and mailbox trackers are checked in `aux { assert!(...); }` so they
//! need no `load` and are erased in native builds.

use std::collections::BTreeSet;

use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

#[derive(Debug, Clone)]
pub struct Pool {
    pub name: String,
    pub ty: Vec<Token>,
    /// The condition, over the state and `fresh_handle`, that `fresh_handle` is in use.
    pub busy: Vec<Token>,
    pub uses_aux_state: bool,
    pub has_msg_tracker: bool,
    pub line: u32,
}

#[derive(Debug, Clone)]
enum VarShape {
    Scalar,
    Array(Vec<Token>),
    OptionScalar,
    OptionArray(Vec<Token>),
    Collection,
}

#[derive(Debug, Clone)]
struct VarInfo {
    is_shared: bool,
    shape: VarShape,
}

#[derive(Debug, Clone)]
enum MsgField {
    Named(String),
    Tuple(usize),
}

#[derive(Debug, Clone)]
struct MsgVariant {
    enum_name: String,
    variant_name: String,
    field: MsgField,
    is_option: bool,
    pool_name: String,
    pool_ty: Vec<Token>,
}

fn tok(kind: Kind, text: &str, line: u32) -> Token {
    Token { kind, text: text.to_owned(), line }
}

fn close_delim(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, token) in tokens.iter().enumerate().skip(open) {
        match token.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth -= 1;
                if depth == 0 {
                    return Some(k);
                }
            }
            _ => {}
        }
    }
    None
}

fn shape_of_type(ty: &[Token]) -> VarShape {
    if ty.first().is_some_and(|t| t.is("[")) {
        if let Some(close) = close_delim(ty, 0) {
            let mut depth = 0i32;
            let semi = (1..close).find(|&k| {
                match ty[k].text.as_str() {
                    "[" | "(" | "{" => depth += 1,
                    "]" | ")" | "}" => depth -= 1,
                    ";" if depth == 0 => return true,
                    _ => {}
                }
                false
            });
            if let Some(semi) = semi {
                let elem = &ty[1..semi];
                let len = ty[semi + 1..close].to_vec();
                if elem.first().is_some_and(|t| t.is("Option")) {
                    return VarShape::OptionArray(len);
                }
                return VarShape::Array(len);
            }
        }
    }
    if ty.first().is_some_and(|t| t.is("Option")) {
        return VarShape::OptionScalar;
    }
    if ty.first().is_some_and(|t| matches!(t.text.as_str(), "Vec" | "BTreeSet")) {
        return VarShape::Collection;
    }
    VarShape::Scalar
}

fn type_contains_handle(ty: &[Token], pool_name: &str) -> bool {
    ty.windows(4)
        .any(|w| w[0].is("Handle") && w[1].is("<") && w[2].is(pool_name) && (w[3].is(">") || w[3].is(">>")))
}

fn decl_type_end(tokens: &[Token], start: usize) -> usize {
    let mut depth = 0i32;
    let mut angle = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(start) {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    if depth == 0 {
                        return k;
                    }
                    depth -= 1;
                }
                "<" if depth == 0 => angle += 1,
                ">" if depth == 0 && angle > 0 => angle -= 1,
                ">>" if depth == 0 && angle > 0 => angle = (angle - 2).max(0),
                "=" | ";" if depth == 0 && angle == 0 => return k,
                _ => {}
            }
        }
    }
    tokens.len()
}

fn find_var(tokens: &[Token], name: &str) -> Option<VarInfo> {
    (0..tokens.len().saturating_sub(3)).find_map(|i| {
        let kw = tokens.get(i.checked_sub(1)?)?.text.as_str();
        let (decl_kw, is_mut_let) = if kw == "mut" && i >= 2 && tokens[i - 2].is("let") {
            ("let", true)
        } else {
            (kw, false)
        };
        let _ = is_mut_let;
        if !matches!(decl_kw, "var" | "shared" | "atomic" | "aux" | "let") {
            return None;
        }
        if !(tokens[i].is_ident() && tokens[i].text == name && tokens[i + 1].is(":")) {
            return None;
        }
        let end = decl_type_end(tokens, i + 2);
        let ty = &tokens[i + 2..end];
        let is_shared = matches!(decl_kw, "shared" | "atomic")
            && !ty.first().is_some_and(|t| t.is("Mutex"));
        Some(VarInfo { is_shared, shape: shape_of_type(ty) })
    })
}

fn discover_handle_vars(tokens: &[Token], pool_name: &str) -> Vec<(String, VarInfo)> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut i = 1;
    while i < tokens.len().saturating_sub(2) {
        let kw = tokens[i - 1].text.as_str();
        let decl_kw = if kw == "mut" && i >= 2 && tokens[i - 2].is("let") {
            "let"
        } else {
            kw
        };
        if matches!(decl_kw, "var" | "shared" | "atomic" | "aux" | "let")
            && tokens[i].is_ident()
            && tokens[i + 1].is(":")
        {
            let end = decl_type_end(tokens, i + 2);
            let ty = &tokens[i + 2..end];
            if type_contains_handle(ty, pool_name) {
                let name = tokens[i].text.clone();
                if seen.insert(name.clone()) {
                    let is_shared = matches!(decl_kw, "shared" | "atomic")
                        && !ty.first().is_some_and(|t| t.is("Mutex"));
                    out.push((name, VarInfo { is_shared, shape: shape_of_type(ty) }));
                }
            }
            i = end;
            continue;
        }
        i += 1;
    }
    out
}

fn discover_handle_msg_variants(tokens: &[Token], pool_name: &str, pool_ty: &[Token]) -> Vec<MsgVariant> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len().saturating_sub(3) {
        if !(tokens[i].is("enum") && tokens[i + 1].is_ident()) {
            i += 1;
            continue;
        }
        let enum_name = tokens[i + 1].text.clone();
        let Some(open) = (i + 2..tokens.len()).find(|&k| tokens[k].is("{") || tokens[k].is(";")) else {
            break;
        };
        if !tokens[open].is("{") {
            i = open + 1;
            continue;
        }
        let Some(close) = close_delim(tokens, open) else { break };
        let inner = &tokens[open + 1..close];
        let mut p = 0;
        while p < inner.len() {
            if !inner[p].is_ident() {
                p += 1;
                continue;
            }
            let variant_name = inner[p].text.clone();
            if inner.get(p + 1).is_some_and(|t| t.is("{")) {
                let Some(vc) = close_delim(inner, p + 1) else { break };
                let fields = &inner[p + 2..vc];
                let mut f = 0;
                while f < fields.len() {
                    if fields[f].is_ident() && fields.get(f + 1).is_some_and(|t| t.is(":")) {
                        let fname = fields[f].text.clone();
                        let mut depth = 0i32;
                        let mut angle = 0i32;
                        let mut fend = f + 2;
                        while fend < fields.len() {
                            match fields[fend].text.as_str() {
                                "(" | "[" | "{" => depth += 1,
                                ")" | "]" | "}" => depth -= 1,
                                "<" if depth == 0 => angle += 1,
                                ">" if depth == 0 && angle > 0 => angle -= 1,
                                ">>" if depth == 0 && angle > 0 => angle = (angle - 2).max(0),
                                "," if depth == 0 && angle == 0 => break,
                                _ => {}
                            }
                            fend += 1;
                        }
                        let fty = &fields[f + 2..fend];
                        if type_contains_handle(fty, pool_name) {
                            let is_option = fty.first().is_some_and(|t| t.is("Option"));
                            out.push(MsgVariant {
                                enum_name: enum_name.clone(),
                                variant_name: variant_name.clone(),
                                field: MsgField::Named(fname),
                                is_option,
                                pool_name: pool_name.to_owned(),
                                pool_ty: pool_ty.to_vec(),
                            });
                        }
                        f = fend + 1;
                    } else {
                        f += 1;
                    }
                }
                p = vc + 1;
            } else if inner.get(p + 1).is_some_and(|t| t.is("(")) {
                let Some(vc) = close_delim(inner, p + 1) else { break };
                let elems = &inner[p + 2..vc];
                let mut idx = 0usize;
                let mut start = 0usize;
                let mut depth = 0i32;
                let mut angle = 0i32;
                for k in 0..=elems.len() {
                    let at_sep = k == elems.len()
                        || (depth == 0 && angle == 0 && elems[k].is(","));
                    if !at_sep {
                        match elems[k].text.as_str() {
                            "(" | "[" | "{" => depth += 1,
                            ")" | "]" | "}" => depth -= 1,
                            "<" if depth == 0 => angle += 1,
                            ">" if depth == 0 && angle > 0 => angle -= 1,
                            ">>" if depth == 0 && angle > 0 => angle = (angle - 2).max(0),
                            _ => {}
                        }
                        continue;
                    }
                    let ety = &elems[start..k];
                    if !ety.is_empty() && type_contains_handle(ety, pool_name) {
                        let is_option = ety.first().is_some_and(|t| t.is("Option"));
                        out.push(MsgVariant {
                            enum_name: enum_name.clone(),
                            variant_name: variant_name.clone(),
                            field: MsgField::Tuple(idx),
                            is_option,
                            pool_name: pool_name.to_owned(),
                            pool_ty: pool_ty.to_vec(),
                        });
                    }
                    idx += 1;
                    start = k + 1;
                }
                p = vc + 1;
            } else {
                p += 1;
            }
        }
        i = close + 1;
    }
    out
}

fn busy_clause(name: &str, shape: &VarShape, line: u32) -> Result<Vec<Token>> {
    let text = match shape {
        VarShape::Scalar => format!("({name} == fresh_handle)"),
        VarShape::OptionScalar => format!("({name} == Some(fresh_handle))"),
        VarShape::Array(len) => format!(
            "{{ let mut fresh_hit: bool = false; for fresh_i in 0..({}) as usize {{ if {name}[fresh_i] == fresh_handle {{ fresh_hit = true; }} }} fresh_hit }}",
            crate::lexer::render(len)
        ),
        VarShape::OptionArray(len) => format!(
            "{{ let mut fresh_hit: bool = false; for fresh_i in 0..({}) as usize {{ if {name}[fresh_i] == Some(fresh_handle) {{ fresh_hit = true; }} }} fresh_hit }}",
            crate::lexer::render(len)
        ),
        VarShape::Collection => format!("{name}.contains(&fresh_handle)"),
    };
    Ok(crate::lexer::lex(&text)?
        .into_iter()
        .map(|mut t| {
            t.line = line;
            t
        })
        .collect())
}

fn push_or(busy: &mut Vec<Token>, line: u32) {
    if !busy.is_empty() {
        busy.push(tok(Kind::Punct, "||", line));
    }
}

struct ParsedPool {
    name: String,
    ty: Vec<Token>,
    busy: Vec<Token>,
    except: Option<Vec<Token>>,
    uses_aux_state: bool,
    line: u32,
    next: usize,
    listed: BTreeSet<String>,
}

fn parse_raw(tokens: &[Token], at: usize) -> Result<ParsedPool> {
    let line = tokens[at].line;
    let name = tokens[at + 1].text.clone();
    let usage = |what: &str| {
        Error::at(
            line,
            format!("`fresh {name}`: {what}. Write `fresh {name}: u64 [in PLACE, ..] [except 0];`"),
        )
    };
    let end = (at..tokens.len()).find(|&k| tokens[k].is(";")).ok_or_else(|| usage("it needs a `;`"))?;
    let except_at = (at + 3..end).find(|&k| tokens[k].is("except"));
    let before_except = except_at.unwrap_or(end);
    let within = (at + 3..before_except).find(|&k| tokens[k].is("in"));
    let ty = tokens[at + 3..within.unwrap_or(before_except)].to_vec();
    if ty.is_empty() {
        return Err(usage("it needs a type"));
    }
    let except = except_at.map(|k| tokens[k + 1..end].to_vec());
    if let Some(ex) = &except {
        if ex.is_empty() {
            return Err(usage("`except` takes a value, such as `except 0`"));
        }
    }
    let mut busy: Vec<Token> = Vec::new();
    let mut uses_aux_state = false;
    let mut listed = BTreeSet::new();
    if let Some(within) = within {
        let places = &tokens[within + 1..before_except];
        if places.first().is_some_and(|t| t.is("|")) {
            let (Some(param), Some(bar)) = (places.get(1), places.get(2)) else {
                return Err(usage("write `|k| CONDITION`"));
            };
            if !(param.is_ident() && bar.is("|")) {
                return Err(usage("write `|k| CONDITION`"));
            }
            let k = tok(Kind::Ident, "fresh_handle", line);
            busy.push(tok(Kind::Punct, "(", line));
            busy.extend(
                places[3..]
                    .iter()
                    .map(|t| if t.is_ident() && t.text == param.text { k.clone() } else { t.clone() }),
            );
            busy.push(tok(Kind::Punct, ")", line));
        } else {
            for place in places.split(|t| t.is(",")) {
                let [p] = place else {
                    return Err(usage("each place is the name of a variable"));
                };
                if !p.is_ident() {
                    return Err(usage("each place is the name of a variable"));
                }
                let info = find_var(tokens, &p.text)
                    .ok_or_else(|| usage(&format!("no variable `{}` is declared", p.text)))?;
                uses_aux_state |= info.is_shared;
                listed.insert(p.text.clone());
                push_or(&mut busy, line);
                busy.extend(busy_clause(&p.text, &info.shape, line)?);
            }
        }
    }
    Ok(ParsedPool { name, ty, busy, except, uses_aux_state, line, next: end + 1, listed })
}

fn replace_handle_types(tokens: Vec<Token>, pool_map: &[(String, Vec<Token>)]) -> Vec<Token> {
    if pool_map.is_empty() {
        return tokens;
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        if i + 3 < tokens.len()
            && tokens[i].is("Handle")
            && tokens[i + 1].is("<")
            && (tokens[i + 3].is(">") || tokens[i + 3].is(">>"))
        {
            if let Some((_, ty)) = pool_map.iter().find(|(n, _)| tokens[i + 2].is(n)) {
                let line = tokens[i].line;
                out.extend(ty.iter().map(|t| Token { line, ..t.clone() }));
                if tokens[i + 3].is(">>") {
                    out.push(tok(Kind::Punct, ">", tokens[i + 3].line));
                }
                i += 4;
                continue;
            }
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out
}

fn split_top_commas(tokens: &[Token]) -> Vec<(usize, usize)> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "," if depth == 0 => {
                if start < k {
                    parts.push((start, k));
                }
                start = k + 1;
            }
            _ => {}
        }
    }
    if start < tokens.len() {
        parts.push((start, tokens.len()));
    }
    parts
}

fn instrument_messages(tokens: Vec<Token>, variants: &[MsgVariant]) -> Result<Vec<Token>> {
    if variants.is_empty() {
        return Ok(tokens);
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut send_seq = 0usize;
    let mut i = 0;
    while i < tokens.len() {
        // Instrument `send ... : Enum::Var { field: expr, .. };` or `Enum::Var(expr);`.
        if tokens[i].is("send") && (i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "{" | "}")) {
            let mut depth = 0i32;
            let semi = (i + 1..tokens.len()).find(|&k| {
                match tokens[k].text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    ";" if depth == 0 => return true,
                    _ => {}
                }
                false
            });
            if let Some(semi) = semi {
                let stmt = &tokens[i..=semi];
                let line = stmt[0].line;
                if let Some(colon) = stmt.iter().position(|t| t.is(":")) {
                    let msg = &stmt[colon + 1..stmt.len() - 1];
                    if msg.len() >= 4 && msg[0].is_ident() && msg[1].is("::") && msg[2].is_ident() {
                        let matches: Vec<&MsgVariant> = variants
                            .iter()
                            .filter(|mv| mv.enum_name == msg[0].text && mv.variant_name == msg[2].text)
                            .collect();
                        if !matches.is_empty() {
                            let mut new_msg = msg.to_vec();
                            let mut prefix: Vec<Token> = Vec::new();
                            let mut pushes: Vec<Token> = Vec::new();
                            for mv in matches {
                                let open = 3;
                                let Some(close) = close_delim(&new_msg, open) else { continue };
                                let span = match (&mv.field, new_msg[open].text.as_str()) {
                                    (MsgField::Named(fname), "{") => {
                                        let inner = &new_msg[open + 1..close];
                                        split_top_commas(inner).into_iter().find_map(|(s, e)| {
                                            let part = &inner[s..e];
                                            if part.first().is_some_and(|t| t.is(fname))
                                                && part.get(1).is_some_and(|t| t.is(":"))
                                            {
                                                Some((open + 1 + s + 2, open + 1 + e, None))
                                            } else if part.len() == 1 && part[0].is(fname) {
                                                Some((open + 1 + s, open + 1 + e, Some(fname.clone())))
                                            } else {
                                                None
                                            }
                                        })
                                    }
                                    (MsgField::Tuple(idx), "(") => {
                                        let inner = &new_msg[open + 1..close];
                                        split_top_commas(inner).get(*idx).map(|&(s, e)| {
                                            (open + 1 + s, open + 1 + e, None)
                                        })
                                    }
                                    _ => None,
                                };
                                let Some((vs, ve, shorthand)) = span else { continue };
                                send_seq += 1;
                                let tmp = format!("fresh_send_{send_seq}");
                                let expr = new_msg[vs..ve].to_vec();
                                let ty_str = crate::lexer::render(&mv.pool_ty);
                                let decl_ty = if mv.is_option {
                                    format!("Option<{ty_str}>")
                                } else {
                                    ty_str
                                };
                                prefix.extend(crate::lexer::lex(&format!("let {tmp}: {decl_ty} = "))?);
                                prefix.extend(expr);
                                prefix.push(tok(Kind::Punct, ";", line));
                                let tracker = format!("fresh_msg_{}", mv.pool_name);
                                let push_code = if mv.is_option {
                                    format!("if let Some(fresh_v) = {tmp} {{ {tracker}.push(fresh_v); }}")
                                } else {
                                    format!("{tracker}.push({tmp});")
                                };
                                pushes.extend(crate::lexer::lex(&push_code)?);
                                let repl = match shorthand {
                                    Some(fname) => crate::lexer::lex(&format!("{fname}: {tmp}"))?,
                                    None => vec![tok(Kind::Ident, &tmp, line)],
                                };
                                new_msg.splice(vs..ve, repl);
                            }
                            if !prefix.is_empty() {
                                out.extend(prefix.into_iter().map(|mut t| {
                                    t.line = line;
                                    t
                                }));
                                out.extend(crate::lexer::lex("aux {")?.into_iter().map(|mut t| {
                                    t.line = line;
                                    t
                                }));
                                out.extend(pushes.into_iter().map(|mut t| {
                                    t.line = line;
                                    t
                                }));
                                out.push(tok(Kind::Punct, "}", line));
                                out.extend_from_slice(&stmt[..colon + 1]);
                                out.extend(new_msg);
                                out.push(stmt[stmt.len() - 1].clone());
                                i = semi + 1;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        // Instrument `receive { Enum::Var { field, .. } => { ... } }` arms.
        if tokens[i].is("receive") && tokens.get(i + 1).is_some_and(|t| t.is("{")) {
            let Some(close) = close_delim(&tokens, i + 1) else {
                out.push(tokens[i].clone());
                i += 1;
                continue;
            };
            out.push(tokens[i].clone());
            out.push(tokens[i + 1].clone());
            let mut k = i + 2;
            while k < close {
                let arm_start = k;
                let mut depth = 0i32;
                let arrow = (k..close).find(|&j| {
                    match tokens[j].text.as_str() {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" => depth -= 1,
                        _ => {}
                    }
                    depth == 0 && tokens[j].is("=>")
                });
                let Some(arrow) = arrow else {
                    out.extend_from_slice(&tokens[k..close]);
                    break;
                };
                let pat = &tokens[arm_start..arrow];
                let mut removes: Vec<Token> = Vec::new();
                if pat.len() >= 4 && pat[0].is_ident() && pat[1].is("::") && pat[2].is_ident() {
                    let line = pat[0].line;
                    for mv in variants
                        .iter()
                        .filter(|mv| mv.enum_name == pat[0].text && mv.variant_name == pat[2].text)
                    {
                        let Some(pclose) = close_delim(pat, 3) else { continue };
                        let inner = &pat[4..pclose];
                        let bound = match (&mv.field, pat[3].text.as_str()) {
                            (MsgField::Named(fname), "{") => split_top_commas(inner).into_iter().find_map(|(s, e)| {
                                let part = &inner[s..e];
                                if part.len() == 1 && part[0].is(fname) {
                                    Some(fname.clone())
                                } else if part.len() == 3 && part[0].is(fname) && part[1].is(":") && part[2].is_ident() && !part[2].is("_") {
                                    Some(part[2].text.clone())
                                } else {
                                    None
                                }
                            }),
                            (MsgField::Tuple(idx), "(") => split_top_commas(inner).get(*idx).and_then(|&(s, e)| {
                                let part = &inner[s..e];
                                (part.len() == 1 && part[0].is_ident() && !part[0].is("_")).then(|| part[0].text.clone())
                            }),
                            _ => None,
                        };
                        if let Some(var) = bound {
                            let tracker = format!("fresh_msg_{}", mv.pool_name);
                            let body = if mv.is_option {
                                format!("if let Some(fresh_v) = {var} {{ if let Some(fresh_p) = {tracker}.iter().position(|fresh_x| *fresh_x == fresh_v) {{ {tracker}.remove(fresh_p); }} }}")
                            } else {
                                format!("if let Some(fresh_p) = {tracker}.iter().position(|fresh_x| *fresh_x == {var}) {{ {tracker}.remove(fresh_p); }}")
                            };
                            removes.extend(crate::lexer::lex(&body)?.into_iter().map(|mut t| {
                                t.line = line;
                                t
                            }));
                        }
                    }
                }
                out.extend_from_slice(&tokens[arm_start..=arrow]);
                if tokens.get(arrow + 1).is_some_and(|t| t.is("{")) {
                    let bclose = close_delim(&tokens, arrow + 1).unwrap_or(close - 1);
                    let line = tokens[arrow + 1].line;
                    out.push(tokens[arrow + 1].clone());
                    if !removes.is_empty() {
                        out.extend(crate::lexer::lex("aux {")?.into_iter().map(|mut t| {
                            t.line = line;
                            t
                        }));
                        out.extend(removes);
                        out.push(tok(Kind::Punct, "}", line));
                    }
                    let inner_rewritten = instrument_messages(tokens[arrow + 2..bclose].to_vec(), variants)?;
                    out.extend(inner_rewritten);
                    out.push(tokens[bclose].clone());
                    k = bclose + 1;
                    if k < close && tokens[k].is(",") {
                        out.push(tokens[k].clone());
                        k += 1;
                    }
                } else {
                    k = arrow + 1;
                }
            }
            out.push(tokens[close].clone());
            i = close + 1;
            continue;
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    Ok(out)
}

fn expand_fresh_calls(tokens: Vec<Token>, pools: &[Pool]) -> Result<Vec<Token>> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut handle_seq = 0usize;
    let mut i = 0;
    while i < tokens.len() {
        let stmt_start = i;
        let mut depth = 0i32;
        let mut has_lifted = false;
        let mut scan = i;
        while scan < tokens.len() {
            let t = &tokens[scan];
            if depth == 0 && matches!(t.text.as_str(), ";" | "{" | "}") {
                break;
            }
            if t.is("fresh")
                && tokens.get(scan + 1).is_some_and(|n| n.is("!"))
                && tokens.get(scan + 2).is_some_and(|n| n.is("("))
            {
                let name = tokens.get(scan + 3).map(|n| n.text.as_str()).unwrap_or_default();
                if pools.iter().any(|p| p.name == name && p.uses_aux_state) {
                    has_lifted = true;
                }
            }
            match t.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                _ => {}
            }
            scan += 1;
        }
        let stmt_end = if scan < tokens.len() && tokens[scan].is(";") { scan + 1 } else { scan.max(i + 1) };
        if !has_lifted {
            let slice = &tokens[stmt_start..stmt_end];
            let mut j = 0;
            while j < slice.len() {
                let t = &slice[j];
                let call = t.is("fresh")
                    && slice.get(j + 1).is_some_and(|n| n.is("!"))
                    && slice.get(j + 2).is_some_and(|n| n.is("("));
                if !call {
                    out.push(t.clone());
                    j += 1;
                    continue;
                }
                let line = t.line;
                let name = slice.get(j + 3).map(|n| n.text.clone()).unwrap_or_default();
                let pool = pools
                    .iter()
                    .find(|p| p.name == name)
                    .ok_or_else(|| Error::at(line, format!("`fresh!({name}, ..)` names no `fresh {name}` pool")))?;
                if !slice.get(j + 4).is_some_and(|n| n.is(",")) {
                    return Err(Error::at(line, format!("write `fresh!({name}, EXPR)`")));
                }
                let close = close_delim(slice, j + 2)
                    .ok_or_else(|| Error::at(line, "`fresh!(..)` is not closed"))?;
                let value = &slice[j + 5..close];
                let mut block = crate::lexer::lex(&format!("{{ let fresh_handle: {} = ", crate::lexer::render(&pool.ty)))?;
                block.extend(value.iter().cloned());
                block.extend(crate::lexer::lex("; assert!(!(")?);
                block.extend(pool.busy.iter().cloned());
                block.extend(crate::lexer::lex(&format!("), \"`{name}` handle is still live or held\"); fresh_handle }}"))?);
                out.extend(block.into_iter().map(|mut t| {
                    t.line = line;
                    t
                }));
                j = close + 1;
            }
            i = stmt_end;
            continue;
        }
        let slice = &tokens[stmt_start..stmt_end];
        let mut prefix: Vec<Token> = Vec::new();
        let mut rewritten: Vec<Token> = Vec::with_capacity(slice.len());
        let mut j = 0;
        while j < slice.len() {
            let t = &slice[j];
            let call = t.is("fresh")
                && slice.get(j + 1).is_some_and(|n| n.is("!"))
                && slice.get(j + 2).is_some_and(|n| n.is("("));
            if !call {
                rewritten.push(t.clone());
                j += 1;
                continue;
            }
            let line = t.line;
            let name = slice.get(j + 3).map(|n| n.text.clone()).unwrap_or_default();
            let pool = pools
                .iter()
                .find(|p| p.name == name)
                .ok_or_else(|| Error::at(line, format!("`fresh!({name}, ..)` names no `fresh {name}` pool")))?;
            if !slice.get(j + 4).is_some_and(|n| n.is(",")) {
                return Err(Error::at(line, format!("write `fresh!({name}, EXPR)`")));
            }
            let close = close_delim(slice, j + 2)
                .ok_or_else(|| Error::at(line, "`fresh!(..)` is not closed"))?;
            let value = &slice[j + 5..close];
            if pool.uses_aux_state {
                handle_seq += 1;
                let tmp = format!("fresh_handle_{handle_seq}");
                prefix.extend(crate::lexer::lex(&format!("let {tmp}: {} = ", crate::lexer::render(&pool.ty)))?.into_iter().map(|mut t| {
                    t.line = line;
                    t
                }));
                prefix.extend(value.iter().cloned());
                prefix.push(tok(Kind::Punct, ";", line));
                prefix.extend(crate::lexer::lex("aux { assert!(!(")?.into_iter().map(|mut t| {
                    t.line = line;
                    t
                }));
                prefix.extend(pool.busy.iter().map(|tok| {
                    if tok.is("fresh_handle") {
                        Token { text: tmp.clone(), line, ..tok.clone() }
                    } else {
                        Token { line, ..tok.clone() }
                    }
                }));
                prefix.extend(crate::lexer::lex(&format!("), \"`{name}` handle is still live or held\"); }}"))?.into_iter().map(|mut t| {
                    t.line = line;
                    t
                }));
                rewritten.push(tok(Kind::Ident, &tmp, line));
            } else {
                let mut block = crate::lexer::lex(&format!("{{ let fresh_handle: {} = ", crate::lexer::render(&pool.ty)))?;
                block.extend(value.iter().cloned());
                block.extend(crate::lexer::lex("; assert!(!(")?);
                block.extend(pool.busy.iter().cloned());
                block.extend(crate::lexer::lex(&format!("), \"`{name}` handle is still live or held\"); fresh_handle }}"))?);
                rewritten.extend(block.into_iter().map(|mut t| {
                    t.line = line;
                    t
                }));
            }
            j = close + 1;
        }
        out.extend(prefix);
        out.extend(rewritten);
        i = stmt_end;
    }
    Ok(out)
}

/// Takes each `fresh NAME: T [in ..] [except ..];` out of `tokens`, discovers `Handle<NAME>`
/// places and message enums, rewrites `Handle<NAME>` to `T`, and expands each `fresh!(NAME, EXPR)`.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Pool>)> {
    if !tokens.iter().any(|t| t.is("fresh")) {
        return Ok((tokens, Vec::new()));
    }
    let mut kept = Vec::with_capacity(tokens.len());
    let mut pools: Vec<Pool> = Vec::new();
    let mut msg_variants: Vec<MsgVariant> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let at_start = i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "{" | "}");
        if at_start && t.is("fresh") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|n| n.is(":")) {
            let ParsedPool { name, ty, mut busy, except, mut uses_aux_state, line, next, listed } = parse_raw(&tokens, i)?;
            if pools.iter().any(|p| p.name == name) {
                return Err(Error::at(line, format!("a second `fresh {name}`")));
            }
            for (vname, info) in discover_handle_vars(&tokens, &name) {
                if !listed.contains(&vname) {
                    uses_aux_state |= info.is_shared;
                    push_or(&mut busy, line);
                    busy.extend(busy_clause(&vname, &info.shape, line)?);
                }
            }
            let found_msgs = discover_handle_msg_variants(&tokens, &name, &ty);
            let has_msg_tracker = !found_msgs.is_empty();
            if has_msg_tracker {
                uses_aux_state = true;
                push_or(&mut busy, line);
                busy.extend(crate::lexer::lex(&format!("fresh_msg_{name}.contains(&fresh_handle)"))?.into_iter().map(|mut t| {
                    t.line = line;
                    t
                }));
                msg_variants.extend(found_msgs);
            }
            if busy.is_empty() {
                return Err(Error::at(
                    line,
                    format!("`fresh {name}`: say where its handles live after `in`, or use `Handle<{name}>`"),
                ));
            }
            if let Some(except) = except {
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
            pools.push(Pool { name, ty, busy, uses_aux_state, has_msg_tracker, line });
            i = next;
            continue;
        }
        kept.push(t.clone());
        i += 1;
    }
    let pool_map: Vec<(String, Vec<Token>)> = pools.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
    let kept = replace_handle_types(kept, &pool_map);
    let mut kept = instrument_messages(kept, &msg_variants)?;
    let trackers: Vec<Token> = pools
        .iter()
        .filter(|p| p.has_msg_tracker)
        .flat_map(|p| {
            let text = format!("aux fresh_msg_{}: Vec<{}> = Vec::new();", p.name, crate::lexer::render(&p.ty));
            crate::lexer::lex(&text).unwrap_or_default().into_iter().map(|mut t| {
                t.line = p.line;
                t
            })
        })
        .collect();
    if !trackers.is_empty() {
        let insert_at = kept
            .iter()
            .position(|t| t.is("proc") || t.is("machine"))
            .unwrap_or(0);
        kept.splice(insert_at..insert_at, trackers);
    }
    let out = expand_fresh_calls(kept, &pools)?;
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

    #[test]
    fn handle_type_discovers_variables_option_and_shared_atomic_places() {
        let (tokens, pools) = read(
            "fresh Obj: u64 except 0;\nshared objs: [Handle<Obj>; 2] = [0; 2];\naux snap: Option<Handle<Obj>> = None;\nproc p { let k: u64 = fresh!(Obj, 1); store objs[0] = k; }",
        )
        .unwrap();
        let text = crate::lexer::render(&tokens);
        assert_eq!(pools.len(), 1);
        assert!(pools[0].uses_aux_state);
        assert!(!text.contains("Handle <"), "{text}");
        assert!(text.contains("shared objs : [ u64 ; 2 ]"), "{text}");
        assert!(text.contains("aux snap : Option < u64 >"), "{text}");
        assert!(text.contains("aux { assert !"), "{text}");
        assert!(text.contains("snap == Some ( fresh_handle_1 )"), "{text}");
    }

    #[test]
    fn handle_type_instruments_mailbox_enums_on_send_and_receive() {
        let (tokens, pools) = read(
            "fresh Key: u64 except 0;\nenum Msg { Put { k: Handle<Key> } }\nproc s { send to w: Msg::Put { k: fresh!(Key, 1) }; }\nproc w mailbox<Msg> { receive { Msg::Put { k } => { let _ = k; } } }",
        )
        .unwrap();
        let text = crate::lexer::render(&tokens);
        assert_eq!(pools.len(), 1);
        assert!(pools[0].has_msg_tracker);
        assert!(text.contains("aux fresh_msg_Key : Vec < u64 > = Vec :: new ( ) ;"), "{text}");
        assert!(text.contains("fresh_msg_Key . push ( fresh_send_1 )"), "{text}");
        assert!(text.contains("fresh_msg_Key . iter ( ) . position"), "{text}");
        assert!(text.contains("let fresh_handle_1 : u64 = 1 ;"), "{text}");
    }
}
