use std::collections::BTreeSet;

use crate::ast::{Action, Deprecation, Fairness, Spec, Tokens, Var};
use crate::diag::{Error, Result};
use crate::lexer::{render, Token};
use crate::sugar::{split_top, toks};

const OPT_KEYWORDS: &[&str] = &[
    "rounds",
    "partial_sync",
    "lossy_before_gst",
    "authenticated",
    "byzantine",
    "forge",
];

const RESERVED_MSG_NAMES: &[&str] = &["from", "to", "round", "age", "idx"];

struct MailboxDecl {
    name: String,
    msg: String,
    ty: Tokens,
    peers: u64,
    capacity: u64,
    rounds: Option<Tokens>,
    partial_sync: Option<Tokens>,
    lossy_before_gst: bool,
    authenticated: bool,
    byzantine: Option<Tokens>,
    forge: Option<Tokens>,
    body: Tokens,
    line: u32,
}

#[derive(Default)]
pub(super) struct Network {
    items: Vec<MailboxDecl>,
}

fn parse_pos_u64(tok: Option<&Token>, label: &str, line: u32) -> Result<u64> {
    let n = tok
        .and_then(|t| parse_int_lit(&t.text))
        .filter(|&n| n > 0)
        .ok_or_else(|| Error::at(line, format!("network {label} needs a positive integer")))?;
    Ok(n)
}

fn parse_int_lit(text: &str) -> Option<u64> {
    let clean = text.replace('_', "");
    for suffix in ["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize"] {
        if let Some(stem) = clean.strip_suffix(suffix) {
            return stem.parse::<u64>().ok();
        }
    }
    clean.parse::<u64>().ok()
}

fn single_int_lit(tokens: &[Token]) -> Option<u64> {
    if tokens.len() == 1 {
        parse_int_lit(&tokens[0].text)
    } else {
        None
    }
}

fn closing(tokens: &[Token], open: usize, left: &str, right: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        if t.is(left) {
            depth += 1;
        } else if t.is(right) {
            depth -= 1;
            if depth == 0 {
                return Some(k);
            }
        }
    }
    None
}

fn parse_opt_expr(tokens: &[Token], at: &mut usize, label: &str, line: u32) -> Result<Tokens> {
    let start = *at;
    let mut depth = 0i32;
    while let Some(t) = tokens.get(*at) {
        if t.is("(") || t.is("[") || t.is("{") {
            if depth == 0 && t.is("{") {
                break;
            }
            depth += 1;
        } else if t.is(")") || t.is("]") || t.is("}") {
            if depth == 0 {
                break;
            }
            depth -= 1;
        } else if depth == 0 && OPT_KEYWORDS.contains(&t.text.as_str()) {
            break;
        }
        *at += 1;
    }
    if *at == start {
        return Err(Error::at(line, format!("network `{label}` needs an expression")));
    }
    Ok(tokens[start..*at].to_vec())
}

fn split_args(inner: &[Token]) -> Vec<Vec<Token>> {
    if inner.is_empty() {
        Vec::new()
    } else {
        split_top(inner, ",")
    }
}

fn rewrite_calls(tokens: &[Token], items: &[MailboxDecl], deprecations: &mut Vec<Deprecation>) -> Result<Tokens> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let qualified = i > 0 && (tokens[i - 1].is(".") || tokens[i - 1].is("::"));
        if !qualified && t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is(".")) && tokens.get(i + 2).is_some_and(Token::is_ident) {
            if let Some(m) = items.iter().find(|m| m.name == t.text) {
                let member = tokens[i + 2].text.as_str();
                let name = &m.name;
                if tokens.get(i + 3).is_some_and(|n| n.is("(")) {
                    let close = closing(tokens, i + 3, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                    let args = split_args(&tokens[i + 4..close]);
                    let expanded = match member {
                        "send" => expand_send(m, &args, items, deprecations, t.line, &format!("{name}.send"))?,
                        "can_send" => {
                            if !args.is_empty() {
                                return Err(Error::at(t.line, format!("`{name}.can_send()` takes no arguments")));
                            }
                            format!("({name}_pending.len() < {})", m.capacity)
                        }
                        "has_pending" => {
                            if !args.is_empty() {
                                return Err(Error::at(t.line, format!("`{name}.has_pending()` takes no arguments")));
                            }
                            format!("(!{name}_pending.is_empty())")
                        }
                        "max_age" => {
                            if !args.is_empty() {
                                return Err(Error::at(t.line, format!("`{name}.max_age()` takes no arguments")));
                            }
                            format!("({name}_pending.iter().map(|__p| __p.4).max().unwrap_or(0u64))")
                        }
                        "is_faulty" => {
                            if m.byzantine.is_none() {
                                return Err(Error::at(t.line, format!("`{name}.is_faulty(..)` requires `byzantine` on network `{name}`")));
                            }
                            if args.len() != 1 {
                                return Err(Error::at(t.line, format!("`{name}.is_faulty(id)` expects 1 argument, found {}", args.len())));
                            }
                            let id_arg = render(&rewrite_calls(&args[0], items, deprecations)?);
                            format!("(({name}_faulty & (1u64 << (({id_arg}) as u64))) != 0)")
                        }
                        "faulty_count" => {
                            if m.byzantine.is_none() {
                                return Err(Error::at(t.line, format!("`{name}.faulty_count()` requires `byzantine` on network `{name}`")));
                            }
                            if !args.is_empty() {
                                return Err(Error::at(t.line, format!("`{name}.faulty_count()` takes no arguments")));
                            }
                            format!("({name}_faulty.count_ones())")
                        }
                        other => {
                            return Err(Error::at(
                                t.line,
                                format!("unknown network method `{name}.{other}()`: expected send, can_send, has_pending, max_age, is_faulty, or faulty_count"),
                            ));
                        }
                    };
                    out.extend(toks(&expanded, t.line));
                    i = close + 1;
                    continue;
                }
                let field = match member {
                    "pending" => format!("{name}_pending"),
                    "stable" if m.partial_sync.is_some() => format!("{name}_stable"),
                    "stable" => return Err(Error::at(t.line, format!("`{name}.stable` requires `partial_sync` on network `{name}`"))),
                    "faulty" if m.byzantine.is_some() => format!("{name}_faulty"),
                    "faulty" => return Err(Error::at(t.line, format!("`{name}.faulty` requires `byzantine` on network `{name}`"))),
                    "dropped" if m.lossy_before_gst => format!("{name}_dropped"),
                    "dropped" => return Err(Error::at(t.line, format!("`{name}.dropped` requires `lossy_before_gst` on network `{name}`"))),
                    other => {
                        return Err(Error::at(
                            t.line,
                            format!("unknown network member `{name}.{other}`: expected send, can_send, has_pending, max_age, is_faulty, faulty_count, pending, stable, faulty, or dropped"),
                        ));
                    }
                };
                out.extend(toks(&field, t.line));
                i += 3;
                continue;
            }
        }
        if !qualified && t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is("(")) {
            if let Some(m) = items.iter().find(|m| t.text == format!("send_{}", m.name)) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                let args = split_args(&tokens[i + 2..close]);
                let name = &m.name;
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("send_{name}(..)"),
                    replacement: format!("{name}.send(..)"),
                    message: format!("`send_{name}(..)` is deprecated; write `{name}.send(..)`"),
                });
                let stmt = expand_send(m, &args, items, deprecations, t.line, &format!("send_{name}"))?;
                out.extend(toks(&stmt, t.line));
                i = close + 1;
                continue;
            }
            if let Some(m) = items.iter().find(|m| t.text == format!("can_send_{}", m.name)) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                if close != i + 2 {
                    return Err(Error::at(t.line, format!("`can_send_{}()` takes no arguments", m.name)));
                }
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("can_send_{}()", m.name),
                    replacement: format!("{}.can_send()", m.name),
                    message: format!("`can_send_{}()` is deprecated; write `{}.can_send()`", m.name, m.name),
                });
                let expr = format!("({}_pending.len() < {})", m.name, m.capacity);
                out.extend(toks(&expr, t.line));
                i = close + 1;
                continue;
            }
            if let Some(m) = items.iter().find(|m| t.text == format!("has_pending_{}", m.name)) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                if close != i + 2 {
                    return Err(Error::at(t.line, format!("`has_pending_{}()` takes no arguments", m.name)));
                }
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("has_pending_{}()", m.name),
                    replacement: format!("{}.has_pending()", m.name),
                    message: format!("`has_pending_{}()` is deprecated; write `{}.has_pending()`", m.name, m.name),
                });
                let expr = format!("(!{}_pending.is_empty())", m.name);
                out.extend(toks(&expr, t.line));
                i = close + 1;
                continue;
            }
            if let Some(m) = items.iter().find(|m| t.text == format!("max_age_{}", m.name)) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                if close != i + 2 {
                    return Err(Error::at(t.line, format!("`max_age_{}()` takes no arguments", m.name)));
                }
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("max_age_{}()", m.name),
                    replacement: format!("{}.max_age()", m.name),
                    message: format!("`max_age_{}()` is deprecated; write `{}.max_age()`", m.name, m.name),
                });
                let expr = format!("({}_pending.iter().map(|__p| __p.4).max().unwrap_or(0u64))", m.name);
                out.extend(toks(&expr, t.line));
                i = close + 1;
                continue;
            }
            if let Some(m) = items.iter().find(|m| t.text == format!("is_faulty_{}", m.name)) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                if m.byzantine.is_none() {
                    return Err(Error::at(t.line, format!("`is_faulty_{}(..)` requires `byzantine` on network `{}`", m.name, m.name)));
                }
                let args = split_args(&tokens[i + 2..close]);
                if args.len() != 1 {
                    return Err(Error::at(t.line, format!("`is_faulty_{}(id)` expects 1 argument, found {}", m.name, args.len())));
                }
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("is_faulty_{}(..)", m.name),
                    replacement: format!("{}.is_faulty(..)", m.name),
                    message: format!("`is_faulty_{}(..)` is deprecated; write `{}.is_faulty(..)`", m.name, m.name),
                });
                let id_arg = render(&rewrite_calls(&args[0], items, deprecations)?);
                let expr = format!("(({}_faulty & (1u64 << (({id_arg}) as u64))) != 0)", m.name);
                out.extend(toks(&expr, t.line));
                i = close + 1;
                continue;
            }
            if let Some(m) = items.iter().find(|m| t.text == format!("faulty_count_{}", m.name)) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                if m.byzantine.is_none() {
                    return Err(Error::at(t.line, format!("`faulty_count_{}()` requires `byzantine` on network `{}`", m.name, m.name)));
                }
                if close != i + 2 {
                    return Err(Error::at(t.line, format!("`faulty_count_{}()` takes no arguments", m.name)));
                }
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("faulty_count_{}()", m.name),
                    replacement: format!("{}.faulty_count()", m.name),
                    message: format!("`faulty_count_{}()` is deprecated; write `{}.faulty_count()`", m.name, m.name),
                });
                let expr = format!("({}_faulty.count_ones())", m.name);
                out.extend(toks(&expr, t.line));
                i = close + 1;
                continue;
            }
        }
        if !qualified && t.is_ident() {
            for m in items {
                let name = &m.name;
                let replacement = if t.text == format!("{name}_pending") {
                    Some(format!("{name}.pending"))
                } else if m.partial_sync.is_some() && t.text == format!("{name}_stable") {
                    Some(format!("{name}.stable"))
                } else if m.byzantine.is_some() && t.text == format!("{name}_faulty") {
                    Some(format!("{name}.faulty"))
                } else if m.lossy_before_gst && t.text == format!("{name}_dropped") {
                    Some(format!("{name}.dropped"))
                } else {
                    None
                };
                if let Some(rep) = replacement {
                    deprecations.push(Deprecation {
                        line: t.line,
                        old: t.text.clone(),
                        replacement: rep.clone(),
                        message: format!("`{}` is deprecated; write `{rep}`", t.text),
                    });
                    break;
                }
            }
        }
        out.push(t.clone());
        i += 1;
    }
    Ok(out)
}

fn expand_send(
    m: &MailboxDecl,
    args: &[Vec<Token>],
    items: &[MailboxDecl],
    deprecations: &mut Vec<Deprecation>,
    line: u32,
    label: &str,
) -> Result<String> {
    let ty_s = render(&m.ty);
    let name = &m.name;
    let cap = m.capacity;
    if let Some(rounds) = &m.rounds {
        if args.len() != 4 {
            return Err(Error::at(
                line,
                format!("`{label}(round, from, to, msg)` expects 4 arguments, found {}", args.len()),
            ));
        }
        let r_arg = render(&rewrite_calls(&args[0], items, deprecations)?);
        let f_arg = render(&rewrite_calls(&args[1], items, deprecations)?);
        let t_arg = render(&rewrite_calls(&args[2], items, deprecations)?);
        let m_arg = render(&rewrite_calls(&args[3], items, deprecations)?);
        let r_s = render(rounds);
        Ok(format!(
            "{{ let __r: u64 = ({r_arg}) as u64; if __r < (({r_s}) as u64) && {name}_pending.len() < {cap} {{ let __pkt: (u64, u64, u64, {ty_s}, u64) = (__r, ({f_arg}) as u64, ({t_arg}) as u64, ({m_arg}), 0u64); let __pos = {name}_pending.partition_point(|__x| *__x < __pkt); {name}_pending.insert(__pos, __pkt); }} }}"
        ))
    } else {
        if args.len() != 3 {
            return Err(Error::at(
                line,
                format!("`{label}(from, to, msg)` expects 3 arguments, found {}", args.len()),
            ));
        }
        let f_arg = render(&rewrite_calls(&args[0], items, deprecations)?);
        let t_arg = render(&rewrite_calls(&args[1], items, deprecations)?);
        let m_arg = render(&rewrite_calls(&args[2], items, deprecations)?);
        Ok(format!(
            "{{ if {name}_pending.len() < {cap} {{ let __pkt: (u64, u64, u64, {ty_s}, u64) = (0u64, ({f_arg}) as u64, ({t_arg}) as u64, ({m_arg}), 0u64); let __pos = {name}_pending.partition_point(|__x| *__x < __pkt); {name}_pending.insert(__pos, __pkt); }} }}"
        ))
    }
}

impl Network {
    pub(super) fn parse(&mut self, tokens: &[Token], at: &mut usize, line: u32) -> Result<()> {
        let bad = |why: &str| {
            Error::at(
                line,
                format!(
                    "{why}: expected `network NAME(msg: Type, peers N, capacity C) [rounds R] [partial_sync DELTA] [lossy_before_gst] [authenticated] [byzantine F [forge in DOMAIN]] {{ .. }}`"
                ),
            )
        };
        let name = tokens
            .get(*at)
            .filter(|t| t.is_ident())
            .ok_or_else(|| bad("missing network name"))?
            .text
            .clone();
        *at += 1;
        if !tokens.get(*at).is_some_and(|t| t.is("(")) {
            return Err(bad("expected `(`"));
        }
        let close = closing(tokens, *at, "(", ")").ok_or_else(|| bad("unclosed `(`"))?;
        let inside = &tokens[*at + 1..close];
        *at = close + 1;
        let parts = split_top(inside, ",");
        let [first, second, third] = parts.as_slice() else {
            return Err(bad("expected `(msg: Type, peers N, capacity C)`"));
        };
        let colon = first
            .iter()
            .position(|t| t.is(":"))
            .ok_or_else(|| bad("expected `msg: Type`"))?;
        let [msg_tok] = &first[..colon] else {
            return Err(bad("expected single message binding before `:`"));
        };
        let ty = first[colon + 1..].to_vec();
        if !msg_tok.is_ident() || ty.is_empty() {
            return Err(bad("expected `msg: Type`"));
        }
        if RESERVED_MSG_NAMES.contains(&msg_tok.text.as_str()) {
            return Err(Error::at(
                line,
                format!("network message binding `{}` is reserved; avoid `from`, `to`, `round`, `age`, `idx`", msg_tok.text),
            ));
        }
        let [peers_kw, peers_val] = second.as_slice() else {
            return Err(bad("expected `peers N`"));
        };
        if !peers_kw.is("peers") {
            return Err(bad("expected `peers N`"));
        }
        let peers = parse_pos_u64(Some(peers_val), "peers", line)?;
        if peers > 64 {
            return Err(Error::at(line, format!("network `peers` must be in 1..=64, found {peers}")));
        }
        let [cap_kw, cap_val] = third.as_slice() else {
            return Err(bad("expected `capacity C`"));
        };
        if !cap_kw.is("capacity") {
            return Err(bad("expected `capacity C`"));
        }
        let capacity = parse_pos_u64(Some(cap_val), "capacity", line)?;

        let mut rounds: Option<Tokens> = None;
        let mut partial_sync: Option<Tokens> = None;
        let mut lossy_before_gst = false;
        let mut authenticated = false;
        let mut byzantine: Option<Tokens> = None;
        let mut forge: Option<Tokens> = None;
        while tokens.get(*at).is_some_and(|t| !t.is("{")) {
            let opt_line = tokens[*at].line;
            match tokens[*at].text.as_str() {
                "rounds" => {
                    if rounds.is_some() {
                        return Err(Error::at(opt_line, format!("duplicate `rounds` on network `{name}`")));
                    }
                    *at += 1;
                    let expr = parse_opt_expr(tokens, at, "rounds", opt_line)?;
                    if single_int_lit(&expr) == Some(0) {
                        return Err(Error::at(opt_line, "network `rounds` must be positive"));
                    }
                    rounds = Some(expr);
                }
                "partial_sync" => {
                    if partial_sync.is_some() {
                        return Err(Error::at(opt_line, format!("duplicate `partial_sync` on network `{name}`")));
                    }
                    *at += 1;
                    let expr = parse_opt_expr(tokens, at, "partial_sync", opt_line)?;
                    if single_int_lit(&expr) == Some(0) {
                        return Err(Error::at(opt_line, "network `partial_sync` delay must be positive"));
                    }
                    partial_sync = Some(expr);
                }
                "lossy_before_gst" => {
                    if lossy_before_gst {
                        return Err(Error::at(opt_line, format!("duplicate `lossy_before_gst` on network `{name}`")));
                    }
                    *at += 1;
                    lossy_before_gst = true;
                }
                "authenticated" => {
                    if authenticated {
                        return Err(Error::at(opt_line, format!("duplicate `authenticated` on network `{name}`")));
                    }
                    *at += 1;
                    authenticated = true;
                }
                "byzantine" => {
                    if byzantine.is_some() {
                        return Err(Error::at(opt_line, format!("duplicate `byzantine` on network `{name}`")));
                    }
                    *at += 1;
                    let expr = parse_opt_expr(tokens, at, "byzantine", opt_line)?;
                    if let Some(f) = single_int_lit(&expr) {
                        if f > peers {
                            return Err(Error::at(
                                opt_line,
                                format!("network `byzantine` budget {f} exceeds `peers` ({peers})"),
                            ));
                        }
                    }
                    byzantine = Some(expr);
                }
                "forge" => {
                    if forge.is_some() {
                        return Err(Error::at(opt_line, format!("duplicate `forge` on network `{name}`")));
                    }
                    *at += 1;
                    if !tokens.get(*at).is_some_and(|t| t.is("in")) {
                        return Err(bad("expected `forge in DOMAIN`"));
                    }
                    *at += 1;
                    let expr = parse_opt_expr(tokens, at, "forge in DOMAIN", opt_line)?;
                    forge = Some(expr);
                }
                other => return Err(bad(&format!("unexpected `{other}` in network header"))),
            }
        }
        if lossy_before_gst && partial_sync.is_none() {
            return Err(Error::at(line, "`lossy_before_gst` requires `partial_sync`"));
        }
        if forge.is_some() && byzantine.is_none() {
            return Err(Error::at(line, "`forge` requires `byzantine`"));
        }
        if !tokens.get(*at).is_some_and(|t| t.is("{")) {
            return Err(bad("expected `{`"));
        }
        let body_close = closing(tokens, *at, "{", "}").ok_or_else(|| bad("unclosed `{`"))?;
        let body = tokens[*at + 1..body_close].to_vec();
        *at = body_close + 1;

        self.items.push(MailboxDecl {
            name,
            msg: msg_tok.text.clone(),
            ty,
            peers,
            capacity,
            rounds,
            partial_sync,
            lossy_before_gst,
            authenticated,
            byzantine,
            forge,
            body,
            line,
        });
        Ok(())
    }

    pub(super) fn lower(&self, spec: &mut Spec, deprecations: &mut Vec<Deprecation>) -> Result<()> {
        if self.items.is_empty() {
            return Ok(());
        }
        let mut seen = BTreeSet::new();
        let mut existing_vars: BTreeSet<String> = spec.vars.iter().map(|v| v.name.clone()).collect();
        let mut existing_actions: BTreeSet<String> = spec.actions.iter().map(|a| a.name.clone()).collect();
        for m in &self.items {
            if !seen.insert(m.name.as_str()) {
                return Err(Error::at(m.line, format!("duplicate network `{}` in `spec {}`", m.name, spec.name)));
            }
        }
        for action in &mut spec.actions {
            for (_, dom) in &mut action.params {
                *dom = rewrite_calls(dom, &self.items, deprecations)?;
            }
            if let Some(guard) = &mut action.guard {
                *guard = rewrite_calls(guard, &self.items, deprecations)?;
            }
            action.body = rewrite_calls(&action.body, &self.items, deprecations)?;
        }
        for inv in spec.invariants.iter_mut().chain(&mut spec.lemmas).chain(&mut spec.covers) {
            inv.expr = rewrite_calls(&inv.expr, &self.items, deprecations)?;
        }
        for prop in &mut spec.properties {
            for part in prop.formula.parts_mut() {
                *part = rewrite_calls(part, &self.items, deprecations)?;
            }
        }
        let mut push_var = |spec: &mut Spec, name: String, ty: &str, init: &str, line: u32| -> Result<()> {
            if !existing_vars.insert(name.clone()) {
                return Err(Error::at(line, format!("network generated variable `{name}` collides with an existing var")));
            }
            spec.vars.push(Var { name, ty: toks(ty, line), init: toks(init, line) });
            Ok(())
        };
        let mut push_action = |spec: &mut Spec, action: Action| -> Result<()> {
            if !existing_actions.insert(action.name.clone()) {
                return Err(Error::at(
                    action.line,
                    format!("network generated action `{}` collides with an existing action", action.name),
                ));
            }
            spec.actions.push(action);
            Ok(())
        };

        for m in &self.items {
            let name = &m.name;
            let ty_s = render(&m.ty);
            let pending = format!("{name}_pending");
            push_var(
                spec,
                pending.clone(),
                &format!("Vec<(u64, u64, u64, {ty_s}, u64)>"),
                "Vec::new()",
                m.line,
            )?;
            let stable = format!("{name}_stable");
            if m.partial_sync.is_some() {
                push_var(spec, stable.clone(), "bool", "false", m.line)?;
            }
            let dropped = format!("{name}_dropped");
            if m.lossy_before_gst {
                push_var(spec, dropped.clone(), "bool", "false", m.line)?;
            }
            let faulty = format!("{name}_faulty");
            if m.byzantine.is_some() {
                push_var(spec, faulty.clone(), "u64", "0", m.line)?;
            }

            if let Some(delta) = &m.partial_sync {
                let delta_s = render(delta);
                push_action(
                    spec,
                    Action {
                        name: format!("{name}_gst"),
                        fair: Some(Fairness::Weak),
                        params: Vec::new(),
                        types: Vec::new(),
                        guard: Some(toks(&format!("!{stable}"), m.line)),
                        split: Vec::new(),
                        body: toks(&format!("{stable} = true;"), m.line),
                        line: m.line,
                    },
                )?;
                push_action(
                    spec,
                    Action {
                        name: format!("{name}_tick"),
                        fair: Some(Fairness::Weak),
                        params: Vec::new(),
                        types: Vec::new(),
                        guard: Some(toks(
                            &format!(
                                "{stable} && !{pending}.is_empty() && {pending}.iter().all(|__p| __p.4 < (({delta_s}) as u64))"
                            ),
                            m.line,
                        )),
                        split: Vec::new(),
                        body: toks(
                            &format!("for __p in {pending}.iter_mut() {{ __p.4 += 1; }} {pending}.sort();"),
                            m.line,
                        ),
                        line: m.line,
                    },
                )?;
            }

            if m.lossy_before_gst {
                push_action(
                    spec,
                    Action {
                        name: format!("{name}_drop"),
                        fair: None,
                        params: vec![("idx".into(), toks(&format!("0..{pending}.len()"), m.line))],
                        types: vec![Some(toks("usize", m.line))],
                        guard: Some(toks(&format!("!{stable}"), m.line)),
                        split: Vec::new(),
                        body: toks(&format!("let _ = {pending}.remove(idx); {dropped} = true;"), m.line),
                        line: m.line,
                    },
                )?;
            }

            if let Some(budget) = &m.byzantine {
                let budget_s = render(budget);
                push_action(
                    spec,
                    Action {
                        name: format!("{name}_corrupt"),
                        fair: None,
                        params: vec![("id".into(), toks(&format!("0..{}u64", m.peers), m.line))],
                        types: vec![Some(toks("u64", m.line))],
                        guard: Some(toks(
                            &format!(
                                "({faulty} & (1u64 << id)) == 0 && ({faulty} | (1u64 << id)).count_ones() <= (({budget_s}) as u32)"
                            ),
                            m.line,
                        )),
                        split: Vec::new(),
                        body: toks(&format!("{faulty} |= 1u64 << id;"), m.line),
                        line: m.line,
                    },
                )?;
            }

            if let Some(domain) = &m.forge {
                let domain_s = render(domain);
                let auth_guard = if m.authenticated {
                    format!("({faulty} & (1u64 << from)) != 0")
                } else {
                    format!("{faulty} != 0")
                };
                let (params, types, round_expr) = if let Some(rounds) = &m.rounds {
                    let r_s = render(rounds);
                    (
                        vec![
                            ("round".into(), toks(&format!("0..(({r_s}) as u64)"), m.line)),
                            ("from".into(), toks(&format!("0..{}u64", m.peers), m.line)),
                            ("to".into(), toks(&format!("0..{}u64", m.peers), m.line)),
                            (m.msg.clone(), toks(&domain_s, m.line)),
                        ],
                        vec![
                            Some(toks("u64", m.line)),
                            Some(toks("u64", m.line)),
                            Some(toks("u64", m.line)),
                            Some(m.ty.clone()),
                        ],
                        "round",
                    )
                } else {
                    (
                        vec![
                            ("from".into(), toks(&format!("0..{}u64", m.peers), m.line)),
                            ("to".into(), toks(&format!("0..{}u64", m.peers), m.line)),
                            (m.msg.clone(), toks(&domain_s, m.line)),
                        ],
                        vec![
                            Some(toks("u64", m.line)),
                            Some(toks("u64", m.line)),
                            Some(m.ty.clone()),
                        ],
                        "0u64",
                    )
                };
                let msg_name = &m.msg;
                let guard = format!(
                    "{auth_guard} && {pending}.len() < {} && !{pending}.iter().any(|__p| __p.0 == {round_expr} && __p.1 == from && __p.2 == to && __p.3 == {msg_name})",
                    m.capacity
                );
                let body = format!(
                    "let __pkt: (u64, u64, u64, {ty_s}, u64) = ({round_expr}, from, to, {msg_name}, 0u64); let __pos = {pending}.partition_point(|__x| *__x < __pkt); {pending}.insert(__pos, __pkt);"
                );
                push_action(
                    spec,
                    Action {
                        name: format!("{name}_forge"),
                        fair: None,
                        params,
                        types,
                        guard: Some(toks(&guard, m.line)),
                        split: Vec::new(),
                        body: toks(&body, m.line),
                        line: m.line,
                    },
                )?;
            }

            let deliver_guard = m.partial_sync.as_ref().map(|delta| {
                let delta_s = render(delta);
                toks(
                    &format!(
                        "!{stable} || {pending}.iter().all(|__p| __p.4 < (({delta_s}) as u64)) || {pending}[idx].4 >= (({delta_s}) as u64)"
                    ),
                    m.line,
                )
            });
            let rewritten_body = rewrite_calls(&m.body, &self.items, deprecations)?;
            let deliver_body = format!(
                "let (round, from, to, {msg}, age): (u64, u64, u64, {ty_s}, u64) = {pending}.remove(idx); let _ = (round, from, to, &{msg}, age); {{ {} }}",
                render(&rewritten_body),
                msg = m.msg
            );
            push_action(
                spec,
                Action {
                    name: format!("{name}_deliver"),
                    fair: Some(Fairness::Weak),
                    params: vec![("idx".into(), toks(&format!("0..{pending}.len()"), m.line))],
                    types: vec![Some(toks("usize", m.line))],
                    guard: deliver_guard,
                    split: Vec::new(),
                    body: toks(&deliver_body, m.line),
                    line: m.line,
                },
            )?;
        }
        Ok(())
    }
}
