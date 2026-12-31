use std::collections::BTreeSet;

use crate::ast::{Program, Rhs, Stmt, StmtKind, Temporal, Tokens};
use crate::lexer::{lex, render, Kind, Token};
use crate::sugar::split_top;

pub(crate) fn is_int_ty(ty: &[Token]) -> bool {
    let s = render(ty);
    s == "Int" || s == "danger_rt::Int"
}

fn mentions_int(tokens: &[Token]) -> bool {
    tokens.iter().enumerate().any(|(i, t)| {
        t.kind == Kind::Ident
            && t.text == "Int"
            && (tokens.get(i + 1).is_some_and(|n| n.is("::"))
                || i > 0 && (tokens[i - 1].is("as") || tokens[i - 1].is(":")))
    })
}

pub(crate) fn uses_int(program: &Program) -> bool {
    if program.auxes.iter().any(|a| is_int_ty(&a.ty) || mentions_int(&a.init)) {
        return true;
    }
    let mut found = false;
    for proc in &program.procs {
        crate::ast::walk(&proc.body, &mut |s| match &s.kind {
            StmtKind::Aux(tokens) => found |= mentions_int(tokens),
            StmtKind::Let { aux: true, ty, rhs: Rhs::Expr(e), .. } => {
                found |= ty.as_ref().is_some_and(|t| is_int_ty(t)) || mentions_int(e);
            }
            _ => {}
        });
    }
    if found {
        return true;
    }
    program
        .invariants
        .iter()
        .chain(&program.lemmas)
        .chain(&program.transitions)
        .any(|c| mentions_int(&c.expr))
        || program.covers.iter().any(|c| mentions_int(&c.expr))
        || program.properties.iter().any(|p| mentions_int(p.formula.goal()))
}

pub(crate) fn rewrite(program: &mut Program) {
    if !uses_int(program) {
        return;
    }
    let int_globals: BTreeSet<String> = program
        .auxes
        .iter()
        .filter(|a| is_int_ty(&a.ty))
        .map(|a| a.name.clone())
        .collect();
    for a in &mut program.auxes {
        if is_int_ty(&a.ty) {
            let (rewritten, _) = rewrite_expr(&a.init, &int_globals, true, a.line);
            a.init = rewritten;
        } else if mentions_int(&a.init) {
            let (rewritten, _) = rewrite_expr(&a.init, &int_globals, false, a.line);
            a.init = rewritten;
        }
    }
    for proc in &mut program.procs {
        let mut locals = int_globals.clone();
        rewrite_block_stmts(&mut proc.body, &mut locals);
    }
    for claim in program.invariants.iter_mut().chain(&mut program.lemmas).chain(&mut program.transitions) {
        let line = claim.expr.first().map_or(1, |t| t.line);
        let (rewritten, _) = rewrite_expr(&claim.expr, &int_globals, false, line);
        claim.expr = rewritten;
    }
    for cover in &mut program.covers {
        let line = cover.expr.first().map_or(1, |t| t.line);
        let (rewritten, _) = rewrite_expr(&cover.expr, &int_globals, false, line);
        cover.expr = rewritten;
    }
    for prop in &mut program.properties {
        let line = prop.formula.goal().first().map_or(1, |t| t.line);
        rewrite_temporal(&mut prop.formula, &int_globals, line);
    }
}

fn rewrite_temporal(t: &mut Temporal, ints: &BTreeSet<String>, line: u32) {
    match t {
        Temporal::LeadsTo { p, q } => {
            *p = rewrite_expr(p, ints, false, line).0;
            *q = rewrite_expr(q, ints, false, line).0;
        }
        Temporal::AlwaysEventually { p } | Temporal::Eventually { p } | Temporal::EventuallyAlways { p } => {
            *p = rewrite_expr(p, ints, false, line).0;
        }
        Temporal::Within { formula, .. } | Temporal::WithinTicks { formula, .. } => {
            rewrite_temporal(formula, ints, line);
        }
    }
}

fn rewrite_block_stmts(stmts: &mut [Stmt], ints: &mut BTreeSet<String>) {
    for s in stmts {
        match &mut s.kind {
            StmtKind::Let { aux: true, name, ty, rhs: Rhs::Expr(e), .. } => {
                let want_int = ty.as_ref().is_some_and(|t| is_int_ty(t));
                let (rewritten, is_int) = rewrite_expr(e, ints, want_int, s.line);
                *e = rewritten;
                if want_int || is_int {
                    ints.insert(name.clone());
                } else {
                    ints.remove(name);
                }
            }
            StmtKind::Aux(tokens) => {
                *tokens = rewrite_stmt_tokens(tokens, ints, s.line);
            }
            StmtKind::If { then, otherwise, .. } => {
                let mut inner = ints.clone();
                rewrite_block_stmts(then, &mut inner);
                if let Some(o) = otherwise {
                    let mut inner_o = ints.clone();
                    rewrite_block_stmts(o, &mut inner_o);
                }
            }
            StmtKind::While { body, .. } | StmtKind::Loop { body } | StmtKind::For { body, .. } | StmtKind::Block(body) => {
                let mut inner = ints.clone();
                rewrite_block_stmts(body, &mut inner);
            }
            StmtKind::Match { arms, .. } => {
                for (_, body) in arms {
                    let mut inner = ints.clone();
                    rewrite_block_stmts(body, &mut inner);
                }
            }
            StmtKind::Lock { body, .. } => {
                let mut inner = ints.clone();
                rewrite_block_stmts(body, &mut inner);
            }
            StmtKind::Receive { arms, .. } => {
                for arm in arms {
                    let mut inner = ints.clone();
                    rewrite_block_stmts(&mut arm.body, &mut inner);
                }
            }
            _ => {}
        }
    }
}

fn toks(text: &str, line: u32) -> Tokens {
    lex(text)
        .unwrap_or_default()
        .into_iter()
        .map(|t| Token { line, ..t })
        .collect()
}

fn is_unsuffixed_int_lit(tokens: &[Token]) -> bool {
    tokens.len() == 1
        && tokens[0].kind == Kind::Literal
        && !tokens[0].text.is_empty()
        && tokens[0].text.bytes().all(|b| b.is_ascii_digit() || b == b'_')
}

fn is_neg_unsuffixed_int_lit(tokens: &[Token]) -> bool {
    tokens.len() == 2 && tokens[0].is("-") && is_unsuffixed_int_lit(&tokens[1..])
}

fn wrap_int(tokens: &[Token], is_int: bool, line: u32) -> Tokens {
    if is_int {
        return tokens.to_vec();
    }
    if is_unsuffixed_int_lit(tokens) {
        return toks(&format!("danger_rt::Int::new({})", tokens[0].text), line);
    }
    if is_neg_unsuffixed_int_lit(tokens) {
        return toks(&format!("danger_rt::Int::new(-{})", tokens[1].text), line);
    }
    let mut out = toks("danger_rt::Int::from(", line);
    out.extend(tokens.iter().cloned());
    out.extend(toks(")", line));
    out
}

fn rewrite_stmt_tokens(tokens: &[Token], ints: &mut BTreeSet<String>, line: u32) -> Tokens {
    let mut out = Vec::new();
    let mut start = 0usize;
    let mut depth = 0i32;
    let mut i = 0usize;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.is("(") || t.is("[") || t.is("{") {
            depth += 1;
        } else if t.is(")") || t.is("]") || t.is("}") {
            depth -= 1;
            if depth == 0 && t.is("}") && i + 1 == tokens.len() {
                let piece = &tokens[start..=i];
                out.extend(rewrite_one_stmt(piece, ints, line));
                start = i + 1;
                i += 1;
                continue;
            }
        } else if depth == 0 && t.is(";") {
            let piece = &tokens[start..i];
            if !piece.is_empty() {
                out.extend(rewrite_one_stmt(piece, ints, piece[0].line));
                out.push(t.clone());
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < tokens.len() {
        let piece = &tokens[start..];
        if !piece.is_empty() {
            out.extend(rewrite_one_stmt(piece, ints, piece[0].line));
        }
    }
    out
}

fn rewrite_one_stmt(tokens: &[Token], ints: &mut BTreeSet<String>, line: u32) -> Tokens {
    if tokens.first().is_some_and(|t| t.is("let")) {
        let mut idx = 1;
        let has_mut = tokens.get(idx).is_some_and(|t| t.is("mut"));
        if has_mut {
            idx += 1;
        }
        if let Some(name_tok) = tokens.get(idx).filter(|t| t.kind == Kind::Ident) {
            let name = name_tok.text.clone();
            if let Some(eq_pos) = find_top(tokens, &["="]) {
                let colon_pos = tokens[idx + 1..eq_pos].iter().position(|t| t.is(":")).map(|p| p + idx + 1);
                let want_int = colon_pos.is_some_and(|cp| is_int_ty(&tokens[cp + 1..eq_pos]));
                let rhs = &tokens[eq_pos + 1..];
                let (rw, is_int) = rewrite_expr(rhs, ints, want_int, line);
                if want_int || is_int {
                    ints.insert(name);
                } else {
                    ints.remove(&name);
                }
                let mut out = tokens[..=eq_pos].to_vec();
                out.extend(rw);
                return out;
            }
        }
    }
    if let Some(pos) = find_top(tokens, &["=", "+=", "-=", "*=", "/=", "%="]) {
        let lhs = &tokens[..pos];
        let op = &tokens[pos];
        let rhs = &tokens[pos + 1..];
        if lhs.len() == 1 && lhs[0].kind == Kind::Ident && ints.contains(&lhs[0].text) {
            let (rw, _) = rewrite_expr(rhs, ints, true, line);
            let mut out = lhs.to_vec();
            out.push(op.clone());
            out.extend(rw);
            return out;
        }
        let (rw, _) = rewrite_expr(rhs, ints, false, line);
        let mut out = lhs.to_vec();
        out.push(op.clone());
        out.extend(rw);
        return out;
    }
    rewrite_expr(tokens, ints, false, line).0
}

fn find_top(tokens: &[Token], ops: &[&str]) -> Option<usize> {
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate() {
        if t.is("(") || t.is("[") || t.is("{") {
            depth += 1;
        } else if t.is(")") || t.is("]") || t.is("}") {
            depth -= 1;
        } else if depth == 0 && t.kind == Kind::Punct && ops.contains(&t.text.as_str()) {
            return Some(i);
        }
    }
    None
}

fn split_top_ops<'a>(tokens: &'a [Token], ops: &[&str], skip_unary: bool) -> Vec<(&'a [Token], Option<&'a Token>)> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let mut last_op: Option<&'a Token> = None;
    for (i, t) in tokens.iter().enumerate() {
        if t.is("(") || t.is("[") || t.is("{") {
            depth += 1;
        } else if t.is(")") || t.is("]") || t.is("}") {
            depth -= 1;
        } else if depth == 0 && t.kind == Kind::Punct && ops.contains(&t.text.as_str()) {
            let is_unary = skip_unary
                && (i == start
                    || tokens.get(i - 1).is_some_and(|prev| {
                        prev.kind == Kind::Punct
                            && !matches!(prev.text.as_str(), ")" | "]" | "}")
                            || prev.is("return")
                            || prev.is("if")
                            || prev.is("else")
                            || prev.is("in")
                            || prev.is("as")
                    }));
            if is_unary {
                continue;
            }
            out.push((&tokens[start..i], last_op));
            last_op = Some(t);
            start = i + 1;
        }
    }
    if start < tokens.len() || !out.is_empty() {
        out.push((&tokens[start..], last_op));
    }
    out
}

fn parens(tokens: Tokens, line: u32) -> Tokens {
    let mut out = toks("(", line);
    out.extend(tokens);
    out.extend(toks(")", line));
    out
}

fn rewrite_expr(tokens: &[Token], ints: &BTreeSet<String>, coerce_to_int: bool, line: u32) -> (Tokens, bool) {
    let (rw, is_int) = rewrite_or(tokens, ints, line);
    if coerce_to_int {
        (wrap_int(&rw, is_int, line), true)
    } else {
        (rw, is_int)
    }
}

fn rewrite_or(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    let parts = split_top_ops(tokens, &["||"], false);
    if parts.len() > 1 {
        let mut out = Vec::new();
        for (part, op) in parts {
            if let Some(op) = op {
                out.push(op.clone());
            }
            out.extend(rewrite_and(part, ints, line).0);
        }
        return (out, false);
    }
    rewrite_and(tokens, ints, line)
}

fn rewrite_and(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    let parts = split_top_ops(tokens, &["&&"], false);
    if parts.len() > 1 {
        let mut out = Vec::new();
        for (part, op) in parts {
            if let Some(op) = op {
                out.push(op.clone());
            }
            out.extend(rewrite_cmp(part, ints, line).0);
        }
        return (out, false);
    }
    rewrite_cmp(tokens, ints, line)
}

fn looks_like_generic_angle(tokens: &[Token], pos: usize) -> bool {
    if !matches!(tokens[pos].text.as_str(), "<" | ">") {
        return false;
    }
    if tokens[pos].text == "<" {
        if pos > 0 && tokens[pos - 1].is("::") {
            return true;
        }
        if pos > 0 && tokens[pos - 1].kind == Kind::Ident && tokens[pos - 1].text.chars().next().is_some_and(char::is_uppercase) {
            return true;
        }
    }
    false
}

fn find_cmp_op(tokens: &[Token]) -> Option<usize> {
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate() {
        if t.is("(") || t.is("[") || t.is("{") {
            depth += 1;
        } else if t.is(")") || t.is("]") || t.is("}") {
            depth -= 1;
        } else if depth == 0 && t.kind == Kind::Punct && matches!(t.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
            if looks_like_generic_angle(tokens, i) {
                continue;
            }
            return Some(i);
        }
    }
    None
}

fn rewrite_cmp(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    if let Some(pos) = find_cmp_op(tokens) {
        let (l_rw, l_int) = rewrite_add(&tokens[..pos], ints, line);
        let (r_rw, r_int) = rewrite_add(&tokens[pos + 1..], ints, line);
        let mut out = Vec::new();
        if l_int || r_int {
            out.extend(wrap_int(&l_rw, l_int, line));
            out.push(tokens[pos].clone());
            out.extend(wrap_int(&r_rw, r_int, line));
        } else {
            out.extend(l_rw);
            out.push(tokens[pos].clone());
            out.extend(r_rw);
        }
        return (out, false);
    }
    rewrite_add(tokens, ints, line)
}

fn rewrite_add(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    let parts = split_top_ops(tokens, &["+", "-"], true);
    if parts.len() > 1 {
        let rewritten: Vec<(Tokens, bool, Option<&Token>)> = parts
            .into_iter()
            .map(|(part, op)| {
                let (rw, is_int) = rewrite_mul(part, ints, line);
                (rw, is_int, op)
            })
            .collect();
        let any_int = rewritten.iter().any(|(_, is_int, _)| *is_int);
        let mut out = Vec::new();
        for (rw, is_int, op) in rewritten {
            if let Some(op) = op {
                out.push(op.clone());
            }
            if any_int {
                out.extend(wrap_int(&rw, is_int, line));
            } else {
                out.extend(rw);
            }
        }
        return (if any_int { parens(out, line) } else { out }, any_int);
    }
    rewrite_mul(tokens, ints, line)
}

fn rewrite_mul(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    let parts = split_top_ops(tokens, &["*", "/", "%"], true);
    if parts.len() > 1 {
        let rewritten: Vec<(Tokens, bool, Option<&Token>)> = parts
            .into_iter()
            .map(|(part, op)| {
                let (rw, is_int) = rewrite_cast(part, ints, line);
                (rw, is_int, op)
            })
            .collect();
        let any_int = rewritten.iter().any(|(_, is_int, _)| *is_int);
        let mut out = Vec::new();
        for (rw, is_int, op) in rewritten {
            if let Some(op) = op {
                out.push(op.clone());
            }
            if any_int {
                out.extend(wrap_int(&rw, is_int, line));
            } else {
                out.extend(rw);
            }
        }
        return (if any_int { parens(out, line) } else { out }, any_int);
    }
    rewrite_cast(tokens, ints, line)
}

fn rewrite_cast(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate().rev() {
        if t.is(")") || t.is("]") || t.is("}") {
            depth += 1;
        } else if t.is("(") || t.is("[") || t.is("{") {
            depth -= 1;
        } else if depth == 0 && t.is("as") && i > 0 && is_int_ty(&tokens[i + 1..]) {
            let (lhs, is_int) = rewrite_cast(&tokens[..i], ints, line);
            return (wrap_int(&lhs, is_int, line), true);
        }
    }
    rewrite_unary(tokens, ints, line)
}

fn rewrite_unary(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    if tokens.len() > 1 && tokens[0].is("-") {
        let (inner, is_int) = rewrite_unary(&tokens[1..], ints, line);
        let mut out = vec![tokens[0].clone()];
        out.extend(inner);
        return (out, is_int);
    }
    if tokens.len() > 1 && (tokens[0].is("!") || tokens[0].is("*")) {
        let (inner, _) = rewrite_unary(&tokens[1..], ints, line);
        let mut out = vec![tokens[0].clone()];
        out.extend(inner);
        return (out, false);
    }
    if tokens.len() > 1 && tokens[0].is("&") {
        let mut idx = 1;
        if tokens.get(idx).is_some_and(|t| t.is("mut")) {
            idx += 1;
        }
        if tokens.len() == idx + 1 && tokens[idx].kind == Kind::Ident && ints.contains(&tokens[idx].text) {
            return (tokens.to_vec(), false);
        }
        let (inner, _) = rewrite_unary(&tokens[idx..], ints, line);
        let mut out = tokens[..idx].to_vec();
        out.extend(inner);
        return (out, false);
    }
    rewrite_primary(tokens, ints, line)
}

fn matching_close(tokens: &[Token], open: usize, left: &str, right: &str) -> Option<usize> {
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

fn rewrite_primary(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> (Tokens, bool) {
    if tokens.is_empty() {
        return (Vec::new(), false);
    }
    if tokens.len() == 1 && tokens[0].kind == Kind::Ident && ints.contains(&tokens[0].text) {
        let mut out = tokens.to_vec();
        out.extend(toks(".clone()", tokens[0].line));
        return (out, true);
    }
    if tokens[0].is("(") && matching_close(tokens, 0, "(", ")") == Some(tokens.len() - 1) {
        let (inner, is_int) = rewrite_expr(&tokens[1..tokens.len() - 1], ints, false, line);
        let mut out = vec![tokens[0].clone()];
        out.extend(inner);
        out.push(tokens[tokens.len() - 1].clone());
        return (out, is_int);
    }
    if tokens[0].is("{") && matching_close(tokens, 0, "{", "}") == Some(tokens.len() - 1) {
        let mut inner_ints = ints.clone();
        let inner = rewrite_stmt_tokens(&tokens[1..tokens.len() - 1], &mut inner_ints, line);
        let mut out = vec![tokens[0].clone()];
        out.extend(inner);
        out.push(tokens[tokens.len() - 1].clone());
        return (out, false);
    }
    if tokens[0].is("if") {
        return (rewrite_if(tokens, ints, line), false);
    }
    if let Some(open) = tokens.iter().position(|t| t.is("(")) {
        if matching_close(tokens, open, "(", ")") == Some(tokens.len() - 1) {
            let head = render(&tokens[..open]);
            if matches!(head.as_str(), "Int::zero" | "danger_rt::Int::zero") {
                return (toks("danger_rt::Int::zero()", line), true);
            }
            if matches!(head.as_str(), "Int::new" | "danger_rt::Int::new") {
                let mut out = toks("danger_rt::Int::new(", line);
                out.extend(tokens[open + 1..tokens.len() - 1].iter().cloned());
                out.extend(toks(")", line));
                return (out, true);
            }
            if matches!(head.as_str(), "Int::from" | "danger_rt::Int::from") {
                let inner = &tokens[open + 1..tokens.len() - 1];
                let (rw, is_int) = rewrite_expr(inner, ints, false, line);
                return (wrap_int(&rw, is_int, line), true);
            }
            let is_fmt_macro = tokens.get(open.saturating_sub(1)).is_some_and(|t| t.is("!"));
            let skip = usize::from(
                is_fmt_macro
                    && matches!(
                        tokens.get(open.saturating_sub(2)).map(|t| t.text.as_str()),
                        Some("log" | "println" | "eprintln" | "print" | "eprint" | "panic")
                    ),
            );
            let args = split_top(&tokens[open + 1..tokens.len() - 1], ",");
            let mut out = tokens[..=open].to_vec();
            for (idx, arg) in args.iter().enumerate() {
                if idx > 0 {
                    out.extend(toks(",", line));
                }
                if idx < skip || arg.len() == 1 && arg[0].kind == Kind::Literal && arg[0].text.starts_with('"') {
                    out.extend(arg.iter().cloned());
                } else {
                    out.extend(rewrite_expr(arg, ints, false, line).0);
                }
            }
            out.push(tokens[tokens.len() - 1].clone());
            return (out, false);
        }
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.is("(") {
            if let Some(close) = matching_close(tokens, i, "(", ")") {
                out.push(t.clone());
                let inner = &tokens[i + 1..close];
                let args = split_top(inner, ",");
                for (idx, arg) in args.iter().enumerate() {
                    if idx > 0 {
                        out.extend(toks(",", t.line));
                    }
                    out.extend(rewrite_expr(arg, ints, false, t.line).0);
                }
                out.push(tokens[close].clone());
                i = close + 1;
                continue;
            }
        }
        if t.is("{") {
            if let Some(close) = matching_close(tokens, i, "{", "}") {
                out.push(t.clone());
                let mut inner_ints = ints.clone();
                out.extend(rewrite_stmt_tokens(&tokens[i + 1..close], &mut inner_ints, t.line));
                out.push(tokens[close].clone());
                i = close + 1;
                continue;
            }
        }
        if t.kind == Kind::Ident
            && ints.contains(&t.text)
            && (i == 0 || (!tokens[i - 1].is(".") && !tokens[i - 1].is("::")))
            && !tokens.get(i + 1).is_some_and(|n| n.is("(") || n.is("::") || n.is("."))
        {
            out.push(t.clone());
            out.extend(toks(".clone()", t.line));
            i += 1;
            continue;
        }
        out.push(t.clone());
        i += 1;
    }
    (out, false)
}

fn rewrite_if(tokens: &[Token], ints: &BTreeSet<String>, line: u32) -> Tokens {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if tokens[i].is("if") {
            out.push(tokens[i].clone());
            i += 1;
            let Some(brace) = tokens[i..].iter().position(|t| t.is("{")).map(|p| i + p) else {
                out.extend(tokens[i..].iter().cloned());
                break;
            };
            out.extend(rewrite_expr(&tokens[i..brace], ints, false, line).0);
            if let Some(close) = matching_close(tokens, brace, "{", "}") {
                out.push(tokens[brace].clone());
                let mut inner = ints.clone();
                out.extend(rewrite_stmt_tokens(&tokens[brace + 1..close], &mut inner, line));
                out.push(tokens[close].clone());
                i = close + 1;
                continue;
            }
        } else if tokens[i].is("else") && tokens.get(i + 1).is_some_and(|t| t.is("{")) {
            out.push(tokens[i].clone());
            let brace = i + 1;
            if let Some(close) = matching_close(tokens, brace, "{", "}") {
                out.push(tokens[brace].clone());
                let mut inner = ints.clone();
                out.extend(rewrite_stmt_tokens(&tokens[brace + 1..close], &mut inner, line));
                out.push(tokens[close].clone());
                i = close + 1;
                continue;
            }
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out
}
