use std::collections::BTreeSet;

use crate::ast::*;
use crate::lexer::{render, Kind, Token};
use crate::sugar::{split_top, toks};

fn opens(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), "(" | "[" | "{")
}

fn closes(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), ")" | "]" | "}")
}

/// The index just past the group that opens at `tokens[open]`.
pub fn group_end(tokens: &[Token], open: usize) -> usize {
    let mut depth = 0;
    for (i, t) in tokens.iter().enumerate().skip(open) {
        if opens(t) {
            depth += 1;
        } else if closes(t) {
            depth -= 1;
            if depth == 0 {
                return i + 1;
            }
        }
    }
    tokens.len()
}

/// The names a pattern may bind. A name the pattern only mentions, such as a `const`, is included,
/// so a caller must be safe when a name is not really bound.
pub fn binders(pattern: &[Token]) -> Vec<String> {
    let mut names = Vec::new();
    for (i, t) in pattern.iter().enumerate() {
        if !t.is_ident()
            || matches!(
                t.text.as_str(),
                "_" | "ref" | "mut" | "true" | "false" | "None" | "box"
            )
        {
            continue;
        }
        let before = i.checked_sub(1).map(|j| pattern[j].text.as_str());
        let after = pattern.get(i + 1).map(|n| n.text.as_str());
        if before == Some("::") || matches!(after, Some("::" | "(" | "{" | "!" | ":")) {
            continue;
        }
        if !names.contains(&t.text) {
            names.push(t.text.clone());
        }
    }
    names
}

/// Splits a `match` arm's head into its pattern and its guard.
pub fn arm_parts(head: &[Token]) -> (Tokens, Option<Tokens>) {
    let mut parts = split_top(head, "if");
    let pattern = parts.remove(0);
    if parts.is_empty() {
        return (pattern, None);
    }
    let guard = head[pattern.len() + 1..].to_vec();
    (pattern, Some(guard))
}

/// The pattern of a `let` that binds more than one plain name, up to its type or its value.
pub fn let_pattern(tokens: &[Token]) -> Option<&[Token]> {
    if !tokens.first().is_some_and(|t| t.is("let")) {
        return None;
    }
    let mut i = 1;
    while i < tokens.len() && !tokens[i].is("=") && !tokens[i].is(":") {
        i = if opens(&tokens[i]) {
            group_end(tokens, i)
        } else {
            i + 1
        };
    }
    Some(&tokens[1..i])
}

/// How an expression leaves the statement it is in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Leaves {
    Loop,
    Process,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Frame {
    Plain,
    Loop,
    Function,
}

/// Whether Rust code leaves its statement through a `break`, `continue`, `return` or `?` that no
/// loop or closure inside it catches, with the token that does.
pub fn leaves(tokens: &[Token]) -> Option<(Leaves, &Token)> {
    let mut frames = vec![(Frame::Plain, false)];
    let mut typed_closure = false;
    let mut found = None;
    for (i, t) in tokens.iter().enumerate() {
        if opens(t) {
            let top = frames.last_mut().unwrap();
            let after_closure_head = i > 0 && (tokens[i - 1].is("|") || tokens[i - 1].is("||"));
            let frame = if !t.is("{") {
                Frame::Plain
            } else if std::mem::take(&mut top.1) {
                Frame::Loop
            } else if after_closure_head || std::mem::take(&mut typed_closure) {
                Frame::Function
            } else {
                Frame::Plain
            };
            frames.push((frame, false));
            continue;
        }
        if closes(t) {
            if frames.len() > 1 {
                frames.pop();
            }
            continue;
        }
        typed_closure |= t.is("->");
        if t.is("loop") || t.is("while") || t.is("for") {
            frames.last_mut().unwrap().1 = true;
        } else if t.is("break") || t.is("continue") {
            if !frames
                .iter()
                .rev()
                .take_while(|(f, _)| *f != Frame::Function)
                .any(|(f, _)| *f == Frame::Loop)
            {
                found = found.or(Some((Leaves::Loop, t)));
            }
        } else if (t.is("return") || t.is("?"))
            && !frames.iter().any(|(f, _)| *f == Frame::Function)
        {
            return Some((Leaves::Process, t));
        }
    }
    found
}

/// Which argument of a formatting macro is its format string.
fn format_argument(name: &str) -> Option<usize> {
    Some(match name {
        "println" | "eprintln" | "print" | "eprint" | "format" | "format_args" | "panic"
        | "log" | "unreachable" | "todo" | "unimplemented" => 0,
        "assert" | "debug_assert" | "write" | "writeln" => 1,
        "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne" => 2,
        _ => return None,
    })
}

/// The indices of the string literals that are format strings, whose `{name}` reads a variable.
fn format_strings(tokens: &[Token]) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    for (i, t) in tokens.iter().enumerate() {
        let Some(position) = format_argument(&t.text).filter(|_| t.is_ident()) else {
            continue;
        };
        if !(tokens.get(i + 1).is_some_and(|n| n.is("!")) && tokens.get(i + 2).is_some_and(opens)) {
            continue;
        }
        let end = group_end(tokens, i + 2) - 1;
        let mut argument = 0;
        let mut k = i + 3;
        while k < end {
            if argument == position {
                if tokens[k].kind == Kind::Literal && tokens[k].text.contains('"') {
                    found.insert(k);
                }
                break;
            }
            if tokens[k].is(",") {
                argument += 1;
            }
            k = if opens(&tokens[k]) {
                group_end(tokens, k)
            } else {
                k + 1
            };
        }
    }
    found
}

fn rename_captures(text: &str, from: &str, to: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('{') {
        out.push_str(&rest[..=at]);
        rest = &rest[at + 1..];
        if let Some(escaped) = rest.strip_prefix('{') {
            out.push('{');
            rest = escaped;
            continue;
        }
        if let Some(after) = rest.strip_prefix(from) {
            if after.starts_with('}') || after.starts_with(':') {
                out.push_str(to);
                rest = after;
            }
        }
        let end = rest.find('}').unwrap_or(rest.len());
        out.push_str(&rest[..end].replace(&format!("{from}$"), &format!("{to}$")));
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

/// Whether the brace at `open` opens a struct's fields rather than a block.
fn opens_fields(tokens: &[Token], open: usize) -> bool {
    let Some(first) = tokens.get(open + 1).filter(|t| t.is_ident()) else {
        return false;
    };
    let Some(second) = tokens.get(open + 2) else {
        return false;
    };
    if second.is(":") || second.is(",") {
        return true;
    }
    if !second.is("}") || first.is("_") {
        return false;
    }
    let named = open > 0
        && tokens[open - 1].is_ident()
        && tokens[open - 1]
            .text
            .starts_with(|c: char| c.is_uppercase());
    let head = tokens[..open]
        .iter()
        .rev()
        .take_while(|t| !matches!(t.text.as_str(), ";" | "{" | "}" | "=>" | "="))
        .any(|t| matches!(t.text.as_str(), "if" | "while" | "for" | "match" | "in"));
    named && !head
}

/// Replaces the variable `from` by `to`, leaving fields, methods, paths, labels and macros of that
/// name alone. Every binding of the name in `tokens` is renamed with its uses.
pub fn rename(tokens: &[Token], from: &str, to: &str) -> Tokens {
    let formats = format_strings(tokens);
    let mut out = Vec::with_capacity(tokens.len());
    let mut fields: Vec<bool> = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        if opens(t) {
            fields.push(t.is("{") && opens_fields(tokens, i));
        } else if closes(t) {
            fields.pop();
        }
        if formats.contains(&i) {
            out.push(Token {
                text: rename_captures(&t.text, from, to),
                ..t.clone()
            });
            continue;
        }
        let before = i.checked_sub(1).map(|j| tokens[j].text.as_str());
        let after = tokens.get(i + 1).map(|n| n.text.as_str());
        let variable = t.is_ident()
            && t.text == from
            && !matches!(before, Some("." | "::" | "label" | "goto" | "fn"))
            && !matches!(after, Some("::"))
            && !(after == Some("!") && tokens.get(i + 2).is_some_and(opens));
        if !variable {
            out.push(t.clone());
            continue;
        }
        let renamed = Token {
            text: to.to_string(),
            ..t.clone()
        };
        let field = fields.last() == Some(&true) && matches!(before, Some("{" | ","));
        match after {
            Some(":") if field => out.push(t.clone()),
            Some("," | "}") if field => {
                out.push(t.clone());
                out.push(Token {
                    kind: Kind::Punct,
                    text: ":".into(),
                    line: t.line,
                });
                out.push(renamed);
            }
            _ => out.push(renamed),
        }
    }
    out
}

fn rename_name(name: &mut String, from: &str, to: &str) {
    if name == from {
        *name = to.to_string();
    }
}

fn rename_stmts(stmts: &mut [Stmt], from: &str, to: &str) {
    for s in stmts {
        for tokens in s.tokens_mut() {
            *tokens = rename(tokens, from, to);
        }
        if let Some(Op::Load {
            until: Some((name, _)),
            ..
        }) = s.op_mut()
        {
            rename_name(name, from, to);
        }
        match &mut s.kind {
            StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } => {
                rename_name(name, from, to)
            }
            StmtKind::Lock { guard, .. } => rename_name(guard, from, to),
            StmtKind::For { var, .. } => *var = render(&rename(&toks(var, s.line), from, to)),
            StmtKind::Receive { arms, .. } => {
                for from_name in arms.iter_mut().filter_map(|a| a.from.as_mut()) {
                    rename_name(from_name, from, to);
                }
            }
            _ => {}
        }
        for child in s.children_mut() {
            rename_stmts(child, from, to);
        }
    }
}

fn names_in(stmts: &[Stmt]) -> BTreeSet<String> {
    let mut used = BTreeSet::new();
    walk(stmts, &mut |s| {
        for tokens in s.tokens() {
            used.extend(
                tokens
                    .iter()
                    .filter(|t| t.is_ident())
                    .map(|t| t.text.clone()),
            );
        }
        match &s.kind {
            StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } => {
                drop(used.insert(name.clone()))
            }
            StmtKind::Lock { guard, .. } => drop(used.insert(guard.clone())),
            StmtKind::For { var, .. } => used.extend(binders(&toks(var, s.line))),
            _ => {}
        }
    });
    used
}

pub fn unused_name(base: &str, used: &mut BTreeSet<String>) -> String {
    let mut n = 2;
    while used.contains(&format!("{base}__{n}")) {
        n += 1;
    }
    let name = format!("{base}__{n}");
    used.insert(name.clone());
    name
}

/// Gives an inner local that shadows an outer one its own name. The model keeps a process's locals
/// in one flat record, where the inner binding would otherwise overwrite the outer. A name an arm
/// binds is also kept apart from every `let` of the process, because induction reads a local by the
/// one `let` that names it.
pub fn unshadow(proc: &mut Proc) {
    let mut used = names_in(&proc.body);
    let outer: BTreeSet<String> = proc.index.iter().map(|(var, _, _)| var.clone()).collect();
    used.extend(outer.iter().cloned());
    let mut lets = BTreeSet::new();
    walk(&proc.body, &mut |s| {
        if let StmtKind::Let { name, .. } = &s.kind {
            lets.insert(name.clone());
        }
    });
    unshadow_block(&mut proc.body, &outer, &lets, &mut used, true);
}

fn unshadow_block(
    stmts: &mut [Stmt],
    outer: &BTreeSet<String>,
    lets: &BTreeSet<String>,
    used: &mut BTreeSet<String>,
    lowered: bool,
) {
    let mut visible = outer.clone();
    for i in 0..stmts.len() {
        let (before, rest) = stmts.split_at_mut(i + 1);
        let s = &mut before[i];
        let children_lowered = lowered && s.needs_lowering();
        match &mut s.kind {
            StmtKind::Let { name, aux, .. } => {
                if outer.contains(name) && (lowered || *aux) {
                    let fresh = unused_name(name, used);
                    rename_stmts(rest, name, &fresh);
                    *name = fresh;
                }
                visible.insert(name.clone());
            }
            StmtKind::For { var, body, .. } if children_lowered && visible.contains(var) => {
                let fresh = unused_name(var, used);
                rename_stmts(body, var, &fresh);
                *var = fresh;
            }
            StmtKind::Rust(tokens) => {
                if let Some(pattern) = let_pattern(tokens) {
                    visible.extend(binders(pattern));
                }
            }
            _ => {}
        }
        let inner = |names: Vec<String>| -> BTreeSet<String> {
            visible.iter().cloned().chain(names).collect()
        };
        match &mut s.kind {
            StmtKind::For { var, body, .. } => unshadow_block(
                body,
                &inner(binders(&toks(var, s.line))),
                lets,
                used,
                children_lowered,
            ),
            StmtKind::Lock { guard, body, .. } => unshadow_block(
                body,
                &inner(vec![guard.clone()]),
                lets,
                used,
                children_lowered,
            ),
            StmtKind::Match { arms, .. } => {
                for (pattern, body) in arms {
                    for name in binders(&arm_parts(pattern).0)
                        .into_iter()
                        .filter(|n| children_lowered && (visible.contains(n) || lets.contains(n)))
                    {
                        let fresh = unused_name(&name, used);
                        *pattern = rename(pattern, &name, &fresh);
                        rename_stmts(body, &name, &fresh);
                    }
                    unshadow_block(
                        body,
                        &inner(binders(&arm_parts(pattern).0)),
                        lets,
                        used,
                        children_lowered,
                    );
                }
            }
            StmtKind::Receive { arms, timeout, .. } => {
                for arm in arms {
                    let names = binders(&arm.pattern)
                        .into_iter()
                        .chain(arm.from.clone())
                        .collect();
                    unshadow_block(&mut arm.body, &inner(names), lets, used, children_lowered);
                }
                if let Some(timeout) = timeout {
                    unshadow_block(&mut timeout.body, &visible, lets, used, children_lowered);
                }
            }
            _ => {
                for child in s.children_mut() {
                    unshadow_block(child, &visible, lets, used, children_lowered);
                }
            }
        }
    }
}
