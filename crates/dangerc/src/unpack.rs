//! A `let` that takes a tuple apart, as one `let` for each name, where a later step reads a name.
//!
//! The model keeps locals by name and type, and a pattern has neither. `let (a, b): (A, B) = E;`
//! becomes a `let` of the whole tuple and one for each part. The tuple is emptied again in the same
//! step, so no state holds it.

use crate::ast::{Proc, Program, Rhs, Stmt, StmtKind};
use crate::lexer::{render, Token};
use crate::sugar::{split_top, toks};

/// What the name of such a tuple starts with.
pub const WHOLE: &str = "__dg_tuple_";

pub fn tuples(program: &mut Program) {
    let mut made = 0;
    for Proc { body, .. } in &mut program.procs {
        apart(body, &mut made);
    }
}

fn apart(stmts: &mut Vec<Stmt>, made: &mut usize) {
    let mut i = 0;
    while i < stmts.len() {
        if crate::sema::read_later(stmts, i).is_some() {
            if let Some(parts) = parts(&stmts[i], &format!("{WHOLE}{made}")) {
                *made += 1;
                let count = parts.len();
                stmts.splice(i..=i, parts);
                i += count;
                continue;
            }
        }
        for child in stmts[i].children_mut() {
            apart(child, made);
        }
        i += 1;
    }
}

fn parts(s: &Stmt, whole: &str) -> Option<Vec<Stmt>> {
    let StmtKind::Rust(tokens) = &s.kind else { return None };
    let pattern = crate::rename::let_pattern(tokens)?;
    let rest = tokens.get(1 + pattern.len()..)?;
    let equals = rest.iter().position(|t| t.is("="))?;
    let ty = rest.get(1..equals)?;
    let value = rest.get(equals + 1..rest.len() - 1)?;
    let mut names = Vec::new();
    named(pattern, ty, whole.to_owned(), &mut names)?;
    let stmt = |kind| Stmt { line: s.line, source: s.source.clone(), kind };
    let bind = |name: &str, mutable, ty: &[Token], rhs: Vec<Token>| {
        stmt(StmtKind::Let { name: name.to_owned(), ty: Some(ty.to_vec()), mutable, aux: false, rhs: Rhs::Expr(rhs) })
    };
    let mut out = vec![bind(whole, true, ty, value.to_vec())];
    out.extend(names.iter().map(|(name, mutable, ty, path)| bind(name, *mutable, ty, toks(path, s.line))));
    out.push(stmt(StmtKind::Rust(toks(&format!("{whole} = Default::default();"), s.line))));
    Some(out)
}

type Named<'t> = (&'t str, bool, &'t [Token], String);

/// Each name in a pattern of tuples, whether it is `mut`, its type, and where the value of `at` holds it.
fn named<'t>(pattern: &'t [Token], ty: &'t [Token], at: String, out: &mut Vec<Named<'t>>) -> Option<()> {
    let (mutable, name) = match pattern {
        [m, name] if m.is("mut") => (true, name),
        [name] => (false, name),
        _ => {
            let inside = |t: &'t [Token]| t.get(1..t.len().checked_sub(1)?).filter(|_| t[0].is("("));
            let (pattern, ty) = (inside(pattern)?, inside(ty)?);
            let of = |all: &'t [Token]| -> Vec<&'t [Token]> {
                let mut from = 0;
                let mut parts = Vec::new();
                for part in split_top(all, ",") {
                    parts.push(&all[from..from + part.len()]);
                    from += part.len() + 1;
                }
                parts.retain(|p| !p.is_empty());
                parts
            };
            let (names, types) = (of(pattern), of(ty));
            if names.len() != types.len() {
                return None;
            }
            for (k, (name, ty)) in names.into_iter().zip(types).enumerate() {
                named(name, ty, format!("({at}).{k}"), out)?;
            }
            return Some(());
        }
    };
    let plain = name.is_ident() && name.text.starts_with(|c: char| c.is_lowercase() || c == '_');
    if name.is("_") {
        return Some(());
    }
    (plain && !render(ty).contains('&')).then(|| out.push((&name.text, mutable, ty, at)))
}
