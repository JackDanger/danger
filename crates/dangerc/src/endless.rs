//! A copy of a program whose loops may stop at any turn, so that a search of it covers every value of
//! the params that only say how often they turn.
//!
//! A counter such as `round` in `round += 1; if round > ROUNDS { break; }` keeps a program from having
//! finitely many states, though nothing else reads it. The copy leaves the counter out and chooses
//! freely wherever a condition reads it. Each run of the program, with any value of `ROUNDS`, is then a
//! run of the copy that takes the same steps: the statements left out touch no shared word and cannot
//! panic, and the choice may always go as the condition did. So what no state of the copy breaks, and
//! where no process of the copy panics or waits for ever, holds of the program for every value. What a run
//! must do at last does not carry over, since the copy may go round for ever, nor does what the counter
//! itself may overflow.

use std::collections::BTreeSet;

use crate::ast::{Op, Proc, Program, Rhs, Stmt, StmtKind, Tokens};
use crate::lexer::{Kind, Token};
use crate::sugar::toks;

type Names = BTreeSet<String>;

pub struct Endless {
    pub program: Program,
    /// The params that the copy does not read: the search covers every value of them.
    pub free: Vec<String>,
}

/// The copy, unless it would cover nothing more than the program does.
pub fn endless(program: &Program) -> Option<Endless> {
    let explored = [program.specs.len(), program.refinements.len(), program.monitors.len(), program.recoveries.len(), program.contracts.len(), program.bindings.len()];
    if explored != [0; 6] || program.unwinds || program.procs.iter().any(|p| p.may_panic) {
        return None;
    }
    let params: Names = program.params.iter().map(|p| p.name.clone()).collect();
    let mut claimed = Names::new();
    for claim in program.invariants.iter().chain(&program.transitions).chain(&program.lemmas) {
        claimed.extend(mentions(&claim.expr));
    }
    let mut copy = program.clone();
    let mut fresh = 0;
    for proc in &mut copy.procs {
        let counters = counters(proc, &params, &claimed);
        if !counters.is_empty() {
            rewrite(&mut proc.body, &counters, &mut fresh);
        }
    }
    copy.properties.clear();
    copy.fairness.clear();
    let read = reads(&copy);
    let free: Vec<String> = params.into_iter().filter(|p| !read.contains(p)).collect();
    (fresh > 0 && !free.is_empty()).then_some(Endless { program: copy, free })
}

/// Every word that the code names, also one in a string, which a macro may read as code.
fn mentions(tokens: &[Token]) -> impl Iterator<Item = String> + '_ {
    tokens.iter().flat_map(|t| t.text.split(|c: char| !(c.is_alphanumeric() || c == '_'))).filter(|w| !w.is_empty()).map(str::to_owned)
}

/// The words that the program names anywhere but in its model blocks and in what is written of its runs.
fn reads(program: &Program) -> Names {
    let mut out = Names::new();
    for item in &program.rust_items {
        out.extend(mentions(&item.body));
        out.extend(item.module_source.iter().flat_map(|s| s.split(|c: char| !(c.is_alphanumeric() || c == '_'))).map(str::to_owned));
    }
    for s in &program.shared {
        out.extend(format!("{s:?}").split(|c: char| !(c.is_alphanumeric() || c == '_')).map(str::to_owned));
    }
    for a in &program.auxes {
        out.extend(mentions(&a.ty).chain(mentions(&a.init)));
    }
    for p in &program.params {
        out.extend(mentions(&p.value));
    }
    for claim in program.invariants.iter().chain(&program.transitions).chain(&program.lemmas) {
        out.extend(mentions(&claim.expr));
    }
    for p in &program.procs {
        out.extend(p.index.iter().flat_map(|(_, lo, hi)| mentions(lo).chain(mentions(hi))));
        out.extend(p.mailbox.iter().flat_map(|m| mentions(&m.message)));
        crate::ast::walk(&p.body, &mut |s| {
            s.tokens().into_iter().for_each(|t| out.extend(mentions(t)));
            if let StmtKind::Let { ty: Some(ty), .. } = &s.kind {
                out.extend(mentions(ty));
            }
        });
    }
    out
}

/// Whether `tokens` compute a number or a truth from names and literals alone, so that leaving them out
/// changes nothing: a sum may overflow, and nothing else can go wrong.
fn plain(tokens: &[Token]) -> bool {
    const OPS: [&str; 18] = ["+", "-", "*", "<", "<=", ">", ">=", "==", "!=", "&&", "||", "!", "&", "|", "^", "(", ")", "as"];
    const WORDS: [&str; 7] = ["let", "if", "match", "loop", "while", "return", "unsafe"];
    !tokens.is_empty()
        && tokens.iter().enumerate().all(|(k, t)| {
            let called = tokens.get(k + 1).is_some_and(|next| ["(", "[", "{", "!", "::", "."].iter().any(|op| next.is(op)));
            let number = t.kind != Kind::Literal && t.text.starts_with(|c: char| c.is_ascii_digit()) || t.kind == Kind::Literal && !t.text.contains(['"', '\'']);
            number || OPS.iter().any(|op| t.is(op)) || t.is_ident() && !called && !WORDS.iter().any(|w| t.is(w))
        })
}

/// A range between two plain ends, as `0..ROUNDS`.
fn range(tokens: &[Token]) -> bool {
    let ends = crate::sugar::split_top(tokens, "..");
    matches!(ends.as_slice(), [lo, hi] if plain(lo) && plain(hi))
}

/// `NAME = VALUE;` or `NAME += VALUE;`, and the like.
fn assigned(tokens: &[Token]) -> Option<(&str, &[Token])> {
    const ASSIGNS: [&str; 7] = ["=", "+=", "-=", "*=", "&=", "|=", "^="];
    let end = tokens.len() - usize::from(tokens.last().is_some_and(|t| t.is(";")));
    match tokens.get(..end)? {
        [name, op, value @ ..] if name.is_ident() && ASSIGNS.iter().any(|a| op.is(a)) && plain(value) => Some((&name.text, value)),
        _ => None,
    }
}

/// The locals that count towards a param and that nothing but their own statements and the conditions
/// of the process read.
fn counters(proc: &Proc, params: &Names, claimed: &Names) -> Names {
    let (mut found, mut grows, mut compared) = (Names::new(), Names::new(), Vec::new());
    crate::ast::walk(&proc.body, &mut |s| match &s.kind {
        StmtKind::Let { name, rhs: Rhs::Expr(value), .. } if plain(value) => drop(found.insert(name.clone())),
        StmtKind::For { var, iter, .. } if range(iter) => {
            found.insert(var.clone());
            grows.insert(var.clone());
            compared.push(mentions(iter).chain([var.clone()]).collect::<Names>());
        }
        StmtKind::Rust(tokens) => {
            if let Some((name, value)) = assigned(tokens) {
                if !tokens[1].is("=") || mentions(value).any(|w| w == name) {
                    grows.insert(name.to_owned());
                }
            }
        }
        StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => compared.push(mentions(cond).collect()),
        _ => {}
    });
    let towards = |name: &String| compared.iter().any(|c| c.contains(name) && !c.is_disjoint(params));
    found.retain(|name| grows.contains(name) && towards(name) && !claimed.contains(name) && proc.index.as_ref().is_none_or(|(k, ..)| k != name));
    loop {
        let mut kept = found.clone();
        let mut lose = |words: &mut dyn Iterator<Item = String>| words.for_each(|w| _ = kept.remove(&w));
        crate::ast::walk(&proc.body, &mut |s| match &s.kind {
            StmtKind::Let { name, rhs: Rhs::Expr(value), .. } if found.contains(name) && plain(value) => {}
            StmtKind::Rust(tokens) if assigned(tokens).is_some_and(|(name, _)| found.contains(name)) => {}
            StmtKind::If { cond, .. } | StmtKind::While { cond, .. } if plain(cond) => {}
            StmtKind::For { var, iter, .. } if found.contains(var) && range(iter) => {}
            kind => {
                if let StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } | StmtKind::For { var: name, .. } | StmtKind::Lock { guard: name, .. } = kind {
                    lose(&mut std::iter::once(name.clone()));
                }
                s.tokens().into_iter().for_each(|t| lose(&mut mentions(t)));
            }
        });
        if kept == found {
            return kept;
        }
        found = kept;
    }
}

/// Leaves the statements of the `counters` out and chooses where a condition reads one.
fn rewrite(body: &mut Vec<Stmt>, counters: &Names, fresh: &mut usize) {
    let counts = |tokens: &[Token]| mentions(tokens).any(|w| counters.contains(&w));
    for mut s in std::mem::take(body) {
        for child in s.children_mut() {
            rewrite(child, counters, fresh);
        }
        let line = s.line;
        let mut choice = || {
            *fresh += 1;
            let name = format!("__dg_turn_{fresh}");
            let kind = StmtKind::Let { name: name.clone(), ty: Some(toks("u64", line)), mutable: false, aux: false, rhs: Rhs::Op(Op::Choose(toks("0..2", line))) };
            (Stmt { line, source: format!("let {name}: u64 = choose(0..2);"), kind }, toks(&format!("{name} == 1"), line))
        };
        let leave = |cond: Tokens| Stmt {
            line,
            source: "break;".into(),
            kind: StmtKind::If { cond, then: vec![Stmt { line, source: "break;".into(), kind: StmtKind::Break }], otherwise: None },
        };
        match &mut s.kind {
            StmtKind::Let { name, rhs: Rhs::Expr(_), .. } if counters.contains(name) => continue,
            StmtKind::Rust(tokens) if assigned(tokens).is_some_and(|(name, _)| counters.contains(name)) => continue,
            StmtKind::If { cond, .. } if counts(cond) => {
                let (chosen, now) = choice();
                body.push(chosen);
                *cond = now;
            }
            StmtKind::While { body: inner, cond } if counts(cond) => {
                let (chosen, now) = choice();
                let turn = [chosen, leave(now)].into_iter().chain(std::mem::take(inner)).collect();
                s.kind = StmtKind::Loop { body: turn };
            }
            StmtKind::For { var, body: inner, .. } if counters.contains(var) => {
                let (chosen, now) = choice();
                let turn = [chosen, leave(now)].into_iter().chain(std::mem::take(inner)).collect();
                s.kind = StmtKind::Loop { body: turn };
            }
            _ => {}
        }
        body.push(s);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(body: &str) -> Option<Endless> {
        let source = format!("param N: u8 = 2; param K: u8 = 2; shared x: u8 = 0; proc p {{ {body} }} invariant i: x < 9;");
        endless(&crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap())
    }

    fn free(body: &str) -> Vec<String> {
        read(body).map(|e| e.free).unwrap_or_default()
    }

    #[test]
    fn a_counter_that_only_ends_a_loop_is_left_out() {
        let ways = [
            "let mut r: u8 = 0; loop { r += 1; if r > N { break; } store x = 1; }",
            "let mut r: u8 = 0; while r < N { store x = 1; r += 1; }",
            "for r in 0..N { store x = 1; }",
            "let mut r: u8 = 0; loop { r = r + 1; if r > N { break; } store x = K; }",
        ];
        for (k, way) in ways.iter().enumerate() {
            let expected: &[&str] = if k == 3 { &["N"] } else { &["K", "N"] };
            assert_eq!(free(way), expected, "{way}");
        }
    }

    #[test]
    fn a_counter_that_anything_else_reads_stays() {
        for body in [
            "for r in 0..N { store x = r; }",
            "for r in 0..N { store x = 1; assert!(r < 5); }",
            "for r in 0..N { let a = load x; if a == r { store x = 1; } let b = r + a; store x = b; }",
            "let mut r: u8 = 0; loop { r += 1; if r > N { break; } store x = 10 / r; }",
            "let mut r: u8 = 0; while r < N { let mut q: u8 = 0; q = q + r; r += 1; store x = q; }",
        ] {
            assert_eq!(free(body), Vec::<String>::new(), "{body}");
        }
    }

    #[test]
    fn a_program_without_such_a_counter_has_no_copy() {
        assert!(read("store x = 1;").is_none());
        assert!(read("let a = load x; if a < N { store x = 1; }").is_none());
    }
}
