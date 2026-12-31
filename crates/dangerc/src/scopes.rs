//! Which locals a process can forget when the block that declares them ends. The checker keeps every
//! local that lives across a step in its state, so one that no code can read again would keep
//! states apart that behave the same.

use std::collections::BTreeSet;

use crate::ast::*;
use crate::audit::breaks::asks;

/// The statements of a block. The two sides of a break that an audit made are part of the block
/// that they stand in.
fn flat<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a Stmt>) {
    for s in stmts {
        match &s.kind {
            StmtKind::If { cond, then, otherwise } if asks(cond) => {
                flat(then, out);
                flat(otherwise.as_deref().unwrap_or(&[]), out);
            }
            _ => out.push(s),
        }
    }
}

fn declares<'a>(s: &'a Stmt, out: &mut BTreeSet<&'a str>) {
    match &s.kind {
        StmtKind::Let { name, .. } => drop(out.insert(name)),
        StmtKind::For { var, .. } => drop(out.insert(var)),
        _ => {}
    }
}

/// The locals that are declared inside a statement, at any depth.
pub fn inside(s: &Stmt) -> BTreeSet<&str> {
    let mut names = BTreeSet::new();
    collect(s, &mut names);
    names
}

fn collect<'a>(s: &'a Stmt, out: &mut BTreeSet<&'a str>) {
    declares(s, out);
    for child in s.children() {
        child.iter().for_each(|s| collect(s, out));
    }
}

/// Whether every use of the name lies in the block that declares it, and no block declares it again
/// inside another that does.
fn kept_in(stmts: &[Stmt], name: &str, mut declared: bool) -> bool {
    let mut all = Vec::new();
    flat(stmts, &mut all);
    let mut fresh = false;
    for s in all {
        let is = |other: &str| other == name;
        let set = match &s.kind {
            StmtKind::Assign { name, .. } => is(name),
            StmtKind::Lock { guard, .. } => is(guard),
            StmtKind::Receive { arms, .. } => arms.iter().any(|a| a.from.as_deref().is_some_and(is)),
            _ => false,
        };
        let used = set || s.tokens().into_iter().flatten().any(|t| t.names().any(is));
        if used && !declared {
            return false;
        }
        match &s.kind {
            StmtKind::Let { name, .. } if is(name) => {
                if declared && !fresh {
                    return false;
                }
                (declared, fresh) = (true, true);
            }
            StmtKind::For { var, body, .. } if is(var) => {
                if declared || !kept_in(body, name, true) {
                    return false;
                }
            }
            _ => {
                if !s.children().into_iter().all(|child| kept_in(child, name, declared)) {
                    return false;
                }
            }
        }
    }
    true
}

/// The locals of a process that nothing reads once the block that declares them has ended.
pub fn forgettable(body: &[Stmt], claimed: &BTreeSet<String>) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    body.iter().for_each(|s| collect(s, &mut names));
    names.into_iter().filter(|name| !claimed.contains(*name) && kept_in(body, name, false)).map(str::to_string).collect()
}

/// Every name that a claim or a constraint contains.
pub fn claimed(program: &Program, constraints: &[Tokens]) -> BTreeSet<String> {
    let claims = program
        .invariants
        .iter()
        .chain(&program.transitions)
        .chain(&program.lemmas)
        .map(|i| &i.expr)
        .chain(program.covers.iter().map(|c| &c.expr));
    let mut all: Vec<&Tokens> = claims.chain(program.contracts.iter().map(|c| &c.expr)).chain(constraints).collect();
    for property in &program.properties {
        all.extend(property.formula.parts());
    }
    all.extend(program.refinements.iter().flat_map(|r| r.fields.iter().map(|(_, e)| e)));
    let mut names: BTreeSet<String> = all.into_iter().flatten().flat_map(|t| t.names()).map(str::to_owned).collect();
    for point in program.refinements.iter().flat_map(|r| &r.linearizable) {
        names.extend(point.arguments.iter().cloned());
        if let Some(resp) = &point.response {
            names.insert(resp.local.clone());
        }
    }
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(body: &str) -> Vec<String> {
        let text = format!("shared s: u8 = 0;\nproc p {{ {body} }}\nexpect [] => pass;\n");
        let program = crate::parser::parse(crate::lexer::lex(&text).unwrap()).unwrap();
        let names = forgettable(&program.procs[0].body, &BTreeSet::from(["told".to_string()]));
        names.into_iter().filter(|n| !n.starts_with("__")).collect()
    }

    #[test]
    fn a_local_is_forgotten_only_if_nothing_reads_it_after_its_block() {
        assert_eq!(of("let a: u8 = 1; if load s == 0 { let b: u8 = a; store s = b; } store s = a;"), ["a", "b"]);
        assert_eq!(of("for i in 0..2u8 { store s = i; } for i in 0..3u8 { store s = i; }"), ["i"]);
        assert_eq!(of("loop { let told: u8 = load s; let r: u8 = load s; if r == told { break; } }"), ["r"]);
        assert_eq!(of("{ let v: u8 = load s; } store s = v;"), [] as [&str; 0]);
        assert_eq!(of("{ let v: u8 = load s; } store s = format!(\"{v}\").len() as u8;"), [] as [&str; 0]);
    }
}
