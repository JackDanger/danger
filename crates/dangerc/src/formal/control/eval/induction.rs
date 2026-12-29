//! Candidate generation for contract loops. Only the ordinary entry and step
//! obligations in `verify_loop` can establish a candidate.
use super::super::syntax::LoopClause;
use super::{Block, Eval, Expr, ExprKind, Item, LoopSpec, Val};
use std::collections::BTreeSet;

#[derive(Default)]
pub(in super::super) struct Search {
    pub rejected: BTreeSet<(u32, String)>,
    pub selected: Vec<(u32, String)>,
}

fn clause(line: u32, op: &str, a: &Expr, b: &Expr) -> LoopClause {
    let show = |e: &Expr| match &*e.kind {
        ExprKind::Name(name) => name.clone(),
        ExprKind::Int(n, _) => n.to_string(),
        _ => unreachable!(),
    };
    LoopClause {
        line,
        text: format!("{} {op} {}", show(a), show(b)),
        expr: Expr { line, kind: Box::new(ExprKind::Binary(op.into(), a.clone(), b.clone())) },
    }
}

// Only accept assignments whose writes are evident from their left sides.
// In particular, never carry a borrow or an effectful guard through havoc.
fn arithmetic(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Name(_) | ExprKind::Int(..) => true,
        ExprKind::Binary(_, x, y) => arithmetic(x) && arithmetic(y),
        _ => false,
    }
}

impl Eval<'_> {
    fn integer(&self, name: &str) -> Option<(u32, bool)> {
        let value = self.scopes.iter().rev().find_map(|s| s.get(name))?;
        match value {
            Val::Int { signed, t } => Some((self.terms.width(*t), *signed)),
            _ => None,
        }
    }

    pub(super) fn infer_while(&mut self, guard: &Expr, body: &Block, spec: &LoopSpec, line: u32) -> Option<LoopSpec> {
        self.search.as_ref()?;
        if self.in_function != 1 || self.stated || !spec.invariants.is_empty() {
            return None;
        }
        let ExprKind::Binary(op, a, b) = &*guard.kind else { return None };
        let mut writes = Vec::new();
        for stmt in &body.stmts {
            let Item::Expr(e) = stmt else { return None };
            let ExprKind::Assign(_, lhs, rhs) = &*e.kind else { return None };
            let ExprKind::Name(name) = &*lhs.kind else { return None };
            self.integer(name)?;
            if !arithmetic(rhs) {
                return None;
            }
            writes.push((name, lhs));
        }
        if body.value.is_some() || writes.is_empty() {
            return None;
        }
        let scalar = |e: &Expr| match &*e.kind {
            ExprKind::Name(name) => self.integer(name).is_some(),
            ExprKind::Int(..) => true,
            _ => false,
        };
        if !scalar(a) || !scalar(b) {
            return None;
        }
        let mut guesses = match op.as_str() {
            "<" => vec![clause(line, "<=", a, b)],
            ">" => vec![clause(line, ">=", a, b)],
            "!=" => vec![clause(line, "<=", a, b), clause(line, ">=", a, b)],
            _ => return None,
        };
        // A second counter can track the guard's induction variable. Guess
        // equality even if the entry values are only equal under a requires.
        let (counter, var) = writes.iter().find(|(name, _)| [a, b].iter().any(|e| matches!(&*e.kind, ExprKind::Name(n) if n == *name)))?;
        for (other, value) in &writes {
            if other != counter && self.integer(other) == self.integer(counter) {
                guesses.push(clause(line, "==", value, var));
                if guesses.len() == 8 {
                    break;
                }
            }
        }
        let search = self.search.as_mut()?;
        let id = |g: &LoopClause| (line, g.text.clone());
        guesses.retain(|g| !search.rejected.contains(&id(g)) && !search.selected.contains(&id(g)));
        let ExprKind::Binary(direction, _, _) = &*guesses.first()?.expr.kind else { return None };
        // Require an inductive guard bound and prove progress as well. An
        // infinite loop cannot prove an arbitrary postcondition by inference.
        let distance = match direction.as_str() {
            "<=" => clause(line, "-", b, a),
            ">=" => clause(line, "-", a, b),
            _ => return None,
        };
        let mut decreases = spec.decreases.clone();
        if decreases.is_empty() {
            decreases.push(distance);
        }
        search.selected.extend(guesses.iter().map(id));
        Some(LoopSpec { invariants: guesses, decreases, inferred: true })
    }
}
