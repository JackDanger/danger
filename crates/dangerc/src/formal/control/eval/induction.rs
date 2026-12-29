//! Candidate generation for contract loops. Only the ordinary entry and step
//! obligations in `verify_loop` can establish a candidate.
use super::super::syntax::LoopClause;
use super::{Block, Eval, Expr, ExprKind, Item, LoopSpec, Val};
use std::collections::{BTreeMap, BTreeSet};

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

// A stride suggests a relation. It never establishes one. Count all writes
// to the same variable, including the longhand form of an update.
fn stride(name: &str, op: &str, rhs: &Expr) -> Option<i128> {
    let literal = |e: &Expr| match &*e.kind {
        ExprKind::Int(n, _) => Some(*n),
        _ => None,
    };
    let same = |e: &Expr| matches!(&*e.kind, ExprKind::Name(n) if n == name);
    let (op, amount) = if op.is_empty() {
        let ExprKind::Binary(bin, a, b) = &*rhs.kind else { return None };
        if same(a) {
            (bin.as_str(), literal(b)?)
        } else if bin == "+" && same(b) {
            ("+", literal(a)?)
        } else {
            return None;
        }
    } else {
        (op, literal(rhs)?)
    };
    match op {
        "+" => Some(amount),
        "-" => amount.checked_neg(),
        _ => None,
    }
}

// The invariant must be safe to evaluate even on an arbitrary, unconstrained
// loop head. Guard the multiplication with the exact largest input that fits.
// The guard itself is part of the entry and preservation goals.
fn scaled(line: u32, x: &Expr, y: &Expr, bits: u32, factor: i128) -> Option<LoopClause> {
    let (ExprKind::Name(i), ExprKind::Name(j)) = (&*x.kind, &*y.kind) else { return None };
    let max = (1_i128 << bits) - 1;
    if !(2..=max).contains(&factor) {
        return None;
    }
    let bound = max / factor;
    let literal = |n| Expr { line, kind: Box::new(ExprKind::Int(n, None)) };
    let binary = |op: &str, a, b| Expr { line, kind: Box::new(ExprKind::Binary(op.into(), a, b)) };
    let fits = binary("<=", x.clone(), literal(bound));
    let product = binary("*", x.clone(), literal(factor));
    Some(LoopClause {
        line,
        text: format!("{i} <= {bound} && {j} == {i} * {factor}"),
        expr: binary("&&", fits, binary("==", y.clone(), product)),
    })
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
        let mut strides = BTreeMap::new();
        for stmt in &body.stmts {
            let Item::Expr(e) = stmt else { return None };
            let ExprKind::Assign(update, lhs, rhs) = &*e.kind else { return None };
            let ExprKind::Name(name) = &*lhs.kind else { return None };
            self.integer(name)?;
            if !arithmetic(rhs) {
                return None;
            }
            let step = stride(name, update, rhs);
            strides.entry(name).and_modify(|total: &mut Option<i128>| {
                *total = total.and_then(|old| old.checked_add(step?));
            }).or_insert_with(|| {
                writes.push((name, lhs));
                step
            });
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
        // Use the ratio of constant strides when it is an integer. Otherwise
        // try equality, which may hold only under the function precondition.
        let &(counter, var) = writes.iter().find(|(name, _)| {
            [a, b].iter().any(|e| matches!(&*e.kind, ExprKind::Name(n) if n == *name))
        })?;
        let (bits, signed) = self.integer(counter)?;
        for (other, value) in writes {
            if other != counter && self.integer(other) == Some((bits, signed)) {
                let relation = match (strides[counter], strides[other]) {
                    (Some(dx), Some(dy)) if !signed && dy.checked_rem(dx) == Some(0) => {
                        scaled(line, var, value, bits, dy / dx)
                    }
                    _ => None,
                };
                guesses.push(relation.unwrap_or_else(|| clause(line, "==", value, var)));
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
