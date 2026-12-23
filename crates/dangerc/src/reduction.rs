//! A finite run of ignored SC increments admits a schedule where no other
//! operation intervenes. Keep the source loop for debug and all other branches.
use crate::ast::*;
use crate::lexer::{render, Token};

pub struct Reduction<'a> {
    pub counter: &'a str,
    pub limit: &'a str,
    pub place: &'a Place,
    pub enabled: String,
}

fn increment(stmts: &[Stmt]) -> Option<&Place> {
    let [Stmt {
        kind:
            StmtKind::OpStmt(Op::Fetch {
                place,
                order: Ordering::SeqCst,
                kind: FetchOp::Add,
                value,
            }),
        ..
    }] = stmts
    else {
        return None;
    };
    (place.index.is_none() && render(value) == "1").then_some(place)
}

pub fn find<'a>(
    program: &Program,
    proc: &'a Proc,
    cond: &'a [Token],
    body: &'a [Stmt],
) -> Option<Reduction<'a>> {
    // Require the induction variable to be the first binding and the loop
    // immediately after it. This excludes rebinding and user-defined arithmetic.
    let [init, loop_stmt, tail @ ..] = proc.body.as_slice() else {
        return None;
    };
    // No other kind of worker can be waiting for an intermediate count.
    // A worker can only make plain observations and log after its own run.
    if program.procs.len() != 1
        || !tail.iter().all(|s| match &s.kind {
            StmtKind::Let {
                rhs: Rhs::Op(Op::Load { until: None, .. }),
                ..
            } => true,
            StmtKind::Rust(t) => {
                t.first().is_some_and(|x| x.is("log")) && t.get(1).is_some_and(|x| x.is("!"))
            }
            _ => false,
        })
    {
        return None;
    }
    let StmtKind::While { body: original, .. } = &loop_stmt.kind else {
        return None;
    };
    if !std::ptr::eq(original.as_ptr(), body.as_ptr())
        || original.len() != body.len()
        || !program.rust_items.is_empty()
    {
        return None;
    }
    let StmtKind::Let {
        name,
        ty: Some(ty),
        mutable: true,
        aux: false,
        rhs: Rhs::Expr(zero),
    } = &init.kind
    else {
        return None;
    };
    let [var, lt, limit] = cond else { return None };
    if !var.is(name)
        || !lt.is("<")
        || render(ty) != "u64"
        || render(zero) != "0"
        || !program
            .params
            .iter()
            .any(|p| limit.is(&p.name) && render(&p.ty) == "u64")
    {
        return None;
    }
    let [action, step] = body else { return None };
    let StmtKind::Rust(tokens) = &step.kind else {
        return None;
    };
    if render(tokens) != format!("{name} += 1 ;") {
        return None;
    }
    let (place, enabled) = match &action.kind {
        StmtKind::If {
            cond,
            then,
            otherwise: Some(other),
        } if cond.len() == 1 && program.variants.iter().any(|v| cond[0].is(&v.name)) => {
            if let Some(place) = increment(then) {
                (place, render(cond))
            } else {
                (increment(other)?, format!("!{}", render(cond)))
            }
        }
        _ => (increment(std::slice::from_ref(action))?, "true".into()),
    };
    if !program.shared.iter().any(|s| {
        s.name == place.name && matches!(&s.kind, SharedKind::Atomic { prim } if prim == "u64")
    }) {
        return None;
    }
    Some(Reduction {
        counter: name,
        limit: &limit.text,
        place,
        enabled,
    })
}
