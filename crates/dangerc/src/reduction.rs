//! A loop that only updates counters and ignores the results admits a
//! schedule where it runs without interruption. One atomic operation per
//! counter then has the same effect. Debug builds keep the source loop.
use crate::ast::*;
use crate::flow::{self, Flow};
use crate::lexer::{render, Token};

const VARIANTS: usize = 3;

pub enum Trips<'a> {
    /// `while var < limit`, where the body adds one to `var`.
    While {
        var: &'a str,
        ty: &'a str,
        limit: &'a [Token],
    },
    /// `for _ in from..to`.
    Range { from: &'a [Token], to: &'a [Token] },
}

pub struct Update<'a> {
    pub place: &'a Place,
    pub prim: &'a str,
    pub order: Ordering,
    pub kind: FetchOp,
    pub steps: Vec<&'a [Token]>,
}

pub struct Reduction<'a> {
    /// The variants that select this body, as a Rust condition.
    pub enabled: String,
    pub trips: Trips<'a>,
    pub updates: Vec<Update<'a>>,
}

fn tested<'a>(program: &'a Program, body: &[Stmt], names: &mut Vec<&'a str>) {
    for s in body {
        if let StmtKind::If { cond, .. } = &s.kind {
            if let Some((name, _)) = flow::variant_test(program, cond) {
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        for child in s.children() {
            tested(program, child, names);
        }
    }
}

fn selected<'a>(
    program: &Program,
    body: &'a [Stmt],
    chosen: &flow::Selection,
    out: &mut Vec<&'a Stmt>,
) -> Option<()> {
    for s in body {
        match &s.kind {
            StmtKind::Aux(_)
            | StmtKind::Let { aux: true, .. }
            | StmtKind::Label(_)
            | StmtKind::Pause => {}
            StmtKind::Block(inner) => selected(program, inner, chosen, out)?,
            StmtKind::If {
                cond,
                then,
                otherwise,
            } => {
                let (name, value) = flow::variant_test(program, cond)?;
                let taken = chosen.iter().find(|(n, _)| *n == name)?.1 == value;
                let branch = if taken {
                    Some(then)
                } else {
                    otherwise.as_ref()
                };
                if let Some(branch) = branch {
                    selected(program, branch, chosen, out)?;
                }
            }
            _ => out.push(s),
        }
    }
    Some(())
}

fn trips<'a>(
    program: &Program,
    proc: &'a Proc,
    stmt: &'a Stmt,
    body: &mut Vec<&'a Stmt>,
) -> Option<Trips<'a>> {
    match &stmt.kind {
        StmtKind::While { cond, .. } => {
            let [var, lt, limit @ ..] = cond.as_slice() else {
                return None;
            };
            let ty = flow::declared(proc, &var.text)?;
            if !lt.is("<")
                || !flow::unsigned(ty)
                || !flow::arithmetic(program, proc, limit, Some(&var.text))
            {
                return None;
            }
            let count = body.len();
            body.retain(|s| {
                !matches!(&s.kind, StmtKind::Rust(ts) if matches!(ts.as_slice(), [v, op, one, semi]
                    if v.is(&var.text) && op.is("+=") && one.text == "1" && semi.is(";")))
            });
            (body.len() + 1 == count).then_some(Trips::While {
                var: &var.text,
                ty,
                limit,
            })
        }
        StmtKind::For { iter, var, .. } => {
            let at = iter.iter().position(|t| t.is(".."))?;
            let (from, to) = (&iter[..at], &iter[at + 1..]);
            [from, to]
                .iter()
                .all(|e| flow::arithmetic(program, proc, e, Some(var)))
                .then_some(Trips::Range { from, to })
        }
        _ => None,
    }
}

fn updates<'a>(
    program: &'a Program,
    proc: &Proc,
    body: &[&'a Stmt],
    changing: &str,
) -> Option<Vec<Update<'a>>> {
    let mut updates: Vec<Update> = Vec::new();
    for s in body {
        let op = match &s.kind {
            StmtKind::OpStmt(op) => op,
            StmtKind::Let {
                name,
                rhs: Rhs::Op(op),
                ..
            } if !flow::uses(proc, name) => op,
            _ => return None,
        };
        let Op::Fetch {
            place,
            order,
            kind,
            value,
        } = op
        else {
            return None;
        };
        let word = program.shared.iter().find(|w| w.name == place.name)?;
        let (SharedKind::Atomic { prim } | SharedKind::AtomicArray { prim, .. }) = &word.kind
        else {
            return None;
        };
        if word.durable
            || !flow::integer(prim)
            || *kind == FetchOp::Xor
            || !flow::arithmetic(program, proc, value, Some(changing))
            || !place
                .index
                .as_ref()
                .is_none_or(|i| flow::arithmetic(program, proc, i, Some(changing)))
        {
            return None;
        }
        let same = |p: &Place| {
            p.name == place.name
                && p.index.as_deref().map(render) == place.index.as_deref().map(render)
        };
        match updates.iter_mut().find(|u| same(u.place)) {
            Some(u) if u.kind == *kind && u.order == *order => u.steps.push(value),
            Some(_) => return None,
            None => updates.push(Update {
                place,
                prim,
                order: *order,
                kind: *kind,
                steps: vec![value],
            }),
        }
    }
    (!updates.is_empty()).then_some(updates)
}

/// Whether running the loop without interruption, one counter after another,
/// is a schedule of the source. A lone counter is always one. A second
/// counter is updated after the first is complete, which the source never
/// shows, so at most one may be observed. An acquire or release on the
/// others would also move synchronization that other words can reveal.
fn indistinguishable(flow: &Flow, updates: &[Update]) -> bool {
    if updates.iter().any(|u| flow.awaited(&u.place.name)) {
        return false;
    }
    if updates.len() == 1 {
        return true;
    }
    let hidden = updates.iter().filter(|u| !flow.observed(&u.place.name));
    updates.iter().all(|u| u.place.index.is_none())
        && hidden.clone().count() + 1 >= updates.len()
        && (flow.interleaved || hidden.clone().all(|u| u.order == Ordering::Relaxed))
}

/// One reduction for each selection of the variants the loop tests. The
/// source loop remains for every selection without one.
pub fn find<'a>(program: &'a Program, proc: &'a Proc, stmt: &'a Stmt) -> Vec<Reduction<'a>> {
    let (StmtKind::While { body, .. } | StmtKind::For { body, .. }) = &stmt.kind else {
        return Vec::new();
    };
    let mut names = Vec::new();
    tested(program, body, &mut names);
    if names.len() > VARIANTS {
        return Vec::new();
    }
    (0..1usize << names.len())
        .filter_map(|bits| {
            let chosen: Vec<_> = names
                .iter()
                .enumerate()
                .map(|(i, n)| (*n, bits >> i & 1 == 1))
                .collect();
            let mut rest = Vec::new();
            selected(program, body, &chosen, &mut rest)?;
            let trips = trips(program, proc, stmt, &mut rest)?;
            let changing = match (&trips, &stmt.kind) {
                (Trips::While { var, .. }, _) => var,
                (_, StmtKind::For { var, .. }) => var.as_str(),
                _ => return None,
            };
            let updates = updates(program, proc, &rest, changing)?;
            if !indistinguishable(&Flow::of(program, &chosen), &updates) {
                return None;
            }
            let enabled = chosen
                .iter()
                .map(|(n, on)| format!(" && {}{n}", if *on { "" } else { "!" }))
                .collect();
            Some(Reduction {
                enabled,
                trips,
                updates,
            })
        })
        .collect()
}
