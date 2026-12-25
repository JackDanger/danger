//! Which shared words are observed, where, and which names a process binds.
//! A native optimization may drop or merge an operation only when these
//! facts show that no process, log or monitor can tell the difference.
use crate::ast::*;
use crate::lexer::{Kind, Token};
use std::collections::{BTreeMap, BTreeSet};

/// The value each named variant takes in the build being analyzed.
pub type Selection<'a> = [(&'a str, bool)];

#[derive(Default)]
pub struct Word {
    /// Some operation's result depends on the word's value.
    pub observed: bool,
    /// Such an operation repeats, so a process may be waiting for a value.
    pub awaited: bool,
}

pub struct Flow {
    words: BTreeMap<String, Word>,
    /// Every operation is sequentially consistent, so executions are interleavings.
    pub interleaved: bool,
    closed: bool,
}

/// The variant a condition tests, and the value that makes it true.
pub fn variant_test<'a>(program: &'a Program, cond: &[Token]) -> Option<(&'a str, bool)> {
    let (token, value) = match cond {
        [v] => (v, true),
        [bang, v] if bang.is("!") => (v, false),
        _ => return None,
    };
    program.variants.iter().find(|v| token.is(&v.name)).map(|v| (v.name.as_str(), value))
}

/// Visit the statements that the selection leaves reachable.
fn reachable<'a>(
    program: &Program,
    selection: &Selection,
    stmts: &'a [Stmt],
    repeated: bool,
    visit: &mut dyn FnMut(&'a Stmt, bool),
) {
    for s in stmts {
        if let StmtKind::If { cond, then, otherwise } = &s.kind {
            let known = variant_test(program, cond)
                .and_then(|(name, value)| Some(selection.iter().find(|(n, _)| *n == name)?.1 == value));
            if let Some(taken) = known {
                let branch = if taken { Some(then) } else { otherwise.as_ref() };
                if let Some(branch) = branch {
                    reachable(program, selection, branch, repeated, visit);
                }
                continue;
            }
        }
        visit(s, repeated);
        for child in s.children() {
            reachable(program, selection, child, repeated || s.is_loop(), visit);
        }
    }
}

fn op_tokens<'a>(op: &'a Op, visit: &mut dyn FnMut(&'a Token)) {
    if let Some(index) = op.place().and_then(|p| p.index.as_ref()) {
        index.iter().for_each(&mut *visit);
    }
    match op {
        Op::Load { until: Some((_, ts)), .. }
        | Op::Store { value: ts, .. }
        | Op::Swap { value: ts, .. }
        | Op::Fetch { value: ts, .. }
        | Op::Choose(ts) => ts.iter().for_each(&mut *visit),
        Op::Cas { old, new, .. } => old.iter().chain(new).for_each(&mut *visit),
        Op::Load { until: None, .. } | Op::Fence => {}
    }
}

/// The tokens a native statement evaluates, without its nested blocks.
fn tokens<'a>(stmt: &'a Stmt, visit: &mut dyn FnMut(&'a Token)) {
    if let Some(op) = stmt.op() {
        op_tokens(op, visit);
    }
    match &stmt.kind {
        StmtKind::Let { aux: false, rhs: Rhs::Expr(ts), .. }
        | StmtKind::Rust(ts)
        | StmtKind::If { cond: ts, .. }
        | StmtKind::While { cond: ts, .. }
        | StmtKind::For { iter: ts, .. }
        | StmtKind::Lock { until: Some(ts), .. }
        | StmtKind::Start { member: Some(ts), .. } => ts.iter().for_each(visit),
        StmtKind::Send { target, message } => target.iter().chain(message).for_each(visit),
        StmtKind::Match { scrutinee, arms } => {
            scrutinee.iter().chain(arms.iter().flat_map(|(p, _)| p)).for_each(visit);
        }
        StmtKind::Receive { arms, defers, timeout, .. } => {
            for arm in arms {
                arm.pattern.iter().chain(arm.guard.iter().flatten()).for_each(&mut *visit);
            }
            let duration = timeout.iter().flat_map(|t| &t.duration).flatten();
            defers.iter().flatten().chain(duration).for_each(visit);
        }
        _ => {}
    }
}

/// A format string can capture a name, so a literal counts when it contains one.
fn mentions(token: &Token, name: &str) -> bool {
    token.is(name) || (token.kind == Kind::Literal && token.text.contains(name))
}

/// Whether native code in the process reads or writes `name` after binding it.
pub fn uses(proc: &Proc, name: &str) -> bool {
    if name == "_" {
        return false;
    }
    let mut found = false;
    walk(&proc.body, &mut |s| {
        tokens(s, &mut |t| found |= mentions(t, name));
        found |= matches!(&s.kind, StmtKind::Assign { name: target, .. } if target == name);
    });
    found
}

/// The declared type of a name bound exactly once in the process. A pattern
/// that mentions the name counts as a second binding.
pub fn declared<'a>(proc: &'a Proc, name: &str) -> Option<&'a str> {
    let mut types = Vec::new();
    let mut unknown = false;
    if let Some((index, _, _)) = &proc.index {
        if index == name {
            types.push("usize");
        }
    }
    let mut stack: Vec<&'a Stmt> = proc.body.iter().collect();
    while let Some(s) = stack.pop() {
        match &s.kind {
            StmtKind::Let { name: bound, ty, .. } if bound == name => match ty.as_deref() {
                Some([ty]) => types.push(ty.text.as_str()),
                _ => unknown = true,
            },
            StmtKind::For { var, .. } => unknown |= var == name,
            StmtKind::Lock { guard, .. } => unknown |= guard == name,
            StmtKind::Match { arms, .. } => {
                unknown |= arms.iter().flat_map(|(p, _)| p).any(|t| t.is(name));
            }
            StmtKind::Receive { arms, .. } => {
                unknown |= arms.iter().any(|a| {
                    a.from.as_deref() == Some(name) || a.pattern.iter().any(|t| t.is(name))
                });
            }
            StmtKind::Rust(ts) => unknown |= ts.iter().any(|t| t.is("let")) && ts.iter().any(|t| t.is(name)),
            _ => {}
        }
        stack.extend(s.children().into_iter().flatten());
    }
    let [ty] = types.as_slice() else { return None };
    (!unknown).then_some(ty)
}

pub fn unsigned(ty: &str) -> bool {
    matches!(ty, "u8" | "u16" | "u32" | "u64" | "usize")
}

pub fn integer(ty: &str) -> bool {
    unsigned(ty) || matches!(ty, "i8" | "i16" | "i32" | "i64" | "isize")
}

/// Whether an expression is integer arithmetic over literals, params and
/// typed locals other than `changing`. It has no calls, and in a release
/// build it wraps, so evaluating it once or many times is the same.
pub fn arithmetic(program: &Program, proc: &Proc, expr: &[Token], changing: Option<&str>) -> bool {
    let mut cast = false;
    let mut operand = false;
    !expr.is_empty()
        && expr.iter().all(|t| {
            let after_cast = std::mem::replace(&mut cast, t.is("as"));
            match t.text.as_str() {
                "as" | "(" | ")" | "+" | "*" => {
                    operand = t.is(")");
                    true
                }
                "-" => std::mem::replace(&mut operand, false),
                ty if after_cast => {
                    operand = true;
                    integer(ty)
                }
                name => {
                    operand = true;
                    if t.kind == Kind::Literal {
                        return name.starts_with(|c: char| c.is_ascii_digit()) && !name.contains('.');
                    }
                    let param = program.params.iter().find(|p| p.name == name);
                    let ty = match param {
                        Some(p) => match p.ty.as_slice() {
                            [ty] => Some(ty.text.as_str()),
                            _ => None,
                        },
                        None => declared(proc, name),
                    };
                    Some(name) != changing && ty.is_some_and(integer)
                }
            }
        })
}

impl Flow {
    pub fn of(program: &Program, selection: &Selection) -> Flow {
        let mut flow = Flow {
            words: program.shared.iter().map(|s| (s.name.clone(), Word::default())).collect(),
            interleaved: true,
            closed: program.requires_mir_explorer().is_none(),
        };
        let mut mentioned = BTreeSet::new();
        for item in &program.rust_items {
            mentioned.extend(item.body.iter().map(|t| t.text.as_str()));
        }
        for proc in &program.procs {
            reachable(program, selection, &proc.body, false, &mut |s, repeated| {
                tokens(s, &mut |t| {
                    mentioned.insert(&t.text);
                });
                let Some(op) = s.op() else { return };
                flow.interleaved &= !op.is_weak();
                let Some(place) = op.place() else { return };
                let result_used = match (&s.kind, op) {
                    (StmtKind::OpStmt(_), Op::Fetch { .. } | Op::Store { .. }) => false,
                    (StmtKind::Let { name, .. }, Op::Fetch { .. }) => uses(proc, name),
                    _ => true,
                };
                if result_used {
                    let word = flow.words.entry(place.name.clone()).or_default();
                    word.observed = true;
                    word.awaited |= repeated || matches!(op, Op::Load { until: Some(_), .. });
                }
            });
        }
        for (name, word) in &mut flow.words {
            if mentioned.contains(name.as_str()) {
                *word = Word { observed: true, awaited: true };
            }
        }
        flow
    }

    /// A word that a shared operation outside the processes could reach is observed.
    pub fn observed(&self, name: &str) -> bool {
        !self.closed || self.words.get(name).is_none_or(|w| w.observed)
    }

    pub fn awaited(&self, name: &str) -> bool {
        !self.closed || self.words.get(name).is_none_or(|w| w.awaited)
    }
}
