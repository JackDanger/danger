//! A lost wakeup, judged in every state (docs/host.md).
//!
//! The stall of the clock (src/parser/host.rs) finds a thread that sleeps for ever although its
//! condition is true, but only in a run that comes to rest: one process that goes on for ever hides
//! it. So `CV_lost_wakeup` says more: no thread is asleep on `CV`, with its condition true and the
//! condition's lock free, once every thread that notifies `CV` has passed its last notify and no
//! other waiter of `CV` is awake. Nothing can wake such a thread any more.
//!
//! `aux let __told_CV` of each thread that notifies says that it has passed its last notify. A thread
//! that notifies in a loop without an end, as a worker, a task or an events thread may, never passes its
//! last notify, and counts unless it sleeps on `CV` itself: then the stall may be all that is left, and
//! `Discipline::unheard` leaves the claim undecided.
//!
//! All this is only for a program in which some process may go on for ever. In any other, each run comes
//! to rest, and the stall sees every lost wakeup.

use std::collections::{BTreeMap, BTreeSet};

use super::host::ASKED;
use crate::ast::{walk, Proc, Program, Rhs, Stmt, StmtKind, Tokens};
use crate::diag::Result;
use crate::discipline::Unheard;
use crate::lexer::{render, Kind, Token};
use crate::sugar::{matching_close, quantify, split_top, toks};

/// A `wait` of a process set.
struct Site {
    proc: usize,
    cv: usize,
    timed: bool,
    /// The thread's word of `__host`.
    word: Tokens,
    /// The local that is 1 from the time the thread goes to sleep until its condition holds.
    asleep: String,
    /// The condition, and that its lock is free, as a claim reads them, if one can.
    cond: Option<(Tokens, String)>,
}

/// The code of a statement itself, without the statements in it.
fn code(s: &Stmt) -> Option<&Tokens> {
    match &s.kind {
        StmtKind::Rust(t) | StmtKind::Aux(t) | StmtKind::Let { rhs: Rhs::Expr(t), .. } => Some(t),
        _ => None,
    }
}

/// The arguments of the call of `name` in `tokens`.
fn call(tokens: &[Token], name: &str) -> Option<Vec<Tokens>> {
    let at = tokens.iter().position(|t| t.is(name))?;
    let close = matching_close(tokens, at + 1)?;
    Some(split_top(&tokens[at + 2..close], ","))
}

fn find<T>(body: &[Stmt], of: &dyn Fn(&Stmt) -> Option<T>) -> Option<T> {
    let mut found = None;
    walk(body, &mut |s| {
        if found.is_none() {
            found = of(s);
        }
    });
    found
}

fn notifies(body: &[Stmt], cv: usize) -> bool {
    find(body, &|s| call(code(s)?, "__host_notify").filter(|a| render(&a[2]) == cv.to_string())).is_some()
}

/// Whether `body` has a `break` of the loop it is the body of.
fn breaks(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Break => true,
        StmtKind::Loop { .. } | StmtKind::While { .. } | StmtKind::For { .. } => false,
        _ => s.children().iter().any(|b| breaks(b)),
    })
}

/// The bodies of the loops of `body` that have no bound.
fn loops<'a>(body: &'a [Stmt], out: &mut Vec<&'a [Stmt]>) {
    for s in body {
        if let StmtKind::Loop { body } | StmtKind::While { body, .. } = &s.kind {
            out.push(body);
        }
        s.children().into_iter().for_each(|b| loops(b, out));
    }
}

/// Whether a thread of `proc` may take steps for ever: it has a loop that is not a `for` nor a `wait`'s
/// own, or it runs the host's tasks, jobs or callbacks, and they hand out more of them.
fn goes_on(proc: &Proc) -> bool {
    const HOST: [&str; 3] = ["__host_task_ready", "__host_job_take", "__host_pop"];
    const HANDS: [&str; 4] = ["__host_submit", "__host_push", "__host_schedule", "__host_schedule_after"];
    let says = |body: &[Stmt], words: &[&str]| {
        find(body, &|s| {
            let until = match &s.kind {
                StmtKind::Lock { until: Some(u), .. } => u.as_slice(),
                _ => &[],
            };
            let own = code(s).map_or(&[][..], |c| c.as_slice());
            own.iter().chain(until).any(|t| words.iter().any(|w| t.is(w))).then_some(())
        })
        .is_some()
    };
    let mut all = Vec::new();
    loops(&proc.body, &mut all);
    let steps = all.iter().any(|body| {
        let mut inner = Vec::new();
        loops(body, &mut inner);
        let wait = inner.is_empty() && says(body, &["__host_wait"]);
        !wait && (!says(body, &HOST) || says(body, &HANDS))
    });
    steps || find(&proc.body, &|s| matches!(s.kind, StmtKind::Goto(_)).then_some(())).is_some()
}

/// Puts `told` where `body` has passed its last notify of `cv`. False when no place is the last.
fn mark(body: &mut Vec<Stmt>, cv: usize, told: &Stmt) -> bool {
    let Some(last) = body.iter().rposition(|s| notifies(std::slice::from_ref(s), cv)) else {
        body.insert(0, told.clone());
        return true;
    };
    match &mut body[last].kind {
        StmtKind::If { then, otherwise, .. } => mark(then, cv, told) && mark(otherwise.get_or_insert_with(Vec::new), cv, told),
        StmtKind::Match { arms, .. } => arms.iter_mut().all(|(_, arm)| mark(arm, cv, told)),
        StmtKind::Block(inner) | StmtKind::Lock { body: inner, .. } => mark(inner, cv, told),
        StmtKind::Loop { body: inner } if !breaks(inner) => false,
        StmtKind::Receive { .. } => false,
        _ => {
            body.insert(last + 1, told.clone());
            true
        }
    }
}

/// `expr` of a thread of `proc` as a claim reads it: its locals with the thread's name, its index as
/// `index`, the guard as its lock. None when it reads what a claim cannot.
fn outside(expr: &[Token], proc: &Proc, index: &str, locals: &BTreeSet<String>, guard: (&str, &str)) -> Option<Tokens> {
    let mut out = Tokens::new();
    for (k, t) in expr.iter().enumerate() {
        let field = k > 0 && expr[k - 1].is(".");
        if !t.is_ident() || field {
            out.push(t.clone());
        } else if t.is("me") {
            return None;
        } else if t.is(guard.0) {
            // A claim reads an element of an array of locks as its value, with no `*`.
            let unary = k > 0 && expr[k - 1].is("*") && (k == 1 || !(expr[k - 2].is(")") || expr[k - 2].is("]") || expr[k - 2].is_ident() || expr[k - 2].kind == Kind::Literal));
            if unary && guard.1.ends_with(']') {
                out.pop();
            }
            out.extend(toks(guard.1, t.line));
        } else if proc.index.as_ref().is_some_and(|(i, ..)| t.is(i)) {
            out.extend(toks(index, t.line));
        } else if locals.contains(&t.text) {
            let thread = if proc.index.is_some() { format!("{}[{index}]", proc.name) } else { proc.name.clone() };
            out.extend(toks(&format!("{thread}.{}", t.text), t.line));
        } else {
            out.push(t.clone());
        }
    }
    Some(out)
}

/// The waits of `proc`, the `k`-th of the program.
fn sites(proc: &Proc, k: usize, names: &mut BTreeMap<usize, String>) -> Vec<Site> {
    let mut locals = BTreeSet::new();
    walk(&proc.body, &mut |s| match &s.kind {
        StmtKind::Let { name, .. } | StmtKind::For { var: name, .. } => _ = locals.insert(name.clone()),
        _ => {}
    });
    let mut out = Vec::new();
    walk(&proc.body, &mut |s| {
        let StmtKind::Lock { guard, lock, index, body, .. } = &s.kind else { return };
        let Some(flag) = body.iter().find_map(|s| match &s.kind {
            StmtKind::Let { name, .. } => name.strip_prefix("__c").filter(|n| n.parse::<usize>().is_ok()),
            _ => None,
        }) else {
            return;
        };
        let asks = find(body, &|s| call(code(s)?, ASKED));
        let Some(wait) = find(body, &|s| call(code(s)?, "__host_wait")) else { return };
        let Ok(cv) = render(&wait[2]).parse::<usize>() else { return };
        if let Some(name) = find(body, &|s| code(s)?.iter().find_map(|t| t.text.strip_prefix("__lw_").map(str::to_owned))) {
            names.insert(cv, name);
        }
        let at = "__p";
        let held = match index {
            Some(i) => outside(i, proc, at, &locals, (guard, "")).map(|i| format!("{lock}[{}]", render(&i))),
            None => Some(lock.clone()),
        };
        let free = match index {
            Some(i) => outside(i, proc, at, &locals, (guard, "")).map(|i| format!("{lock}__owner[{}].is_none()", render(&i))),
            None => Some(format!("{lock}__owner.is_none()")),
        };
        let cond = asks.zip(held).and_then(|(asks, held)| outside(asks.first()?, proc, at, &locals, (guard, &held))).zip(free);
        let Some(word) = outside(&wait[1], proc, at, &locals, (guard, "")) else { return };
        out.push(Site { proc: k, cv, timed: wait[4].iter().any(|t| t.is("true")), word, asleep: format!("__w{flag}"), cond });
    });
    out
}

/// `claim` of thread `__p` of `proc`, for all of the set or for some.
fn of_set(proc: &Proc, all: bool, claim: &str) -> String {
    match &proc.index {
        None => format!("({claim})").replace(&format!("{}[__p]", proc.name), &proc.name),
        Some((_, lo, hi)) => format!("({} __p in {}..{} {{ {claim} }})", if all { "forall" } else { "exists" }, render(lo), render(hi)),
    }
}

/// Takes out what `ASKED` names.
fn clean(body: &mut Vec<Stmt>) {
    body.retain(|s| !matches!(&s.kind, StmtKind::Aux(t) if t.first().is_some_and(|t| t.is(ASKED))));
    body.iter_mut().flat_map(|s| s.children_mut()).for_each(clean);
}

/// Adds to each `CV_lost_wakeup` what can be judged without a stall, and returns each condition
/// variable's claim of which too little can where some process may go on for ever.
pub(super) fn judge(program: &mut Program) -> Result<Vec<Unheard>> {
    let mut names = BTreeMap::new();
    let all: Vec<Site> = program.procs.iter().enumerate().flat_map(|(k, p)| sites(p, k, &mut names)).collect();
    program.procs.iter_mut().for_each(|p| clean(&mut p.body));
    let forever = program.procs.iter().find(|p| !program.idle.contains(&p.name) && goes_on(p)).map(|p| p.name.clone());
    let mut left = Vec::new();
    // Without such a process each run comes to rest, and the stall sees every lost wakeup.
    let Some(forever) = forever else { return Ok(left) };
    for (&cv, name) in &names {
        let waits: Vec<&Site> = all.iter().filter(|s| s.cv == cv).collect();
        if waits.iter().all(|s| s.timed) {
            continue;
        }
        let claim = format!("{name}_lost_wakeup");
        let Some(line) = program.invariants.iter().find(|i| i.name == claim).map(|i| i.expr.first().map_or(0, |t| t.line)) else { continue };
        let told = format!("__told_{name}");
        let set = Stmt { line, source: format!("told {name}"), kind: StmtKind::Aux(toks(&format!("{told} = true;"), line)) };
        let mut known = program.not_inlined.is_empty() && waits.iter().all(|s| s.timed || s.cond.is_some());
        let sleeps = |s: &Site| {
            let w = render(&s.word);
            format!("{}[__p].{} == 1 && ((__host[{w}] >> 8) & 255) == {} && (__host[{w}] & 255) == 0", program.procs[s.proc].name, s.asleep, cv + 1)
        };
        let mut marked: Vec<(usize, Vec<Stmt>)> = Vec::new();
        let mut rest = Vec::new();
        let mut always = None;
        for (k, proc) in program.procs.iter().enumerate().filter(|(_, p)| notifies(&p.body, cv)) {
            let mut may = vec![format!("!{}[__p].done()", proc.name)];
            let mut body = proc.body.clone();
            if find(&body, &|s| matches!(s.kind, StmtKind::Goto(_)).then_some(())).is_none() && mark(&mut body, cv, &set) {
                let start = StmtKind::Let { name: told.clone(), ty: Some(toks("bool", line)), mutable: true, aux: true, rhs: Rhs::Expr(toks("false", line)) };
                body.insert(0, Stmt { line, source: String::new(), kind: start });
                may.push(format!("!{}[__p].{told}", proc.name));
                marked.push((k, body));
            } else {
                always = Some(proc.name.clone());
                known &= waits.iter().any(|s| s.proc == k && !s.timed);
            }
            may.extend(waits.iter().filter(|s| s.proc == k && !s.timed).map(|s| format!("!({})", sleeps(s))));
            rest.push(of_set(proc, false, &may.join(" && ")));
        }
        if !known || always.is_some() {
            let turns = always.as_ref() == Some(&forever);
            let (who, step) = always.map_or_else(
                || ("a condition that `wait`s for it does more than a claim can read".to_owned(), String::new()),
                |p| (format!("`{p}` notifies it in a loop without an end"), format!("give `{p}` a last notify of `{name}`, in a loop that ends, or ")),
            );
            let goes = if turns { "which may go on for ever".to_owned() } else { format!("and `{forever}` may go on for ever") };
            left.push(Unheard {
                why: format!("a wakeup of `{name}` may be lost where no run shows it: {who}, {goes}, so that no run need come to rest"),
                next: format!("{step}write `accept {claim}: \"REASON\";`, which leaves a lost wakeup of `{name}` unseen"),
                claim: claim.clone(),
            });
        }
        if !known {
            continue;
        }
        rest.extend(waits.iter().map(|s| of_set(&program.procs[s.proc], false, &format!("{}[__p].{} == 1 && !({})", program.procs[s.proc].name, s.asleep, sleeps(s)))));
        let rest = rest.join(" || ");
        let mut expr = format!("!__lw_{name}");
        for s in waits.iter().filter(|s| !s.timed) {
            let (cond, free) = s.cond.as_ref().expect("known");
            expr.push_str(&format!(" && ({} || {rest})", of_set(&program.procs[s.proc], true, &format!("!({} && {free} && ({}))", sleeps(s), render(cond)))));
        }
        let expr = quantify(&toks(&expr, line))?;
        for (k, body) in marked {
            program.procs[k].body = body;
        }
        program.invariants.iter_mut().filter(|i| i.name == claim).for_each(|i| i.expr = expr.clone());
    }
    Ok(left)
}
