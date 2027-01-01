//! Persistent incremental Z3 session for `danger audit --mutate`.
//!
//! Builds the base transition system once, verifies direct inductiveness of the proved claims and
//! lemmas, and keeps a single Z3 process alive per worker across mutants using `push`/`pop`. Only
//! transitions of processes whose call cone reaches the mutated function are re-stepped.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::time::{Duration, Instant};

use super::eval::{Kind, Reading, Site, State, Val};
use super::facts::{self, Keys};
use super::infer::{self, Goal, Overflow};
use super::saved::run::leaves;
use super::solver::{self, Halt, Meter, Solver, Verdict};
use super::steps::{self, Setup, System, Transition};
use super::term::{self, Scalar, Sort, Terms, T};
use crate::ast::{Invariant, Program, RustItem, SharedKind};
use crate::lexer::{self, Token};

const QUERY_WORK: u64 = 20_000_000;
const MUTATE_BMC_MAX_DEPTH: usize = 4;
const MUTATE_BMC_MAX_STEPS: usize = 32;
/// Only time ends it, so tests that count what a session decides give it plenty.
const MUTATE_BMC_BUDGET_MS: u64 = if cfg!(test) { 60_000 } else { 500 };

pub enum FastVerdict {
    Killed { claim: String, reason: String },
    Survived,
}

pub struct BaseContext<'a> {
    program: &'a Program,
    terms: Terms,
    system: System<'a>,
    proved_invs: Vec<usize>,
    check_panic: bool,
    check_overflow: bool,
    check_deadlock: bool,
    base_pre_invs: Vec<(usize, T)>,
    base_pre_lemmas: Vec<T>,
    proc_cones: Vec<BTreeSet<String>>,
    proc_stops_always_enabled: Vec<bool>,
    base_locks_free: Option<Vec<T>>,
    inv_cones: Vec<BTreeSet<String>>,
    lemma_cone: BTreeSet<String>,
    init_cone: BTreeSet<String>,
    const_cone: BTreeSet<String>,
}

pub struct WorkerSession {
    solver: Solver,
    guard: Instant,
    base_declared: term::Set,
    depth1_declared: term::Set,
    claims_pushed: bool,
    #[cfg(test)]
    solver_starts: usize,
    #[cfg(test)]
    resets: usize,
    #[cfg(test)]
    fast_decisions: usize,
}

enum CheckOutcome {
    Killed(String, String),
    AllUnsat,
    Fallback,
    SolverErr,
}

fn has_unsupported_val(v: &Val) -> bool {
    match v {
        Val::Map(_) | Val::Set { .. } | Val::Opaque(_) => true,
        Val::Option { inner, .. } => has_unsupported_val(inner),
        Val::Result { good, bad, .. } => has_unsupported_val(good) || has_unsupported_val(bad),
        Val::Struct(_, fields) => fields.values().any(has_unsupported_val),
        Val::Array(items) | Val::Tuple(items) => items.iter().any(has_unsupported_val),
        Val::Enum { cases, .. } => cases.iter().any(has_unsupported_val),
        Val::Range(a, b, _) => has_unsupported_val(a) || has_unsupported_val(b),
        Val::Bool(_)
        | Val::Int { .. }
        | Val::MathInt(_)
        | Val::Words { .. }
        | Val::Slice { .. }
        | Val::Pid { .. }
        | Val::Lits(..)
        | Val::Ref(_)
        | Val::Ptr { .. }
        | Val::Unit
        | Val::Never
        | Val::Lit(..)
        | Val::Procs(_)
        | Val::Proc(_)
        | Val::Seq(_) => false,
    }
}

fn state_supported(state: &State) -> bool {
    state.globals.values().all(|v| !has_unsupported_val(v))
        && state.slots.iter().all(|s| s.locals.values().all(|v| !has_unsupported_val(v)))
}

fn locks_free_terms(terms: &mut Terms, state: &State) -> Option<Vec<T>> {
    let mut out = Vec::new();
    for (name, val) in &state.globals {
        if !name.ends_with(" is locked") {
            continue;
        }
        let Val::Bool(t) = val else { return None };
        out.push(terms.not(*t));
    }
    Some(out)
}

fn state_locks_all_false(terms: &Terms, state: &State) -> bool {
    for (name, val) in &state.globals {
        if !name.ends_with(" is locked") {
            continue;
        }
        let Val::Bool(t) = val else { return false };
        if terms.as_bool(*t) != Some(false) {
            return false;
        }
    }
    true
}

fn eq_val(terms: &mut Terms, a: &Val, b: &Val, out: &mut Vec<T>) -> Option<()> {
    match (a, b) {
        (Val::Bool(x), Val::Bool(y)) | (Val::Int { t: x, .. }, Val::Int { t: y, .. }) => out.push(terms.eq(*x, *y)),
        (Val::Words { len: la, words: wa, .. }, Val::Words { len: lb, words: wb, .. })
        | (Val::Slice { len: la, words: wa, .. }, Val::Slice { len: lb, words: wb, .. }) => {
            out.push(terms.eq(*la, *lb));
            out.push(terms.eq(*wa, *wb));
        }
        (Val::Pid { set: sa, index: ia }, Val::Pid { set: sb, index: ib }) => {
            out.push(terms.eq(*sa, *sb));
            out.push(terms.eq(*ia, *ib));
        }
        (Val::Option { some: sa, inner: ia }, Val::Option { some: sb, inner: ib }) => {
            out.push(terms.eq(*sa, *sb));
            eq_val(terms, ia, ib, out)?;
        }
        (Val::Result { ok: oa, good: ga, bad: ba }, Val::Result { ok: ob, good: gb, bad: bb }) => {
            out.push(terms.eq(*oa, *ob));
            eq_val(terms, ga, gb, out)?;
            eq_val(terms, ba, bb, out)?;
        }
        (Val::Struct(na, fa), Val::Struct(nb, fb)) if na == nb && fa.len() == fb.len() => {
            for (k, va) in fa {
                eq_val(terms, va, fb.get(k)?, out)?;
            }
        }
        (Val::Array(ia), Val::Array(ib)) | (Val::Tuple(ia), Val::Tuple(ib)) if ia.len() == ib.len() => {
            for (va, vb) in ia.iter().zip(ib) {
                eq_val(terms, va, vb, out)?;
            }
        }
        (Val::Enum { name: na, tag: ta, cases: ca }, Val::Enum { name: nb, tag: tb, cases: cb })
            if na == nb && ca.len() == cb.len() =>
        {
            out.push(terms.eq(*ta, *tb));
            for (va, vb) in ca.iter().zip(cb) {
                eq_val(terms, va, vb, out)?;
            }
        }
        (Val::Unit, Val::Unit) | (Val::Never, Val::Never) => {}
        _ => return None,
    }
    Some(())
}

fn state_eq(terms: &mut Terms, a: &State, b: &State) -> Option<Vec<T>> {
    if a.globals.len() != b.globals.len() || a.slots.len() != b.slots.len() {
        return None;
    }
    let mut out = Vec::new();
    for (name, va) in &a.globals {
        eq_val(terms, va, b.globals.get(name)?, &mut out)?;
    }
    for (sa, sb) in a.slots.iter().zip(&b.slots) {
        if sa.set != sb.set || sa.locals.len() != sb.locals.len() {
            return None;
        }
        out.push(terms.eq(sa.pc, sb.pc));
        out.push(terms.eq(sa.exists, sb.exists));
        out.push(terms.eq(sa.index, sb.index));
        for (name, va) in &sa.locals {
            eq_val(terms, va, sb.locals.get(name)?, &mut out)?;
        }
    }
    Some(out)
}

fn token_idents(tokens: &[Token], out: &mut BTreeSet<String>) {
    for t in tokens {
        if t.kind == lexer::Kind::Ident {
            out.insert(t.text.clone());
        }
    }
}

fn collect_rust_calls(items: &[RustItem], fn_calls: &mut BTreeMap<String, BTreeSet<String>>, const_roots: &mut BTreeSet<String>) {
    for item in items {
        match item.keyword.as_str() {
            "fn" => {
                if let Some(name) = &item.name {
                    let entry = fn_calls.entry(name.clone()).or_default();
                    token_idents(&item.body, entry);
                }
            }
            "const" | "static" => {
                token_idents(&item.body, const_roots);
            }
            "impl" => {
                let Some(open) = item.body.iter().position(|t| t.is("{")) else { continue };
                let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { continue };
                let inner = &item.body[open + 1..close];
                let mut i = 0;
                while i < inner.len() {
                    if inner[i].is("fn") {
                        if let Some(name) = inner.get(i + 1).filter(|t| t.is_ident()).map(|t| t.text.clone()) {
                            let mut depth = 0i32;
                            let mut opened = false;
                            let mut end = i + 2;
                            while let Some(t) = inner.get(end) {
                                if t.kind != lexer::Kind::Literal {
                                    if matches!(t.text.as_str(), "(" | "[" | "{") {
                                        depth += 1;
                                        opened |= t.is("{");
                                    } else if matches!(t.text.as_str(), ")" | "]" | "}") {
                                        depth -= 1;
                                        if opened && depth == 0 && t.is("}") {
                                            end += 1;
                                            break;
                                        }
                                    }
                                }
                                end += 1;
                            }
                            let entry = fn_calls.entry(name).or_default();
                            token_idents(&inner[i + 2..end], entry);
                            i = end;
                            continue;
                        }
                    } else if matches!(inner[i].text.as_str(), "const" | "static") {
                        let start = i;
                        while i < inner.len() && !inner[i].is(";") {
                            i += 1;
                        }
                        token_idents(&inner[start..i], const_roots);
                    }
                    i += 1;
                }
            }
            "mod" => {
                if let Some(src) = &item.module_source {
                    if let Ok(tokens) = lexer::lex(src) {
                        if let Ok(parsed) = crate::parser::parse(tokens) {
                            collect_rust_calls(&parsed.rust_items, fn_calls, const_roots);
                        } else {
                            let Ok(tokens) = lexer::lex(src) else { continue };
                            token_idents(&tokens, const_roots);
                        }
                    }
                } else if let (Some(open), Some(close)) = (
                    item.body.iter().position(|t| t.is("{")),
                    item.body.iter().rposition(|t| t.is("}")),
                ) {
                    let inner = item.body[open + 1..close].to_vec();
                    if let Ok(parsed) = crate::parser::parse(inner) {
                        collect_rust_calls(&parsed.rust_items, fn_calls, const_roots);
                    } else {
                        token_idents(&item.body[open + 1..close], const_roots);
                    }
                }
            }
            _ => {}
        }
    }
}

fn close_calls(fn_calls: &BTreeMap<String, BTreeSet<String>>, roots: &BTreeSet<String>) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut stack: Vec<String> = roots.iter().cloned().collect();
    while let Some(name) = stack.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some(callees) = fn_calls.get(&name) {
            stack.extend(callees.iter().cloned());
        }
    }
    seen
}

fn goal_of(inv: &Invariant, lemma: bool) -> Goal<'_> {
    Goal {
        name: &inv.name,
        line: inv.expr.first().map_or(0, |t| t.line),
        expr: &inv.expr,
        step: false,
        helper: false,
        lemma,
        given: false,
        by: None,
        pre_all: inv.pre == crate::ast::PreScope::All,
    }
}

fn site_terms(sites: &[Site], kind: Kind) -> Vec<T> {
    sites.iter().filter(|s| s.kind == kind).map(|s| s.when).collect()
}

fn negated_sites(terms: &mut Terms, sites: &[Site], include_overflow: bool) -> Vec<T> {
    let mut out = Vec::new();
    for s in sites {
        if s.kind == Kind::Panic || (include_overflow && s.kind == Kind::Overflow) {
            out.push(terms.not(s.when));
        }
    }
    out
}

fn declare_and_assert(terms: &Terms, asserted: &[T], declared: &mut term::Set, out: &mut String) {
    for &t in asserted {
        if terms.as_bool(t) == Some(true) {
            continue;
        }
        terms.declare(t, declared, out);
        out.push_str(&format!("(assert {})\n", terms.text(t)));
    }
}

fn check_sat_fresh(terms: &Terms, asserted: &[T], solver: &mut Solver, base_declared: &term::Set, guard: Instant) -> Result<Verdict, Halt> {
    if asserted.iter().any(|&t| terms.as_bool(t) == Some(false)) {
        return Ok(Verdict::Unsat);
    }
    let mut declared = base_declared.clone();
    let mut script = String::new();
    declare_and_assert(terms, asserted, &mut declared, &mut script);
    solver.push()?;
    let res = (|| {
        if !script.is_empty() {
            solver.send(&script)?;
        }
        let meter = Meter::new(solver::scale(QUERY_WORK), guard);
        solver.check_again(&meter)
    })();
    let pop_res = solver.pop();
    if let Err(err) = res {
        return Err(err);
    }
    pop_res?;
    res
}

#[allow(clippy::too_many_arguments)]
fn eval_init_checks(
    world: &super::eval::World,
    state: &State,
    terms: &mut Terms,
    init: &State,
    start_sites: &[Site],
    program: &Program,
    inv_indices: &[usize],
    lemmas: &[Invariant],
    check_panic: bool,
    check_overflow: bool,
    solver: &mut Solver,
    base_declared: &term::Set,
    guard: Instant,
) -> CheckOutcome {
    let overflow_mode = if check_overflow { Overflow::Excluded } else { Overflow::Wraps };
    let start_guards = negated_sites(terms, start_sites, check_overflow);
    if check_panic {
        for s in start_sites.iter().filter(|s| s.kind == Kind::Panic) {
            match check_sat_fresh(terms, &[s.when], solver, base_declared, guard) {
                Ok(Verdict::Unsat) => {}
                Ok(Verdict::Sat) => return CheckOutcome::Killed("panic".to_owned(), "panics in the initial state".to_owned()),
                Ok(Verdict::Unknown) => return CheckOutcome::Fallback,
                Err(_) => return CheckOutcome::SolverErr,
            }
        }
    }
    if check_overflow {
        for s in start_sites.iter().filter(|s| s.kind == Kind::Overflow) {
            match check_sat_fresh(terms, &[s.when], solver, base_declared, guard) {
                Ok(Verdict::Unsat) => {}
                Ok(Verdict::Sat) => return CheckOutcome::Killed("overflow".to_owned(), "overflows in the initial state".to_owned()),
                Ok(Verdict::Unknown) => return CheckOutcome::Fallback,
                Err(_) => return CheckOutcome::SolverErr,
            }
        }
    }
    let keys = Keys::new();
    for &idx in inv_indices {
        let inv = &program.invariants[idx];
        let goal = goal_of(inv, false);
        let Ok(cl) = infer::claim_in(world, state, terms, (init, None), &goal, Reading::Claim(Vec::new()), overflow_mode, (&keys, &[])) else {
            return CheckOutcome::Fallback;
        };
        if cl.partial || cl.sought {
            return CheckOutcome::Fallback;
        }
        if check_panic {
            for p in &cl.panics {
                let mut a = start_guards.clone();
                a.push(p.when);
                match check_sat_fresh(terms, &a, solver, base_declared, guard) {
                    Ok(Verdict::Unsat) => {}
                    Ok(Verdict::Sat) => return CheckOutcome::Killed("panic".to_owned(), format!("`{}` panics in the initial state", inv.name)),
                    Ok(Verdict::Unknown) => return CheckOutcome::Fallback,
                    Err(_) => return CheckOutcome::SolverErr,
                }
            }
        }
        if check_overflow {
            for o in &cl.overflows {
                let mut a = start_guards.clone();
                a.push(o.when);
                match check_sat_fresh(terms, &a, solver, base_declared, guard) {
                    Ok(Verdict::Unsat) => {}
                    Ok(Verdict::Sat) => return CheckOutcome::Killed("overflow".to_owned(), format!("`{}` overflows in the initial state", inv.name)),
                    Ok(Verdict::Unknown) => return CheckOutcome::Fallback,
                    Err(_) => return CheckOutcome::SolverErr,
                }
            }
        }
        let not_holds = terms.not(cl.holds);
        let mut a = start_guards.clone();
        a.push(not_holds);
        match check_sat_fresh(terms, &a, solver, base_declared, guard) {
            Ok(Verdict::Unsat) => {}
            Ok(Verdict::Sat) => {
                let mut pure_kill = a;
                for p in &cl.panics {
                    pure_kill.push(terms.not(p.when));
                }
                for o in &cl.overflows {
                    pure_kill.push(terms.not(o.when));
                }
                return match check_sat_fresh(terms, &pure_kill, solver, base_declared, guard) {
                    Ok(Verdict::Sat) => CheckOutcome::Killed(inv.name.clone(), "broken in the initial state".to_owned()),
                    Ok(_) => CheckOutcome::Fallback,
                    Err(_) => CheckOutcome::SolverErr,
                };
            }
            Ok(Verdict::Unknown) => return CheckOutcome::Fallback,
            Err(_) => return CheckOutcome::SolverErr,
        }
    }
    for lem in lemmas {
        let goal = goal_of(lem, true);
        let Ok(cl) = infer::claim_in(world, state, terms, (init, None), &goal, Reading::Claim(Vec::new()), overflow_mode, (&keys, &[])) else {
            return CheckOutcome::Fallback;
        };
        if cl.partial || cl.sought {
            return CheckOutcome::Fallback;
        }
        if check_panic {
            for p in &cl.panics {
                let mut a = start_guards.clone();
                a.push(p.when);
                match check_sat_fresh(terms, &a, solver, base_declared, guard) {
                    Ok(Verdict::Unsat) => {}
                    Ok(_) => return CheckOutcome::Fallback,
                    Err(_) => return CheckOutcome::SolverErr,
                }
            }
        }
        if check_overflow {
            for o in &cl.overflows {
                let mut a = start_guards.clone();
                a.push(o.when);
                match check_sat_fresh(terms, &a, solver, base_declared, guard) {
                    Ok(Verdict::Unsat) => {}
                    Ok(_) => return CheckOutcome::Fallback,
                    Err(_) => return CheckOutcome::SolverErr,
                }
            }
        }
        let not_holds = terms.not(cl.holds);
        let mut a = start_guards.clone();
        a.push(not_holds);
        match check_sat_fresh(terms, &a, solver, base_declared, guard) {
            Ok(Verdict::Unsat) => {}
            Ok(_) => return CheckOutcome::Fallback,
            Err(_) => return CheckOutcome::SolverErr,
        }
    }
    CheckOutcome::AllUnsat
}

#[allow(clippy::too_many_arguments)]
fn eval_transition_checks(
    world: &super::eval::World,
    base_state: &State,
    base_init: &State,
    base_starts: &[T],
    base_start_sites: &[Site],
    allow_one_step_kill: bool,
    terms: &mut Terms,
    trs: &[Transition],
    program: &Program,
    proved_invs: &[usize],
    lemmas: &[Invariant],
    check_panic: bool,
    check_overflow: bool,
    solver: &mut Solver,
    depth1_declared: &term::Set,
    guard: Instant,
) -> CheckOutcome {
    let overflow_mode = if check_overflow { Overflow::Excluded } else { Overflow::Wraps };
    let keys = Keys::new();
    let eq_init = if allow_one_step_kill { state_eq(terms, base_state, base_init) } else { None };
    let start_guards = if allow_one_step_kill { negated_sites(terms, base_start_sites, check_overflow) } else { Vec::new() };
    let mut inductive_failed = false;
    for tr in trs {
        if tr.drawn {
            return CheckOutcome::Fallback;
        }
        let mut step_when = tr.when.clone();
        step_when.extend(&tr.tallied.bounds);
        let tr_guards = negated_sites(terms, &tr.sites, check_overflow);
        if check_panic {
            for s in site_terms(&tr.sites, Kind::Panic) {
                let mut a = step_when.clone();
                a.push(s);
                match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                    Ok(Verdict::Unsat) => {}
                    Ok(Verdict::Sat) => {
                        if let (true, Some(eq)) = (tr.from == 0, &eq_init) {
                            let mut one = eq.clone();
                            one.extend(base_starts);
                            one.extend(&start_guards);
                            one.extend(&step_when);
                            one.push(s);
                            match check_sat_fresh(terms, &one, solver, depth1_declared, guard) {
                                Ok(Verdict::Sat) => return CheckOutcome::Killed("panic".to_owned(), "panics in one step from the initial state".to_owned()),
                                Ok(_) => {}
                                Err(_) => return CheckOutcome::SolverErr,
                            }
                        }
                        inductive_failed = true;
                    }
                    Ok(Verdict::Unknown) => inductive_failed = true,
                    Err(_) => return CheckOutcome::SolverErr,
                }
            }
        }
        if check_overflow {
            for s in site_terms(&tr.sites, Kind::Overflow) {
                let mut a = step_when.clone();
                a.push(s);
                match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                    Ok(Verdict::Unsat) => {}
                    Ok(Verdict::Sat) => {
                        if let (true, Some(eq)) = (tr.from == 0, &eq_init) {
                            let mut one = eq.clone();
                            one.extend(base_starts);
                            one.extend(&start_guards);
                            one.extend(&step_when);
                            one.push(s);
                            match check_sat_fresh(terms, &one, solver, depth1_declared, guard) {
                                Ok(Verdict::Sat) => return CheckOutcome::Killed("overflow".to_owned(), "overflows in one step from the initial state".to_owned()),
                                Ok(_) => {}
                                Err(_) => return CheckOutcome::SolverErr,
                            }
                        }
                        inductive_failed = true;
                    }
                    Ok(Verdict::Unknown) => inductive_failed = true,
                    Err(_) => return CheckOutcome::SolverErr,
                }
            }
        }
        for &idx in proved_invs {
            let inv = &program.invariants[idx];
            let goal = goal_of(inv, false);
            let Ok(cl) = infer::claim_in(world, base_state, terms, (&tr.next, None), &goal, Reading::Claim(Vec::new()), overflow_mode, (&keys, &[])) else {
                inductive_failed = true;
                continue;
            };
            if cl.partial || cl.sought {
                inductive_failed = true;
                continue;
            }
            if check_panic {
                for p in &cl.panics {
                    let mut a = step_when.clone();
                    a.extend(&tr_guards);
                    a.push(p.when);
                    match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                        Ok(Verdict::Unsat) => {}
                        Ok(_) => inductive_failed = true,
                        Err(_) => return CheckOutcome::SolverErr,
                    }
                }
            }
            if check_overflow {
                for o in &cl.overflows {
                    let mut a = step_when.clone();
                    a.extend(&tr_guards);
                    a.push(o.when);
                    match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                        Ok(Verdict::Unsat) => {}
                        Ok(_) => inductive_failed = true,
                        Err(_) => return CheckOutcome::SolverErr,
                    }
                }
            }
            let not_holds = terms.not(cl.holds);
            let mut a = step_when.clone();
            a.extend(&tr_guards);
            a.push(not_holds);
            match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                Ok(Verdict::Unsat) => {}
                Ok(Verdict::Sat) => {
                    if let (true, Some(eq)) = (tr.from == 0, &eq_init) {
                        let mut one = eq.clone();
                        one.extend(base_starts);
                        one.extend(&start_guards);
                        one.extend(&tr_guards);
                        for p in &cl.panics {
                            one.push(terms.not(p.when));
                        }
                        for o in &cl.overflows {
                            one.push(terms.not(o.when));
                        }
                        one.extend(&step_when);
                        one.push(not_holds);
                        match check_sat_fresh(terms, &one, solver, depth1_declared, guard) {
                            Ok(Verdict::Sat) => return CheckOutcome::Killed(inv.name.clone(), "broken in one step from the initial state".to_owned()),
                            Ok(_) => {}
                            Err(_) => return CheckOutcome::SolverErr,
                        }
                    }
                    inductive_failed = true;
                }
                Ok(Verdict::Unknown) => inductive_failed = true,
                Err(_) => return CheckOutcome::SolverErr,
            }
        }
        for lem in lemmas {
            let goal = goal_of(lem, true);
            let Ok(cl) = infer::claim_in(world, base_state, terms, (&tr.next, None), &goal, Reading::Claim(Vec::new()), overflow_mode, (&keys, &[])) else {
                inductive_failed = true;
                continue;
            };
            if cl.partial || cl.sought {
                inductive_failed = true;
                continue;
            }
            if check_panic {
                for p in &cl.panics {
                    let mut a = step_when.clone();
                    a.extend(&tr_guards);
                    a.push(p.when);
                    match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                        Ok(Verdict::Unsat) => {}
                        Ok(_) => inductive_failed = true,
                        Err(_) => return CheckOutcome::SolverErr,
                    }
                }
            }
            if check_overflow {
                for o in &cl.overflows {
                    let mut a = step_when.clone();
                    a.extend(&tr_guards);
                    a.push(o.when);
                    match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                        Ok(Verdict::Unsat) => {}
                        Ok(_) => inductive_failed = true,
                        Err(_) => return CheckOutcome::SolverErr,
                    }
                }
            }
            let not_holds = terms.not(cl.holds);
            let mut a = step_when.clone();
            a.extend(&tr_guards);
            a.push(not_holds);
            match check_sat_fresh(terms, &a, solver, depth1_declared, guard) {
                Ok(Verdict::Unsat) => {}
                Ok(_) => inductive_failed = true,
                Err(_) => return CheckOutcome::SolverErr,
            }
        }
    }
    if inductive_failed { CheckOutcome::Fallback } else { CheckOutcome::AllUnsat }
}

impl<'a> BaseContext<'a> {
    pub fn build(program: &'a Program, selected: &'a [String], proved: &BTreeSet<String>) -> Option<Self> {
        if program.procs.is_empty()
            || program.invariants.is_empty()
            || program.fine
            || program.fair
            || !program.recoveries.is_empty()
            || !program.transitions.is_empty()
            || !program.refinements.is_empty()
            || !program.monitors.is_empty()
            || !program.properties.is_empty()
            || proved.is_empty()
        {
            return None;
        }
        if program.invariants.iter().chain(&program.lemmas).any(|i| i.by.is_some()) {
            return None;
        }
        let inv_names: BTreeSet<&str> = program.invariants.iter().filter(|i| i.claimed(selected)).map(|i| i.name.as_str()).collect();
        for id in proved {
            if !inv_names.contains(id.as_str()) && !matches!(id.as_str(), "panic" | "overflow" | "deadlock" | "leak") {
                return None;
            }
        }
        let check_panic = proved.contains("panic");
        let check_overflow = proved.contains("overflow");
        let check_deadlock = proved.contains("deadlock");
        let proved_invs: Vec<usize> = program
            .invariants
            .iter()
            .enumerate()
            .filter(|(_, inv)| inv.claimed(selected) && proved.contains(&inv.name))
            .map(|(i, _)| i)
            .collect();
        if proved_invs.is_empty() && !check_panic && !check_overflow {
            return None;
        }

        let mut terms = Terms::default();
        let setup = Setup {
            program,
            selected,
            unlimited: false,
            pinned: &[],
            offsets: &[],
            witnesses: false,
            asked: &[],
            most: None,
            promise: None,
            facts: Vec::new(),
            ordered: false,
        };
        let system = steps::build(&setup, &mut terms).ok()?;
        if system.partial()
            || !system.world.weak.is_empty()
            || system.start_drawn
            || system.transitions.iter().any(|t| t.drawn)
            || !state_supported(&system.state)
            || !state_supported(&system.init)
        {
            return None;
        }

        let mut fn_calls = BTreeMap::new();
        let mut const_roots = BTreeSet::new();
        collect_rust_calls(&program.rust_items, &mut fn_calls, &mut const_roots);
        for p in &program.params {
            token_idents(&p.value, &mut const_roots);
        }
        for proc in &program.procs {
            if let Some((_, lo, hi)) = &proc.index {
                token_idents(lo, &mut const_roots);
                token_idents(hi, &mut const_roots);
            }
        }
        let const_cone = close_calls(&fn_calls, &const_roots);

        let mut init_roots = BTreeSet::new();
        for s in &program.shared {
            token_idents(&s.init, &mut init_roots);
            if let SharedKind::AtomicArray { len, .. } = &s.kind {
                token_idents(len, &mut const_roots);
            } else if let SharedKind::Mutex { len: Some(len), .. } = &s.kind {
                token_idents(len, &mut const_roots);
            }
        }
        for a in &program.auxes {
            token_idents(&a.init, &mut init_roots);
        }
        for m in &program.models {
            for c in &m.constraints {
                token_idents(c, &mut init_roots);
            }
        }
        let init_cone = close_calls(&fn_calls, &init_roots);
        let const_cone = {
            let mut merged = const_cone;
            merged.extend(close_calls(&fn_calls, &const_roots));
            merged
        };

        let mut proc_cones = Vec::with_capacity(program.procs.len());
        for proc in &program.procs {
            let mut roots = BTreeSet::new();
            crate::ast::walk(&proc.body, &mut |s| {
                if let Ok(toks) = lexer::lex(&s.source) {
                    token_idents(&toks, &mut roots);
                }
            });
            proc_cones.push(close_calls(&fn_calls, &roots));
        }

        let mut inv_cones = Vec::with_capacity(program.invariants.len());
        for inv in &program.invariants {
            let mut roots = BTreeSet::new();
            token_idents(&inv.expr, &mut roots);
            inv_cones.push(close_calls(&fn_calls, &roots));
        }

        let mut lemma_roots = BTreeSet::new();
        for lem in &program.lemmas {
            token_idents(&lem.expr, &mut lemma_roots);
        }
        let lemma_cone = close_calls(&fn_calls, &lemma_roots);

        let keys = Keys::new();
        let mut base_pre_invs = Vec::with_capacity(proved_invs.len());
        for &idx in &proved_invs {
            let inv = &program.invariants[idx];
            let goal = goal_of(inv, false);
            let cl = infer::claim(&system, &mut terms, (&system.state, None), &goal, Reading::Assume(Vec::new()), Overflow::Wraps, (&keys, &[])).ok()?;
            if cl.partial || cl.sought {
                return None;
            }
            base_pre_invs.push((idx, cl.holds));
        }
        let mut base_pre_lemmas = Vec::with_capacity(program.lemmas.len());
        for lem in &program.lemmas {
            let goal = goal_of(lem, true);
            let cl = infer::claim(&system, &mut terms, (&system.state, None), &goal, Reading::Assume(Vec::new()), Overflow::Wraps, (&keys, &[])).ok()?;
            if cl.partial || cl.sought {
                return None;
            }
            base_pre_lemmas.push(cl.holds);
        }

        let base_locks_free = if state_locks_all_false(&terms, &system.init)
            && system.transitions.iter().all(|tr| state_locks_all_false(&terms, &tr.next))
        {
            locks_free_terms(&mut terms, &system.state)
        } else {
            None
        };

        let guard = Instant::now() + solver::hang_guard();
        let mut check_solver = Solver::start(guard).ok()?;
        let mut base_declared = term::Set::default();
        let mut shape_script = String::new();
        declare_and_assert(&terms, &system.shape, &mut base_declared, &mut shape_script);
        if !shape_script.is_empty() {
            check_solver.send(&shape_script).ok()?;
        }

        let mut proc_stops_always_enabled = vec![true; program.procs.len()];
        for stop in &system.stops {
            let set = system.state.slots[stop.slot].set;
            if terms.as_bool(stop.enabled) == Some(true) {
                continue;
            }
            let enabled_when_free = base_locks_free.as_ref().is_some_and(|lf| {
                let mut check = lf.clone();
                check.push(terms.not(stop.enabled));
                check_sat_fresh(&terms, &check, &mut check_solver, &base_declared, guard).ok() == Some(Verdict::Unsat)
            });
            if !enabled_when_free {
                proc_stops_always_enabled[set] = false;
            }
        }

        match eval_init_checks(
            &system.world,
            &system.state,
            &mut terms,
            &system.init,
            &system.start_sites,
            program,
            &proved_invs,
            &program.lemmas,
            check_panic,
            check_overflow,
            &mut check_solver,
            &base_declared,
            guard,
        ) {
            CheckOutcome::AllUnsat => {}
            _ => return None,
        }

        let mut depth1_declared = base_declared.clone();
        let mut pre_terms: Vec<T> = base_pre_invs.iter().map(|(_, t)| *t).collect();
        pre_terms.extend(&base_pre_lemmas);
        let mut pre_script = String::new();
        declare_and_assert(&terms, &pre_terms, &mut depth1_declared, &mut pre_script);
        check_solver.push().ok()?;
        if !pre_script.is_empty() {
            check_solver.send(&pre_script).ok()?;
        }
        let step_ok = eval_transition_checks(
            &system.world,
            &system.state,
            &system.init,
            &system.starts,
            &system.start_sites,
            false,
            &mut terms,
            &system.transitions,
            program,
            &proved_invs,
            &program.lemmas,
            check_panic,
            check_overflow,
            &mut check_solver,
            &depth1_declared,
            guard,
        );
        let _ = check_solver.pop();
        match step_ok {
            CheckOutcome::AllUnsat => {}
            _ => return None,
        }

        terms.settle();
        Some(BaseContext {
            program,
            terms,
            system,
            proved_invs,
            check_panic,
            check_overflow,
            check_deadlock,
            base_pre_invs,
            base_pre_lemmas,
            proc_cones,
            proc_stops_always_enabled,
            base_locks_free,
            inv_cones,
            lemma_cone,
            init_cone,
            const_cone,
        })
    }
}

impl WorkerSession {
    pub fn open(base: &BaseContext<'_>) -> Option<Self> {
        let guard = Instant::now() + solver::hang_guard();
        let mut solver = Solver::start(guard).ok()?;
        let mut base_declared = term::Set::default();
        let mut script = String::new();
        declare_and_assert(&base.terms, &base.system.shape, &mut base_declared, &mut script);
        if !script.is_empty() {
            solver.send(&script).ok()?;
        }
        Some(WorkerSession {
            solver,
            guard,
            depth1_declared: base_declared.clone(),
            base_declared,
            claims_pushed: false,
            #[cfg(test)]
            solver_starts: 1,
            #[cfg(test)]
            resets: 0,
            #[cfg(test)]
            fast_decisions: 0,
        })
    }

    #[cfg(test)]
    pub fn solver_starts(&self) -> usize {
        self.solver_starts
    }

    #[cfg(test)]
    pub fn resets(&self) -> usize {
        self.resets
    }

    #[cfg(test)]
    pub fn fast_decisions(&self) -> usize {
        self.fast_decisions
    }

    /// Lets the time of the session run out.
    #[cfg(test)]
    pub fn expire(&mut self) {
        self.guard = Instant::now();
        self.solver.wait_until(self.guard);
    }

    fn recover(&mut self, base: &BaseContext<'_>) {
        #[cfg(test)]
        {
            self.resets += 1;
        }
        self.claims_pushed = false;
        // A long audit outlasts the time that the session began with, and each question after it would fail.
        self.guard = Instant::now() + solver::hang_guard();
        self.solver.wait_until(self.guard);
        let _ = self.solver.reset();
        self.base_declared.clear();
        self.depth1_declared.clear();
        let mut script = String::new();
        declare_and_assert(&base.terms, &base.system.shape, &mut self.base_declared, &mut script);
        self.depth1_declared.clone_from(&self.base_declared);
        if !script.is_empty() {
            let _ = self.solver.send(&script);
        }
    }

    fn ensure_base_claims(&mut self, base: &BaseContext<'_>) -> bool {
        if self.claims_pushed {
            return true;
        }
        let mut pre: Vec<T> = base.base_pre_invs.iter().map(|(_, t)| *t).collect();
        pre.extend(&base.base_pre_lemmas);
        let mut declared = self.base_declared.clone();
        let mut script = String::new();
        declare_and_assert(&base.terms, &pre, &mut declared, &mut script);
        if self.solver.push().is_err() {
            self.recover(base);
            return false;
        }
        if !script.is_empty() && self.solver.send(&script).is_err() {
            self.recover(base);
            return false;
        }
        self.depth1_declared = declared;
        self.claims_pushed = true;
        true
    }

    fn pop_base_claims(&mut self, base: &BaseContext<'_>) {
        if self.claims_pushed {
            if self.solver.pop().is_err() {
                self.recover(base);
                return;
            }
            self.depth1_declared.clone_from(&self.base_declared);
            self.claims_pushed = false;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bmc_kill_mutant(
        &mut self,
        base: &BaseContext<'_>,
        world: &super::eval::World,
        terms: &mut Terms,
        init_state: &State,
        init_sites: &[Site],
        affected_procs: &[usize],
        all_trs: &[Transition],
        mutated: &Program,
    ) -> Option<FastVerdict> {
        if !base.system.mirrored.is_empty()
            || !base.system.world.mail.families.is_empty()
            || base.system.state.globals.values().any(|v| matches!(v, Val::Opaque(_)))
        {
            return None;
        }
        let mut mutant_trs: Vec<&Transition> = base
            .system
            .transitions
            .iter()
            .filter(|tr| !affected_procs.contains(&base.system.state.slots[tr.slot].set))
            .collect();
        mutant_trs.extend(all_trs.iter());
        if mutant_trs.is_empty() || mutant_trs.len() > MUTATE_BMC_MAX_STEPS || mutant_trs.iter().any(|t| t.drawn) {
            return None;
        }

        let now = facts::view(terms, &base.system.state);
        let all_states: Vec<&State> = std::iter::once(init_state).chain(mutant_trs.iter().map(|t| &t.next)).collect();
        let mut unknown = facts::unknown(terms, &base.system.state, &all_states);
        unknown.extend(base.system.witnesses.global_count_vars(&base.system.state));
        if mutant_trs.iter().any(|s| {
            let ends = s.sites.iter().filter(|site| site.kind.ends()).map(|site| site.when);
            s.when.iter().copied().chain(s.tallied.bounds.iter().copied()).chain(ends).any(|t| facts::reads(terms, t, &unknown))
        }) {
            return None;
        }

        let all_vars = leaves(&now, &now, &base.system.state);
        let all_first = leaves(&now, &facts::view(terms, init_state), init_state);
        let mut active_indices = Vec::new();
        let mut vars = Vec::new();
        let mut init_vals = Vec::new();
        let mut seen_vars = term::Set::default();
        for (idx, (v, init_v)) in all_vars.iter().zip(&all_first).enumerate() {
            if let (Some(var_t), Some(init_t)) = (*v, *init_v) {
                if !unknown.contains(&var_t) && seen_vars.insert(var_t) {
                    active_indices.push(idx);
                    vars.push(var_t);
                    init_vals.push(init_t);
                }
            }
        }
        let steps: Vec<(&Transition, Vec<Option<T>>)> = mutant_trs
            .iter()
            .map(|&s| {
                let after_all = leaves(&now, &facts::view(terms, &s.next), &s.next);
                let after = active_indices.iter().map(|&idx| after_all[idx]).collect();
                (s, after)
            })
            .collect();

        let mut fixed_consts: term::Set = base.system.params.iter().map(|(_, t, _)| *t).collect();
        for slot in &base.system.state.slots {
            fixed_consts.insert(slot.index);
            fixed_consts.insert(slot.exists);
        }
        let mut init_roots = init_vals.clone();
        init_roots.extend(&base.system.starts);
        if terms.constants(&init_roots).into_iter().any(|c| !fixed_consts.contains(&c)) {
            return None;
        }

        let overflow_mode = if base.check_overflow { Overflow::Excluded } else { Overflow::Wraps };
        let keys = Keys::new();
        let mut inv_targets: Vec<(String, T)> = Vec::new();
        for &idx in &base.proved_invs {
            let inv = &mutated.invariants[idx];
            let goal = goal_of(inv, false);
            let Ok(cl) = infer::claim_in(
                world,
                &base.system.state,
                terms,
                (&base.system.state, None),
                &goal,
                Reading::Claim(Vec::new()),
                overflow_mode,
                (&keys, &[]),
            ) else {
                continue;
            };
            if cl.partial || cl.sought || facts::reads(terms, cl.holds, &unknown) {
                continue;
            }
            let mut conds = vec![terms.not(cl.holds)];
            for p in &cl.panics {
                conds.push(terms.not(p.when));
            }
            if base.check_overflow {
                for o in &cl.overflows {
                    conds.push(terms.not(o.when));
                }
            }
            if conds.iter().any(|&c| facts::reads(terms, c, &unknown)) {
                continue;
            }
            inv_targets.push((inv.name.clone(), terms.and(&conds)));
        }
        if inv_targets.is_empty() && !base.check_panic && !base.check_overflow {
            return None;
        }

        let state_var_set: term::Set = vars.iter().copied().collect();
        let step_choices: Vec<Vec<T>> = steps
            .iter()
            .map(|(step, after)| {
                let mut roots = step.when.clone();
                roots.extend(&step.tallied.bounds);
                roots.extend(step.sites.iter().filter(|s| s.kind.ends()).map(|s| s.when));
                roots.extend(after.iter().flatten().copied());
                terms
                    .constants(&roots)
                    .into_iter()
                    .filter(|c| !state_var_set.contains(c) && !fixed_consts.contains(c))
                    .collect()
            })
            .collect();
        let changes: Vec<bool> = (0..vars.len())
            .map(|i| steps.iter().any(|(_, after)| after[i].is_some_and(|t| t != vars[i])))
            .collect();

        self.pop_base_claims(base);
        let bmc_guard = self.guard.min(Instant::now() + Duration::from_millis(MUTATE_BMC_BUDGET_MS));
        if self.solver.push().is_err() {
            self.recover(base);
            return None;
        }
        let mut bmc_declared = self.base_declared.clone();
        let mut init_into: HashMap<T, T> = vars.iter().copied().zip(init_vals.iter().copied()).collect();
        let mut base_asserts = Vec::new();
        for &t in &base.system.starts {
            base_asserts.push(terms.moved(t, &mut init_into));
        }
        for site in init_sites.iter().filter(|s| s.kind.ends()) {
            let bad_start = terms.moved(site.when, &mut init_into);
            base_asserts.push(terms.not(bad_start));
        }
        let mut init_script = String::new();
        declare_and_assert(terms, &base_asserts, &mut bmc_declared, &mut init_script);
        if !init_script.is_empty() && self.solver.send(&init_script).is_err() {
            self.recover(base);
            return None;
        }

        let mut cur_state = init_vals;
        let mut found: Option<FastVerdict> = None;
        let mut solver_failed = false;
        'outer: for depth in 1..=MUTATE_BMC_MAX_DEPTH {
            if Instant::now() >= bmc_guard {
                break;
            }
            if depth >= 2 && (base.check_panic || base.check_overflow) {
                let base_into: HashMap<T, T> = vars.iter().copied().zip(cur_state.iter().copied()).collect();
                for (m, (step, _)) in steps.iter().enumerate() {
                    for site in &step.sites {
                        let claim = match site.kind {
                            Kind::Panic if base.check_panic => ("panic", "panics"),
                            Kind::Overflow if base.check_overflow => ("overflow", "overflows"),
                            _ => continue,
                        };
                        let mut into = base_into.clone();
                        for &c in &step_choices[m] {
                            let fresh_c = terms.fresh(&format!("__mbmc_p{depth}_{m}_{c}"), terms.sort(c));
                            into.insert(c, fresh_c);
                        }
                        let mut check: Vec<T> = step.when.iter().chain(&step.tallied.bounds).map(|&w| terms.moved(w, &mut into)).collect();
                        check.push(terms.moved(site.when, &mut into));
                        match check_sat_fresh(terms, &check, &mut self.solver, &bmc_declared, bmc_guard) {
                            Ok(Verdict::Sat) => {
                                found = Some(FastVerdict::Killed {
                                    claim: claim.0.to_owned(),
                                    reason: format!("{} in {depth} steps from the initial state", claim.1),
                                });
                                break 'outer;
                            }
                            Ok(_) => {}
                            Err(_) => {
                                solver_failed = true;
                                break 'outer;
                            }
                        }
                    }
                }
            }

            let next_state: Vec<T> = (0..vars.len())
                .map(|i| {
                    if changes[i] {
                        terms.fresh(&format!("__mbmc_s{depth}_{i}"), terms.sort(vars[i]))
                    } else {
                        cur_state[i]
                    }
                })
                .collect();
            let act_d = terms.fresh(&format!("__mbmc_act_{depth}"), Sort::Scalar(Scalar::Bv(32)));
            let step_count = terms.bv(32, steps.len() as u64);
            let mut step_asserts = vec![terms.cmp("bvult", act_d, step_count)];
            let base_into: HashMap<T, T> = vars.iter().copied().zip(cur_state.iter().copied()).collect();
            for (m, (step, after)) in steps.iter().enumerate() {
                let mut into = base_into.clone();
                for &c in &step_choices[m] {
                    let fresh_c = terms.fresh(&format!("__mbmc_c{depth}_{m}_{c}"), terms.sort(c));
                    into.insert(c, fresh_c);
                }
                let mut conds: Vec<T> = step.when.iter().chain(&step.tallied.bounds).map(|&w| terms.moved(w, &mut into)).collect();
                for site in step.sites.iter().filter(|s| s.kind.ends()) {
                    let bad_site = terms.moved(site.when, &mut into);
                    conds.push(terms.not(bad_site));
                }
                for (i, next_t) in next_state.iter().enumerate() {
                    if !changes[i] {
                        continue;
                    }
                    if let Some(after_t) = after[i] {
                        let moved = terms.moved(after_t, &mut into);
                        conds.push(terms.eq(*next_t, moved));
                    }
                }
                let body = terms.and(&conds);
                let act_is = terms.bv(32, m as u64);
                let chosen = terms.eq(act_d, act_is);
                step_asserts.push(terms.implies(chosen, body));
            }
            let mut step_script = String::new();
            declare_and_assert(terms, &step_asserts, &mut bmc_declared, &mut step_script);
            if !step_script.is_empty() && self.solver.send(&step_script).is_err() {
                solver_failed = true;
                break;
            }
            cur_state = next_state;

            if depth >= 2 {
                let mut bad_into: HashMap<T, T> = vars.iter().copied().zip(cur_state.iter().copied()).collect();
                for (inv_name, bad_inv) in &inv_targets {
                    let bad_d = terms.moved(*bad_inv, &mut bad_into);
                    if terms.as_bool(bad_d) == Some(false) {
                        continue;
                    }
                    match check_sat_fresh(terms, &[bad_d], &mut self.solver, &bmc_declared, bmc_guard) {
                        Ok(Verdict::Sat) => {
                            found = Some(FastVerdict::Killed {
                                claim: inv_name.clone(),
                                reason: format!("broken in {depth} steps from the initial state"),
                            });
                            break 'outer;
                        }
                        Ok(_) => {}
                        Err(_) => {
                            solver_failed = true;
                            break 'outer;
                        }
                    }
                }
            }
        }
        if solver_failed || self.solver.pop().is_err() {
            self.recover(base);
            return None;
        }
        found
    }

    pub fn check_mutant(&mut self, base: &BaseContext<'_>, mutated: &Program, mutated_fn: &str) -> Option<FastVerdict> {
        if base.const_cone.contains(mutated_fn) {
            return None;
        }
        let init_hit = base.init_cone.contains(mutated_fn);
        let lemma_hit = base.lemma_cone.contains(mutated_fn);
        let affected_procs: Vec<usize> = base
            .proc_cones
            .iter()
            .enumerate()
            .filter(|(_, cone)| cone.contains(mutated_fn))
            .map(|(i, _)| i)
            .collect();
        let affected_invs: Vec<usize> = base
            .proved_invs
            .iter()
            .copied()
            .filter(|&idx| base.inv_cones[idx].contains(mutated_fn))
            .collect();

        if !init_hit && !lemma_hit && affected_procs.is_empty() && affected_invs.is_empty() {
            return None;
        }

        let mut terms = base.terms.clone();
        let world = steps::refresh_functions(mutated, &base.system.world);

        if affected_invs.is_empty() && !lemma_hit {
            let mut init_override: Option<(State, Vec<Site>)> = None;
            if init_hit {
                self.pop_base_claims(base);
                let (init, sites, drawn) = steps::rebuild_init(mutated, &world, &base.system, &mut terms).ok()??;
                if drawn {
                    return None;
                }
                match eval_init_checks(
                    &world,
                    &base.system.state,
                    &mut terms,
                    &init,
                    &sites,
                    mutated,
                    &base.proved_invs,
                    &base.program.lemmas,
                    base.check_panic,
                    base.check_overflow,
                    &mut self.solver,
                    &self.base_declared,
                    self.guard,
                ) {
                    CheckOutcome::Killed(claim, reason) => {
                        #[cfg(test)]
                        {
                            self.fast_decisions += 1;
                        }
                        return Some(FastVerdict::Killed { claim, reason });
                    }
                    CheckOutcome::AllUnsat => {}
                    CheckOutcome::Fallback => return None,
                    CheckOutcome::SolverErr => {
                        self.recover(base);
                        return None;
                    }
                }
                init_override = Some((init, sites));
            }
            if !self.ensure_base_claims(base) {
                return None;
            }
            let mut deadlock_uncertain = base.check_deadlock
                && base
                    .proc_stops_always_enabled
                    .iter()
                    .enumerate()
                    .any(|(idx, &ok)| !ok && !affected_procs.contains(&idx));
            let mut all_trs = Vec::new();
            for &p_idx in &affected_procs {
                let (trs, stops) = steps::restep_proc(mutated, &base.system, &world, &mut terms, p_idx).ok()?;
                if trs.iter().any(|t| t.drawn) {
                    return None;
                }
                if base.check_deadlock && !deadlock_uncertain {
                    if let Some(ref lf) = base.base_locks_free {
                        if trs.iter().any(|tr| !state_locks_all_false(&terms, &tr.next)) {
                            deadlock_uncertain = true;
                        } else {
                            for s in &stops {
                                if terms.as_bool(s.enabled) == Some(true) {
                                    continue;
                                }
                                let mut check = lf.clone();
                                check.push(terms.not(s.enabled));
                                match check_sat_fresh(&terms, &check, &mut self.solver, &self.depth1_declared, self.guard) {
                                    Ok(Verdict::Unsat) => {}
                                    Ok(_) => {
                                        deadlock_uncertain = true;
                                        break;
                                    }
                                    Err(_) => {
                                        self.recover(base);
                                        return None;
                                    }
                                }
                            }
                        }
                    } else if stops.iter().any(|s| terms.as_bool(s.enabled) != Some(true)) {
                        deadlock_uncertain = true;
                    }
                }
                all_trs.extend(trs);
            }
            let outcome = eval_transition_checks(
                &world,
                &base.system.state,
                &base.system.init,
                &base.system.starts,
                &base.system.start_sites,
                !init_hit,
                &mut terms,
                &all_trs,
                mutated,
                &base.proved_invs,
                &base.program.lemmas,
                base.check_panic,
                base.check_overflow,
                &mut self.solver,
                &self.depth1_declared,
                self.guard,
            );
            return match outcome {
                CheckOutcome::Killed(claim, reason) => {
                    #[cfg(test)]
                    {
                        self.fast_decisions += 1;
                    }
                    Some(FastVerdict::Killed { claim, reason })
                }
                CheckOutcome::AllUnsat if !deadlock_uncertain => {
                    #[cfg(test)]
                    {
                        self.fast_decisions += 1;
                    }
                    Some(FastVerdict::Survived)
                }
                CheckOutcome::AllUnsat | CheckOutcome::Fallback => {
                    let (bmc_init, bmc_sites) = match init_override.as_ref() {
                        Some((init, sites)) => (init, sites.as_slice()),
                        None => (&base.system.init, base.system.start_sites.as_slice()),
                    };
                    let verdict = self.bmc_kill_mutant(
                        base,
                        &world,
                        &mut terms,
                        bmc_init,
                        bmc_sites,
                        &affected_procs,
                        &all_trs,
                        mutated,
                    );
                    #[cfg(test)]
                    if verdict.is_some() {
                        self.fast_decisions += 1;
                    }
                    verdict
                }
                CheckOutcome::SolverErr => {
                    self.recover(base);
                    None
                }
            };
        }

        if !affected_invs.is_empty() && affected_procs.is_empty() && !init_hit && !lemma_hit {
            self.pop_base_claims(base);
            match eval_init_checks(
                &world,
                &base.system.state,
                &mut terms,
                &base.system.init,
                &base.system.start_sites,
                mutated,
                &affected_invs,
                &[],
                base.check_panic,
                base.check_overflow,
                &mut self.solver,
                &self.base_declared,
                self.guard,
            ) {
                CheckOutcome::Killed(claim, reason) => {
                    #[cfg(test)]
                    {
                        self.fast_decisions += 1;
                    }
                    return Some(FastVerdict::Killed { claim, reason });
                }
                CheckOutcome::AllUnsat => {}
                CheckOutcome::Fallback => return None,
                CheckOutcome::SolverErr => {
                    self.recover(base);
                    return None;
                }
            }

            let keys = Keys::new();
            let mut pre = base.base_pre_lemmas.clone();
            for &(idx, base_term) in &base.base_pre_invs {
                if affected_invs.contains(&idx) {
                    let inv = &mutated.invariants[idx];
                    let goal = goal_of(inv, false);
                    let cl = infer::claim_in(&world, &base.system.state, &mut terms, (&base.system.state, None), &goal, Reading::Assume(Vec::new()), Overflow::Wraps, (&keys, &[])).ok()?;
                    if cl.partial || cl.sought {
                        return None;
                    }
                    pre.push(cl.holds);
                } else {
                    pre.push(base_term);
                }
            }
            let mut declared = self.base_declared.clone();
            let mut script = String::new();
            declare_and_assert(&terms, &pre, &mut declared, &mut script);
            if self.solver.push().is_err() {
                self.recover(base);
                return None;
            }
            if !script.is_empty() && self.solver.send(&script).is_err() {
                self.recover(base);
                return None;
            }
            let outcome = eval_transition_checks(
                &world,
                &base.system.state,
                &base.system.init,
                &base.system.starts,
                &base.system.start_sites,
                true,
                &mut terms,
                &base.system.transitions,
                mutated,
                &base.proved_invs,
                &base.program.lemmas,
                base.check_panic,
                base.check_overflow,
                &mut self.solver,
                &declared,
                self.guard,
            );
            if self.solver.pop().is_err() {
                self.recover(base);
                return None;
            }
            return match outcome {
                CheckOutcome::Killed(claim, reason) => {
                    #[cfg(test)]
                    {
                        self.fast_decisions += 1;
                    }
                    Some(FastVerdict::Killed { claim, reason })
                }
                CheckOutcome::AllUnsat => {
                    #[cfg(test)]
                    {
                        self.fast_decisions += 1;
                    }
                    Some(FastVerdict::Survived)
                }
                CheckOutcome::Fallback => None,
                CheckOutcome::SolverErr => {
                    self.recover(base);
                    None
                }
            };
        }

        None
    }
}
