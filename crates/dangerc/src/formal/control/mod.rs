//! Induction over control flow: process positions, locals, parameters and process sets of any size.
//!
//! The scalar engine (`unbounded`) stays the fast path. What it cannot prove comes here, where the
//! model is a transition system ([`steps`]) and the solver certifies an inductive strengthening of
//! the claims ([`infer`]). A construct without an exact meaning is refused by line.

mod eval;
mod infer;
mod solver;
mod steps;
mod syntax;
mod term;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use danger_rt::claims;

use self::eval::Kind;
use self::infer::{Goal, Level, Overflow};
use self::solver::{Halt, Meter, GUARD, SPENT};
use self::steps::Setup;
use self::term::Terms;
use super::{Arithmetic, Certificate, Engine, Finding, MemoryOrder, ParamScope};
use super::claims::Subject;
use crate::ast::{Program, SharedKind};
use crate::lexer::{Kind as Lexeme, Token};

/// In the units of [`Meter`], for every attempt together.
const BUDGET: u64 = 1_000_000_000;
/// The share of the budget for proving that a claim outlives an overflow.
const UPGRADE: u64 = 5;
const LITERALS: usize = 8;

/// The findings of `--prove`, given what the scalar engine found, and whether they come from here.
pub(super) fn settle(
    module: &str,
    program: &Program,
    selected: &[String],
    scalar: Vec<Finding>,
    lowered: bool,
) -> (Vec<Finding>, bool) {
    let failed = scalar.iter().any(|f| f.severity == super::Severity::Error);
    let ordered = !relates_weak(program, lowered);
    if program.invariants.is_empty() || (!failed && ordered && program.transitions.is_empty()) {
        return (scalar, false);
    }
    match prove(module, program, selected, BUDGET) {
        Ok(report) if report.proved => (report.findings, true),
        Ok(report) if failed && !lowered || !ordered => (report.findings, false),
        Ok(report) if !failed => {
            let mut all = scalar;
            all.extend(report.findings.into_iter().filter(|f| f.analysis == "transition"));
            (all, false)
        }
        Err(reason) if failed && !lowered || !ordered => {
            let mut all = vec![Finding::error(module, "unbounded", None, reason.to_string())];
            all.extend(scalar.into_iter().filter(|f| ordered && f.severity == super::Severity::Error).map(|mut f| {
                f.severity = super::Severity::Info;
                f.message = format!("the one-word engine: {}", f.message);
                f
            }));
            (all, false)
        }
        Err(reason) if !failed => {
            let mut all = scalar;
            all.extend(program.transitions.iter().map(|t| {
                let line = t.expr.first().map(|t| t.line);
                Finding::warn(module, "transition", line, format!("`{}` is only explored. {reason}", t.name))
            }));
            (all, false)
        }
        Err(Halt::Clock) => {
            let mut all = scalar;
            all.push(Finding::error(module, "unbounded", None, Halt::Clock.to_string()));
            (all, false)
        }
        _ => (scalar, false),
    }
}

/// Whether a claim relates locations that some access reaches with an ordering weaker than
/// `seqcst`: the scalar engine reasons in one total order, which those do not have.
fn relates_weak(program: &Program, lowered: bool) -> bool {
    let Ok((symbols, _)) = crate::sema::analyze(program) else { return true };
    if symbols.weak.is_empty() {
        return false;
    }
    !lowered
        || program.invariants.iter().chain(&program.lemmas).any(|inv| {
            let read: BTreeSet<&str> = inv
                .expr
                .iter()
                .filter(|t| program.shared.iter().any(|s| s.name == t.text))
                .map(|t| t.text.as_str())
                .collect();
            read.len() > 1 && read.iter().any(|name| symbols.weak.contains(*name))
        })
}

struct Report {
    findings: Vec<Finding>,
    proved: bool,
}

struct Tried {
    missed: usize,
    real: bool,
    overflows: bool,
    findings: Vec<Finding>,
}

fn every_token<'p>(program: &'p Program, visit: &mut dyn FnMut(&'p [Token])) {
    for item in &program.rust_items {
        visit(&item.body);
    }
    for s in &program.shared {
        visit(&s.init);
        if let SharedKind::AtomicArray { len, .. } | SharedKind::Mutex { inner: len, .. } = &s.kind {
            visit(len);
        }
    }
    for a in &program.auxes {
        visit(&a.init);
        visit(&a.ty);
    }
    for inv in program.invariants.iter().chain(&program.lemmas).chain(&program.transitions) {
        visit(&inv.expr);
    }
}

fn sources(program: &Program) -> Vec<Token> {
    let mut out: Vec<Token> = Vec::new();
    every_token(program, &mut |tokens| out.extend_from_slice(tokens));
    for p in &program.procs {
        crate::ast::walk(&p.body, &mut |s| out.extend(crate::lexer::lex(&s.source).unwrap_or_default()));
    }
    out
}

fn literals(tokens: &[Token]) -> BTreeSet<u64> {
    let all: BTreeSet<u64> = tokens
        .iter()
        .filter(|t| t.kind == Lexeme::Literal)
        .filter_map(|t| syntax::number(&t.text).and_then(|(n, _)| u64::try_from(n).ok()))
        .chain([0, 1])
        .collect();
    all.into_iter().take(LITERALS).collect()
}

struct Pins {
    params: Vec<String>,
    /// Some of them make the arithmetic nonlinear or an array's length unknown, so an attempt that
    /// leaves them free rarely ends.
    needed: bool,
}

/// Params that make the arithmetic nonlinear, an array's length unknown or a claim's range open.
fn structural(program: &Program, tokens: &[Token]) -> Pins {
    let (mut out, mut ranges) = (BTreeSet::new(), BTreeSet::new());
    let named = |t: &Token| program.params.iter().any(|p| p.name == t.text);
    for pair in tokens.windows(2) {
        if (pair[0].is("%") || pair[0].is("/")) && named(&pair[1]) {
            out.insert(pair[1].text.clone());
        }
    }
    for inv in program.invariants.iter().chain(&program.lemmas).chain(&program.transitions) {
        for pair in inv.expr.windows(2) {
            if (pair[0].is("..") || pair[0].is("..=")) && named(&pair[1]) {
                ranges.insert(pair[1].text.clone());
            }
        }
    }
    let mut lengths: Vec<Token> = Vec::new();
    for s in &program.shared {
        if let SharedKind::AtomicArray { len, .. } | SharedKind::Mutex { inner: len, .. } = &s.kind {
            lengths.extend_from_slice(len);
        }
    }
    for a in &program.auxes {
        lengths.extend_from_slice(&a.ty);
    }
    out.extend(lengths.iter().filter(|t| named(t)).map(|t| t.text.clone()));
    let needed = !out.is_empty();
    out.extend(ranges);
    Pins { params: out.into_iter().collect(), needed }
}

fn prove(module: &str, program: &Program, selected: &[String], budget: u64) -> Result<Report, Halt> {
    let guard = Instant::now() + GUARD;
    solver::Solver::probe(guard)?;
    let mut left = budget;
    let tokens = sources(program);
    let numbers = literals(&tokens);
    let pins = structural(program, &tokens);
    let mut goals = Vec::new();
    for (list, step) in [(&program.lemmas, false), (&program.invariants, false), (&program.transitions, true)] {
        for inv in list {
            goals.push(Goal { name: &inv.name, line: inv.expr.first().map_or(1, |t| t.line), expr: &inv.expr, step });
        }
    }
    let no_pins: &[String] = &[];
    let Pins { params: pins, needed } = pins;
    let offsets: Vec<String> = tokens
        .windows(2)
        .filter(|w| ["+", "-", "+=", "-="].iter().any(|op| w[0].is(op)) && program.params.iter().any(|p| w[1].is(&p.name)))
        .map(|w| w[1].text.clone())
        .collect();
    let level = |pairs, arrays, private| Level { pairs, arrays, private, terse: false };
    let terse = Level { terse: true, ..level(false, false, false) };
    let mut attempts = vec![(no_pins, terse), (no_pins, level(false, false, false)), (no_pins, level(true, false, false))];
    if pins.is_empty() {
        attempts.extend([(no_pins, level(false, true, false)), (no_pins, level(true, true, true))]);
    } else {
        let pins = pins.as_slice();
        attempts.insert(if needed { 1 } else { attempts.len() }, (pins, terse));
        attempts.extend([(pins, level(false, false, false)), (pins, level(true, false, false)), (pins, level(true, true, true))]);
    }
    let mut best: Option<(usize, Vec<Finding>)> = None;
    let mut refusals: Vec<String> = Vec::new();
    let run = |pinned: &[String], level: Level, overflow: Overflow, meter: &Meter| -> Result<Tried, Halt> {
        let mut terms = Terms::default();
        let system = steps::build(&Setup { program, selected, pinned, offsets: &offsets }, &mut terms)?;
        let (outcome, _) = infer::run(&system, terms, &goals, &numbers, overflow, level, meter)?;
        Ok(Tried {
            missed: outcome.failures.len(),
            real: outcome.failures.values().any(|f| f.real),
            overflows: outcome.open.iter().any(|(_, kind)| *kind == Kind::Overflow),
            findings: report(module, program, selected, &goals, &system, &outcome, overflow),
        })
    };
    for (n, (pinned, level)) in attempts.iter().enumerate() {
        let share = if n + 1 == attempts.len() { left } else { left / 3 };
        let meter = Meter::new(share, guard);
        let tried = run(pinned, *level, Overflow::Excluded, &meter);
        left -= meter.spent();
        let tried = match tried {
            Ok(tried) => tried,
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(halt) => {
                let reason = match halt {
                    Halt::Failed(reason) => reason,
                    _ => SPENT.into(),
                };
                let reason = if pinned.is_empty() { reason } else { format!("with {} held at the model's value: {reason}", pinned.join(" and ")) };
                if !refusals.contains(&reason) {
                    refusals.push(reason);
                }
                continue;
            }
        };
        let done = tried.missed == 0 || tried.real;
        if tried.missed == 0 && tried.overflows {
            match run(pinned, *level, Overflow::Wraps, &Meter::new(left.min(budget / UPGRADE), guard)) {
                Ok(wrapping) if wrapping.missed == 0 => return Ok(Report { findings: wrapping.findings, proved: true }),
                Err(Halt::Clock) => return Err(Halt::Clock),
                _ => {}
            }
        }
        if done || best.as_ref().is_none_or(|(least, _)| tried.missed < *least) {
            best = Some((tried.missed, tried.findings));
        }
        if done {
            break;
        }
    }
    match best {
        Some((missed, findings)) => Ok(Report { findings, proved: missed == 0 }),
        None => Err(Halt::Failed(refusals.join("; "))),
    }
}

/// Lets one test at a time use the solver, which starts several processes.
#[cfg(test)]
pub(super) fn alone() -> std::sync::MutexGuard<'static, ()> {
    static SOLVER: std::sync::Mutex<()> = std::sync::Mutex::new(());
    SOLVER.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// Whether this engine alone proves the invariants of `program` within `budget` units of work, and whether the
/// proof covers runs in which arithmetic wraps.
#[cfg(test)]
pub(super) fn proves(program: &Program, budget: u64) -> Option<bool> {
    let report = prove("test", program, &[], budget).ok().filter(|r| r.proved)?;
    let proof = report.findings.iter().find_map(|f| f.certificate.as_ref())?;
    Some(proof.arithmetic == Arithmetic::Wraps)
}

fn listed(lines: &BTreeSet<u32>) -> String {
    let all: Vec<String> = lines.iter().map(u32::to_string).collect();
    format!("line{} {}", if all.len() == 1 { "" } else { "s" }, all.join(", "))
}

fn scope(program: &Program, system: &steps::System<'_>, outcome: &infer::Outcome, overflow: Overflow) -> String {
    let mut out = String::from("proved for runs of every length");
    let free: Vec<&str> = system.params.iter().map(|(n, _, _)| n.as_str()).collect();
    if !free.is_empty() {
        out.push_str(&format!(" and every {}", free.join(", ")));
    }
    if !system.assumed.is_empty() {
        out.push_str(&format!(" where {}", system.assumed.join(" and ")));
    }
    let fixed: Vec<String> = program
        .params
        .iter()
        .filter(|p| !free.contains(&p.name.as_str()))
        .map(|p| format!("{} = {}", p.name, crate::lexer::render(&p.value)))
        .collect();
    if !fixed.is_empty() {
        out.push_str(&format!(", only with {}", fixed.join(" and ")));
    }
    let mut open: BTreeMap<Kind, BTreeSet<u32>> = BTreeMap::new();
    for (line, kind) in &outcome.open {
        open.entry(*kind).or_default().insert(*line);
    }
    if overflow == Overflow::Excluded {
        if let Some(lines) = open.get(&Kind::Overflow) {
            out.push_str(&format!(", up to the first integer overflow, which it does not rule out at {}", listed(lines)));
        }
    }
    if let Some(lines) = open.get(&Kind::Panic) {
        out.push_str(&format!(", up to the first panic, which it does not rule out at {}", listed(lines)));
    }
    if let Some(lines) = open.get(&Kind::Ghost) {
        out.push_str(&format!("; the aux code at {} is only explored", listed(lines)));
    }
    out
}

fn certificate(
    goal: &Goal<'_>,
    program: &Program,
    variants: &[String],
    system: &steps::System<'_>,
    outcome: &infer::Outcome,
    overflow: Overflow,
) -> Certificate {
    let open = |kind| outcome.open.iter().any(|(_, k)| *k == kind);
    let scope = |p: &crate::ast::Param| {
        if system.params.iter().any(|(name, _, _)| *name == p.name) {
            ParamScope::Every
        } else {
            ParamScope::Only(crate::lexer::render(&p.value))
        }
    };
    let ordered = system.world.weak.is_empty();
    Certificate {
        kind: if goal.step { claims::Kind::Transition } else { claims::Kind::Invariant },
        invariant: goal.name.to_owned(),
        engine: Engine::Control,
        variants: variants.to_vec(),
        params: program.params.iter().map(|p| (p.name.clone(), scope(p))).collect(),
        assumptions: system.assumed.clone(),
        order: if ordered { MemoryOrder::SequentiallyConsistent } else { MemoryOrder::Weaker },
        arithmetic: if overflow == Overflow::Wraps || !open(Kind::Overflow) { Arithmetic::Wraps } else { Arithmetic::UntilOverflow },
        outlives_panics: !open(Kind::Panic),
        given: Vec::new(),
    }
}

fn report(
    module: &str,
    program: &Program,
    selected: &[String],
    goals: &[Goal<'_>],
    system: &steps::System<'_>,
    outcome: &infer::Outcome,
    overflow: Overflow,
) -> Vec<Finding> {
    let scope = scope(program, system, outcome, overflow);
    let mut out = Vec::new();
    for (g, goal) in goals.iter().enumerate() {
        let (analysis, noun) = if goal.step {
            ("transition", "transition")
        } else if g < program.lemmas.len() {
            ("lemma", "lemma")
        } else {
            ("unbounded", "invariant")
        };
        let line = Some(goal.line);
        out.push(match outcome.failures.get(&g) {
            None => {
                let finding = Finding::pass(module, analysis, line, format!("{noun} `{}`: {scope} (z3)", goal.name));
                if analysis != "lemma" {
                    finding.certified(certificate(goal, program, selected, system, outcome, overflow))
                } else {
                    finding
                }
            }
            Some(f) => {
                let advice = if f.real || goal.step { "" } else { "\n    If no run reaches this state, state the fact that rules it out as a `lemma`." };
                let example = f.example.as_ref().map_or_else(String::new, |e| format!("\n{e}"));
                let finding = Finding::error(module, analysis, line, format!("{noun} `{}` is not proved: {}{example}{advice}", goal.name, f.reason));
                if analysis == "lemma" {
                    finding
                } else {
                    // Reads of a weakly ordered location return any value here, so such a run may not exist.
                    let model = |name: &str| system.params.iter().find(|(n, _, _)| n == name).and_then(|(_, _, v)| *v);
                    let other = if f.values.is_empty() { !system.params.is_empty() } else { f.values.iter().any(|(n, v)| model(n) != Some(*v)) };
                    let elsewhere = f.real && other && system.world.weak.is_empty();
                    let values: Vec<String> = f.values.iter().map(|(n, v)| format!("{n} = {v};")).collect();
                    let next = match (elsewhere, values.is_empty()) {
                        (false, _) => String::new(),
                        (true, false) => format!("add `model other {{ {} }}`, and check again with --model other for the run's trace", values.join(" ")),
                        (true, true) => "add a `model other { .. }` with the values that the params have below, and check again with --model other".into(),
                    };
                    finding.about(Subject {
                        kind: if goal.step { claims::Kind::Transition } else { claims::Kind::Invariant },
                        id: goal.name.to_owned(),
                        reason: f.reason.clone(),
                        stuck: f.example.clone(),
                        elsewhere,
                        next,
                    })
                }
            }
        });
    }
    let weak = &system.world.weak;
    let orders = if weak.is_empty() {
        "every shared access is seqcst or under a mutex, so the proof is in sequentially consistent order".to_owned()
    } else {
        format!(
            "sequential consistency covers the seqcst and mutex accesses; reads of {} may return any value, since some access to each is weaker than seqcst",
            weak.iter().map(|w| format!("`{w}`")).collect::<Vec<_>>().join(", ")
        )
    };
    out.push(Finding::info(module, "induction", None, format!("{orders}; {} helper facts found", outcome.helpers)));
    out
}
