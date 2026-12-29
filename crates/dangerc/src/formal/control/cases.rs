//! `danger prove --spec` by cases. Each case is one process of the lowered spec: one action, with
//! its parameters and the words it splits on as literals. A case is proved alone, with only its own
//! step built, so the memory of a proof is that of its largest case and not of all of them:
//! `claims(s) && guard(s) && case(s) => claims(step(s))` for each claim, with `s` symbolic.
//!
//! Every claim is assumed before the step, so the claims are proved together. A claim that some
//! step breaks is not assumed in the next round, and the round is asked again, until no claim that
//! is still assumed fails. A split action also has a cover to prove: that its guard, from a state
//! where the claims hold, keeps each split word inside its domain. Without that the cases would not
//! be all of the action's steps, so a cover that fails leaves every claim unproved.
//!
//! What fails is shown as a counterexample to induction: the state before, the case that steps,
//! and what the step changes. It is not known to be reachable; it names a fact the claims lack.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

use super::eval::{Kind, Reading, State, Val};
use super::facts::Keys;
use super::infer::{self, Goal, Overflow};
use super::solver::{self, Halt, Meter, Solver, Verdict};
use super::steps::{self, Setup, System};
use super::term::{Set, Terms, T};
use crate::ast::Program;
use crate::lexer::{lex, render, Token};
use crate::spec_proof::Plan;

/// How many queries may go into making a counterexample smaller.
const MINIMIZING: usize = 32;

/// The most counterexamples kept for one claim, and for panics, in a round.
const CTIS: usize = 6;

/// The literal 0 of the sort of `t`.
fn zero(terms: &Terms, t: T) -> String {
    if terms.is_word(t) {
        format!("(_ bv0 {})", terms.width(t))
    } else {
        "false".to_owned()
    }
}

/// What one query may spend, before [`solver::scale`].
const QUERY_WORK: u64 = 50_000_000;

/// The most words of an array that a counterexample shows, and the most it lists.
const SHOWN_WORDS: u64 = 4096;
const LISTED: usize = 48;

/// What became of one claim.
#[derive(Clone, Debug)]
pub(crate) enum Fate {
    Proved,
    /// A step from a state where every assumed claim holds breaks it.
    Broken(Vec<Cti>),
    /// It does not hold at the start.
    Initial(String),
    /// z3 could not say, across these steps.
    Unknown(Vec<String>),
    /// It was assumed for a cover or a claim that did not hold.
    Unsettled(String),
}

/// A counterexample to induction.
#[derive(Clone, Debug)]
pub(crate) struct Cti {
    pub step: String,
    pub before: Vec<(String, u64)>,
    pub changed: Vec<(String, u64, u64)>,
    /// The step's arithmetic overflows and wraps in this state.
    pub wraps: bool,
    /// The claims this proof did not assume that would keep the step from breaking it, each with
    /// why it was not assumed.
    pub rescued: Vec<(String, Left)>,
}

/// Why a claim of the file was not assumed in a proof.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Left {
    /// `--only` left it out.
    Out,
    /// It is not proved: a step breaks it.
    Broken,
}

/// The name of the word that says whether a step overflows.
const OVERFLOWS: &str = "(overflow)";

impl Cti {
    pub fn text(&self, indent: &str) -> String {
        let listed = |all: Vec<String>| {
            let more = all.len().saturating_sub(LISTED);
            let mut out: Vec<String> = all.into_iter().take(LISTED).collect();
            if more > 0 {
                out.push(format!("and {more} more"));
            }
            if out.is_empty() { "nothing".to_owned() } else { out.join(", ") }
        };
        let before = listed(self.before.iter().map(|(n, v)| format!("{n} = {v}")).collect());
        let changed = listed(self.changed.iter().map(|(n, a, b)| format!("{n}: {a} -> {b}")).collect());
        let wraps = if self.wraps { format!("\n{indent}its arithmetic overflows here, which a lemma that bounds the words it computes with rules out") } else { String::new() };
        let rescued: String = self
            .rescued
            .iter()
            .map(|(name, why)| match why {
                Left::Out => format!("\n{indent}`{name}` rules this step's counterexamples out, and --only left it out: add `--assume {name}` once it is proved"),
                Left::Broken => format!("\n{indent}`{name}` rules this step's counterexamples out, and is not proved, so it was not assumed: settle `{name}` first"),
            })
            .collect();
        format!("{indent}step: {}\n{indent}before (words that are not 0): {before}\n{indent}the step changes: {changed}{wraps}{rescued}", self.step)
    }
}

/// The words that are not 0 in a state, or why there is none to show.
type Before = Result<Vec<(String, u64)>, String>;

/// The outcome of a proof by cases.
pub(crate) struct Outcome {
    /// For each claim, its name, line, whether it is a lemma, and its fate.
    pub claims: Vec<(String, u32, bool, Fate)>,
    /// Each cover of a split that did not hold: the action, its split, and the state before.
    pub covers: Vec<(String, String, Before)>,
    /// A panic that a step may reach: the case, the line, and the state.
    pub panics: Vec<Cti>,
    /// An overflow that a step may reach, when overflows were asked about.
    pub overflows: Vec<Cti>,
    /// The steps where z3 gave up on whether a step panics, or overflows.
    pub unknown_panics: Vec<String>,
    pub unknown_overflows: Vec<String>,
    /// Whether the panics and overflows were checked from states where every claim that is proved
    /// holds, and no other: the last round broke no claim.
    pub settled: bool,
    pub notes: Vec<String>,
}

/// One case's answers in one round.
#[derive(Default)]
struct Answers {
    /// By goal: the counterexample, or that z3 gave up.
    broken: Vec<(usize, Cti)>,
    unknown: Vec<usize>,
    panics: Vec<Cti>,
    overflows: Vec<Cti>,
    /// z3 gave up on whether the step panics, or overflows.
    unknown_panic: bool,
    unknown_overflow: bool,
    vacuous: bool,
    /// Every claim it would check has failed often enough already.
    skipped: bool,
    terms: usize,
    millis: u128,
}

/// Proves the claims of `program` with the variants `selected` on by the cases of `plan`, and that no
/// step panics, and with `overflows` that none overflows either.
pub(crate) fn prove(program: &Program, selected: &[String], plan: &Plan, spec: &str, overflows: bool) -> Result<Outcome, String> {
    let given = super::saved::ASSUMED.get().cloned().unwrap_or_default();
    let (extra, goals): (Vec<Goal<'_>>, Vec<Goal<'_>>) = super::stated(program).into_iter().partition(|g| given.iter().any(|n| n == g.name));
    let _ = EXTRA.set(extra.iter().map(|g| (g.name.to_owned(), g.line, g.expr.clone())).collect());
    if goals.iter().any(|g| g.step) {
        return Err("a proof by cases proves invariants and lemmas only".into());
    }
    let started = Instant::now();
    let mut base = program.clone();
    base.procs.clear();
    let enabled: Vec<Option<Vec<Token>>> = plan.cases.iter().map(|c| c.enabled.as_deref().map(predicate)).collect();
    let mut notes = Vec::new();
    let mut fates: Vec<Option<Fate>> = vec![None; goals.len()];

    // The start.
    {
        let mut terms = Terms::default();
        let system = built(&base, selected, &mut terms)?;
        let mut z3 = Solver::start(deadline()).map_err(|h| h.to_string())?;
        let mut given = system.starts.clone();
        for site in system.start_sites.iter().filter(|s| s.kind == Kind::Panic) {
            given.push(terms.not(site.when));
        }
        for (g, goal) in goals.iter().enumerate() {
            let c = infer::claim(&system, &mut terms, (&system.init, None), goal, Reading::Claim(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).map_err(|r| r.what)?;
            match refuted(&mut z3, &terms, &given, c.holds)? {
                Verdict::Unsat => {}
                Verdict::Sat => fates[g] = Some(Fate::Initial("it does not hold at the start".into())),
                Verdict::Unknown => fates[g] = Some(Fate::Initial("z3 gave up on it at the start".into())),
            }
        }
    }

    // The cases of each action in an order that reaches its different values early, since only the
    // first few counterexamples of each claim and action are kept.
    let mut actions: Vec<&str> = Vec::new();
    let action_of: Vec<usize> = plan
        .cases
        .iter()
        .map(|c| {
            actions.iter().position(|a| *a == c.action).unwrap_or_else(|| {
                actions.push(&c.action);
                actions.len() - 1
            })
        })
        .collect();
    let order = spread(&action_of, actions.len());

    // The covers of the splits, from the claims that hold at the start.
    let mut covers = Vec::new();
    let mut alive: Vec<bool> = fates.iter().map(Option::is_none).collect();
    let mut rounds = 0;
    let mut panics = Vec::new();
    let mut overflowed_ctis = Vec::new();
    let (mut unknown_panics, mut unknown_overflows) = (Vec::new(), Vec::new());
    let mut settled;
    let mut unknown: Vec<Vec<String>> = vec![Vec::new(); goals.len()];
    loop {
        rounds += 1;
        covers.clear();
        {
            let mut terms = Terms::default();
            let system = built(&base, selected, &mut terms)?;
            let mut z3 = Solver::start(deadline()).map_err(|h| h.to_string())?;
            let given = assumed(&system, &mut terms, &system.state, &goals, &alive)?;
            for cover in &plan.covers {
                let tokens = predicate(&cover.outside);
                let goal = Goal { name: "cover", line: cover.line, expr: &tokens, step: false, lemma: false, helper: true, given: false };
                let outside = infer::claim(&system, &mut terms, (&system.state, None), &goal, Reading::Claim(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).map_err(|r| r.what)?;
                let inside = terms.not(outside.holds);
                let mut all = given.clone();
                all.extend(outside.overflows.iter().map(|s| terms.not(s.when)));
                let words = shown(&system, &mut terms, &system.state, spec);
                match witness(&mut z3, &terms, &all, inside, &words, words.len())? {
                    None => {}
                    Some(Ok(values)) => covers.push((cover.shown.clone(), cover.split.clone(), Ok(nonzero(&words, &values)))),
                    Some(Err(())) => covers.push((cover.shown.clone(), cover.split.clone(), Err("z3 gave up on it".into()))),
                }
            }
        }
        let next = AtomicUsize::new(0);
        let found: Vec<AtomicUsize> = (0..goals.len() * actions.len()).map(|_| AtomicUsize::new(0)).collect();
        let panicked: Vec<AtomicUsize> = (0..actions.len()).map(|_| AtomicUsize::new(0)).collect();
        let overflowed: Vec<AtomicUsize> = (0..actions.len()).map(|_| AtomicUsize::new(if overflows { 0 } else { CTIS })).collect();
        let results: Mutex<Vec<(usize, Answers)>> = Mutex::new(Vec::new());
        let failed: Mutex<Option<String>> = Mutex::new(None);
        let jobs = jobs().min(plan.cases.len()).max(1);
        std::thread::scope(|scope| {
            for _ in 0..jobs {
                scope.spawn(|| {
                    let mut z3 = match Solver::start(deadline()) {
                        Ok(z3) => z3,
                        Err(h) => {
                            *failed.lock().unwrap() = Some(h.to_string());
                            return;
                        }
                    };
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= plan.cases.len() || failed.lock().unwrap().is_some() {
                            return;
                        }
                        let k = order[k];
                        let a = action_of[k];
                        let caps = (&found[a * goals.len()..(a + 1) * goals.len()], &panicked[a], &overflowed[a]);
                        match case(program, selected, &base, plan, k, enabled[k].as_deref(), &goals, &alive, caps, spec, &mut z3) {
                            Ok(answers) => {
                                if solver::tracing() {
                                    eprintln!(
                                        "danger prove: case {} of {}: `{}`: {}, {} terms, {} ms",
                                        k + 1,
                                        plan.cases.len(),
                                        plan.cases[k].shown,
                                        if answers.vacuous {
                                            "ruled out by the claims".to_owned()
                                        } else {
                                            format!("{} broken, {} unknown, {} panics, {} overflows", answers.broken.len(), answers.unknown.len(), answers.panics.len(), answers.overflows.len())
                                        },
                                        answers.terms,
                                        answers.millis
                                    );
                                }
                                results.lock().unwrap().push((k, answers));
                            }
                            Err(why) => {
                                *failed.lock().unwrap() = Some(format!("`{}`: {why}", plan.cases[k].shown));
                                return;
                            }
                        }
                    }
                });
            }
        });
        if let Some(why) = failed.into_inner().unwrap() {
            return Err(why);
        }
        let mut results = results.into_inner().unwrap();
        results.sort_by_key(|(k, _)| *k);
        let (mut built_cases, mut vacuous, mut skipped, mut most) = (0, 0, 0, 0);
        let mut broke = false;
        panics.clear();
        overflowed_ctis.clear();
        unknown_panics.clear();
        unknown_overflows.clear();
        for u in &mut unknown {
            u.clear();
        }
        for (k, answers) in results {
            if answers.skipped {
                skipped += 1;
            } else if answers.vacuous {
                vacuous += 1;
            } else {
                built_cases += 1;
            }
            most = most.max(answers.terms);
            panics.extend(answers.panics.into_iter().take(CTIS.saturating_sub(panics.len())));
            overflowed_ctis.extend(answers.overflows.into_iter().take(CTIS.saturating_sub(overflowed_ctis.len())));
            if answers.unknown_panic {
                unknown_panics.push(plan.cases[k].shown.clone());
            }
            if answers.unknown_overflow {
                unknown_overflows.push(plan.cases[k].shown.clone());
            }
            for (g, cti) in answers.broken {
                if alive[g] {
                    match fates[g].get_or_insert_with(|| Fate::Broken(Vec::new())) {
                        Fate::Broken(all) if all.len() < 64 => all.push(cti),
                        _ => {}
                    }
                    broke = true;
                }
            }
            for g in answers.unknown {
                unknown[g].push(plan.cases[k].shown.clone());
            }
        }
        notes.push(format!(
            "round {rounds}: {} cases, {built_cases} stepped, {vacuous} ruled out by the claims before their step was built, {skipped} left for the next round, at most {most} terms in one, {:.1} s so far",
            plan.cases.len(),
            started.elapsed().as_secs_f64()
        ));
        settled = !broke;
        if !broke {
            break;
        }
        // The claims that broke are not assumed again; those that held may have rested on them.
        alive = fates.iter().map(Option::is_none).collect();
        if !alive.iter().any(|a| *a) {
            break;
        }
    }
    let covered = covers.is_empty();
    let claims = goals
        .iter()
        .enumerate()
        .map(|(g, goal)| {
            let fate = match fates[g].take() {
                Some(fate) => fate,
                None if !unknown[g].is_empty() => Fate::Unknown(std::mem::take(&mut unknown[g])),
                None if !covered => Fate::Unsettled("a split does not cover every step of its action".into()),
                None => Fate::Proved,
            };
            (goal.name.to_owned(), goal.line, goal.lemma, fate)
        })
        .collect();
    Ok(Outcome { claims, covers, panics, overflows: overflowed_ctis, unknown_panics, unknown_overflows, settled, notes })
}

/// The order in which to take cases: the actions in turn, and within an action a stride through its
/// cases that is prime to their number.
fn spread(action_of: &[usize], actions: usize) -> Vec<usize> {
    let groups: Vec<Vec<usize>> = (0..actions).map(|a| (0..action_of.len()).filter(|k| action_of[*k] == a).collect()).collect();
    let strided: Vec<Vec<usize>> = groups
        .iter()
        .map(|g| {
            let n = g.len();
            let stride = [97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 1].into_iter().find(|p| n % p != 0 || *p == 1).unwrap_or(1);
            (0..n).map(|i| g[(i * stride) % n]).collect()
        })
        .collect();
    let mut out = Vec::with_capacity(action_of.len());
    for i in 0..strided.iter().map(Vec::len).max().unwrap_or(0) {
        out.extend(strided.iter().filter_map(|g| g.get(i)));
    }
    out
}

/// The predicate `text`, a call on the spec's state, as tokens.
fn predicate(text: &str) -> Vec<Token> {
    lex(text).unwrap_or_default()
}

fn deadline() -> Instant {
    Instant::now() + solver::hang_guard()
}

/// How many cases are proved at once: `DANGER_PROVE_JOBS`, or 2.
fn jobs() -> usize {
    std::env::var("DANGER_PROVE_JOBS").ok().and_then(|s| s.trim().parse().ok()).filter(|n: &usize| *n > 0).unwrap_or(2)
}

/// The steps of `program` with the variants `selected` on, and every other one off.
fn built<'p>(program: &'p Program, selected: &'p [String], terms: &mut Terms) -> Result<System<'p>, String> {
    let setup = Setup { program, selected, unlimited: false, pinned: &[], offsets: &[], witnesses: false, asked: &[], most: None, facts: Vec::new(), promise: None, ordered: false };
    steps::build(&setup, terms).map_err(|r| format!("line {}: {}", r.line, r.what))
}

/// What the claims that are `alive` say of `state`, with no overflow in reading them.
/// The lemmas that `--assume` names, which an earlier run proved: assumed, never proved here.
static EXTRA: std::sync::OnceLock<Vec<(String, u32, crate::ast::Tokens)>> = std::sync::OnceLock::new();

/// The invariants and lemmas of the file that `--only` left out of the proof.
pub(crate) static LEFT: std::sync::OnceLock<Vec<(String, u32, crate::ast::Tokens)>> = std::sync::OnceLock::new();

/// At most this many claims that were not assumed are tried on a counterexample, to name the one
/// that rules it out.
const RESCUERS: usize = 16;

/// The claims that a proof did not assume, each as it reads in `state`, with why it was left out.
fn unassumed(system: &System<'_>, terms: &mut Terms, state: &State, goals: &[Goal<'_>], alive: &[bool]) -> Result<Vec<(String, Left, Vec<T>)>, String> {
    let mut out = Vec::new();
    let left = LEFT.get().into_iter().flatten().map(|(name, line, expr)| (name.as_str(), *line, expr, Left::Out));
    let broken = goals.iter().zip(alive).filter(|(_, a)| !**a).map(|(g, _)| (g.name, g.line, g.expr, Left::Broken));
    for (name, line, expr, why) in left.chain(broken).take(RESCUERS) {
        let goal = Goal { name, line, expr, step: false, lemma: true, helper: false, given: false };
        let c = infer::claim(system, terms, (state, None), &goal, Reading::Assume(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).map_err(|r| r.what)?;
        let mut holds = vec![c.holds];
        holds.extend(c.overflows.iter().map(|s| terms.not(s.when)));
        out.push((name.to_owned(), why, holds));
    }
    Ok(out)
}

fn assumed(system: &System<'_>, terms: &mut Terms, state: &State, goals: &[Goal<'_>], alive: &[bool]) -> Result<Vec<T>, String> {
    let mut out = system.shape.clone();
    for (name, line, expr) in EXTRA.get().into_iter().flatten() {
        let goal = Goal { name, line: *line, expr, step: false, lemma: true, helper: false, given: false };
        let c = infer::claim(system, terms, (state, None), &goal, Reading::Assume(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).map_err(|r| r.what)?;
        out.push(c.holds);
    }
    for (goal, _) in goals.iter().zip(alive).filter(|(_, a)| **a) {
        let c = infer::claim(system, terms, (state, None), goal, Reading::Assume(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).map_err(|r| r.what)?;
        out.push(c.holds);
        out.extend(c.overflows.iter().map(|s| terms.not(s.when)));
    }
    Ok(out)
}

/// What a query of a case asks of the state after its step.
#[derive(Clone, Copy)]
enum Want {
    Claim(usize),
    NoPanic,
    NoOverflow,
}

/// One case in one round.
#[allow(clippy::too_many_arguments)]
fn case(program: &Program, selected: &[String], base: &Program, plan: &Plan, k: usize, enabled: Option<&[Token]>, goals: &[Goal<'_>], alive: &[bool], (found, panicked, overflowed): (&[AtomicUsize], &AtomicUsize, &AtomicUsize), spec: &str, z3: &mut Solver) -> Result<Answers, String> {
    let started = Instant::now();
    let mut out = Answers::default();
    let label = format!("case {}", plan.cases[k].shown);
    if (0..goals.len()).all(|g| !alive[g] || found[g].load(Ordering::Relaxed) >= CTIS) && panicked.load(Ordering::Relaxed) >= CTIS && overflowed.load(Ordering::Relaxed) >= CTIS {
        out.skipped = true;
        return Ok(out);
    }
    if let Some(tokens) = enabled {
        let mut terms = Terms::default();
        let system = built(base, selected, &mut terms)?;
        let given = assumed(&system, &mut terms, &system.state, goals, alive)?;
        let goal = Goal { name: "enabled", line: tokens.first().map_or(1, |t| t.line), expr: &tokens.to_vec(), step: false, lemma: false, helper: true, given: false };
        let c = infer::claim(&system, &mut terms, (&system.state, None), &goal, Reading::Claim(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).map_err(|r| r.what)?;
        let mut all = given;
        all.extend(c.overflows.iter().map(|s| terms.not(s.when)));
        let off = terms.not(c.holds);
        if solver::labelled(&label, || refuted(z3, &terms, &all, off))? == Verdict::Unsat {
            out.vacuous = true;
            out.millis = started.elapsed().as_millis();
            return Ok(out);
        }
    }
    let mut one = program.clone();
    let Some(process) = program.procs.iter().find(|p| p.name == plan.cases[k].process) else {
        return Err(format!("no process `{}`", plan.cases[k].process));
    };
    one.procs = vec![process.clone()];
    let mut terms = Terms::default();
    let system = built(&one, selected, &mut terms)?;
    let shown_case = &plan.cases[k].shown;
    for t in &system.transitions {
        let mut given = assumed(&system, &mut terms, &system.state, goals, alive)?;
        given.extend(&t.when);
        let wrapping = std::env::var_os("DANGER_PROVE_NO_OVERFLOW").is_none();
        for site in t.sites.iter().filter(|s| s.kind == Kind::Overflow && !wrapping) {
            given.push(terms.not(site.when));
        }
        if solver::tracing() {
            let size = |terms: &Terms, all: &[T]| {
                let (mut text, mut declared) = (String::new(), Set::default());
                all.iter().for_each(|t| terms.declare(*t, &mut declared, &mut text));
                text.len() / 1024
            };
            let overflows: Vec<T> = t.sites.iter().filter(|s| s.kind == Kind::Overflow).map(|s| s.when).collect();
            let panics: Vec<T> = t.sites.iter().filter(|s| s.kind == Kind::Panic).map(|s| s.when).collect();
            eprintln!(
                "danger prove: case `{shown_case}`: the step's conditions {} KB, its {} overflows {} KB, its {} panics {} KB",
                size(&terms, &t.when),
                overflows.len(),
                size(&terms, &overflows),
                panics.len(),
                size(&terms, &panics)
            );
        }
        let mut wanted: Vec<(Want, T)> = Vec::new();
        // A claim with enough counterexamples already fails this round: the next asks again.
        let wanted_goal = |g: usize| alive[g] && found[g].load(Ordering::Relaxed) < CTIS;
        for (g, goal) in goals.iter().enumerate().filter(|(g, _)| wanted_goal(*g)) {
            let c = infer::claim(&system, &mut terms, (&t.next, Some(&system.state)), goal, Reading::Claim(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).map_err(|r| r.what)?;
            given.extend(c.overflows.iter().map(|s| terms.not(s.when)));
            wanted.push((Want::Claim(g), c.holds));
        }
        let panics: Vec<T> = t.sites.iter().filter(|s| s.kind == Kind::Panic).map(|s| s.when).collect();
        if !panics.is_empty() && panicked.load(Ordering::Relaxed) < CTIS {
            let any = terms.or(&panics);
            let safe = terms.not(any);
            wanted.push((Want::NoPanic, safe));
        }
        let overflows: Vec<T> = t.sites.iter().filter(|s| s.kind == Kind::Overflow).map(|s| s.when).collect();
        if !overflows.is_empty() && overflowed.load(Ordering::Relaxed) < CTIS {
            let any = terms.or(&overflows);
            let fits = terms.not(any);
            wanted.push((Want::NoOverflow, fits));
        }
        let before = shown(&system, &mut terms, &system.state, spec);
        let mut after = shown(&system, &mut terms, &t.next, spec);
        let overflows: Vec<T> = t.sites.iter().filter(|s| s.kind == Kind::Overflow).map(|s| s.when).collect();
        let overflow = terms.or(&overflows);
        after.push((OVERFLOWS.to_owned(), overflow));
        let words: Vec<(String, T)> = before.iter().chain(&after).cloned().collect();
        let others = unassumed(&system, &mut terms, &system.state, goals, alive)?;
        let all: Vec<T> = wanted.iter().map(|(_, w)| *w).collect();
        let every = terms.and(&all);
        if solver::labelled(&label, || refuted(z3, &terms, &given, every))? == Verdict::Unsat {
            continue;
        }
        for (g, w) in wanted {
            let answer = solver::labelled(&label, || witness(z3, &terms, &given, w, &words, before.len()))?;
            // Where z3 gives up on every site of a kind at once, it is asked of fewer at a time.
            let answer = match (answer, g) {
                (Some(Err(())), Want::NoPanic) if panics.len() > 1 => solver::labelled(&label, || parted(z3, &mut terms, &given, &panics, &words, before.len()))?,
                (Some(Err(())), Want::NoOverflow) if overflows.len() > 1 => solver::labelled(&label, || parted(z3, &mut terms, &given, &overflows, &words, before.len()))?,
                (answer, _) => answer,
            };
            match answer {
                None => {}
                Some(Err(())) => match g {
                    Want::Claim(g) => out.unknown.push(g),
                    Want::NoPanic => out.unknown_panic = true,
                    Want::NoOverflow => out.unknown_overflow = true,
                },
                Some(Ok(values)) => {
                    let (pre, post) = values.split_at(before.len());
                    let wraps = post.last().is_some_and(|v| *v != 0);
                    let post = &post[..post.len() - 1];
                    let mut rescued = Vec::new();
                    for (name, why, holds) in &others {
                        let mut with = given.clone();
                        with.extend(holds);
                        if solver::labelled(&label, || refuted(z3, &terms, &with, w))? == Verdict::Unsat {
                            rescued.push((name.clone(), *why));
                        }
                    }
                    let cti = Cti { step: shown_case.clone(), before: nonzero(&before, pre), changed: changes(&before, pre, post), wraps, rescued };
                    if solver::tracing() {
                        let what = match g {
                            Want::Claim(g) => format!("`{}`", goals[g].name),
                            Want::NoPanic => "a panic".to_owned(),
                            Want::NoOverflow => "an overflow".to_owned(),
                        };
                        eprintln!("danger prove: counterexample to {what}:\n{}", cti.text("    "));
                    }
                    match g {
                        Want::Claim(g) => {
                            found[g].fetch_add(1, Ordering::Relaxed);
                            out.broken.push((g, cti));
                        }
                        Want::NoPanic => {
                            panicked.fetch_add(1, Ordering::Relaxed);
                            out.panics.push(cti);
                        }
                        Want::NoOverflow => {
                            overflowed.fetch_add(1, Ordering::Relaxed);
                            out.overflows.push(cti);
                        }
                    }
                }
            }
        }
    }
    out.terms = terms.len();
    out.millis = started.elapsed().as_millis();
    Ok(out)
}

/// Whether `given` imply `holds`.
fn refuted(z3: &mut Solver, terms: &Terms, given: &[T], holds: T) -> Result<Verdict, String> {
    z3.reset().map_err(|h| h.to_string())?;
    z3.wait_until(deadline());
    let mut text = String::new();
    let mut declared = Set::default();
    for t in given.iter().chain([&holds]) {
        terms.declare(*t, &mut declared, &mut text);
    }
    for t in given {
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    text.push_str(&format!("(assert (not {}))\n", terms.text(holds)));
    z3.send(&text).map_err(|h| h.to_string())?;
    let meter = Meter::new(solver::scale(QUERY_WORK), deadline());
    match z3.check_case(&meter) {
        Ok(v) => Ok(v),
        Err(Halt::Work) => Ok(Verdict::Unknown),
        Err(Halt::Failed(why)) if why.starts_with("z3 stopped") || why.contains("out of memory") => {
            z3.reset().map_err(|h| h.to_string())?;
            Ok(Verdict::Unknown)
        }
        Err(h) => Err(h.to_string()),
    }
}

/// None if `given` imply `holds`; otherwise the values of `words` in a state where it fails, or
/// `Err` if z3 gave up.
fn witness(z3: &mut Solver, terms: &Terms, given: &[T], holds: T, words: &[(String, T)], zeroable: usize) -> Result<Option<Result<Vec<u64>, ()>>, String> {
    z3.reset().map_err(|h| h.to_string())?;
    z3.wait_until(deadline());
    let mut text = String::new();
    let mut declared = Set::default();
    for t in given.iter().chain([&holds]).chain(words.iter().map(|(_, t)| t)) {
        terms.declare(*t, &mut declared, &mut text);
    }
    for t in given {
        text.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    text.push_str(&format!("(assert (not {}))\n", terms.text(holds)));
    z3.send(&text).map_err(|h| h.to_string())?;
    let meter = Meter::new(solver::scale(QUERY_WORK), deadline());
    let verdict = match z3.check_case(&meter) {
        Ok(v) => v,
        Err(Halt::Work) => Verdict::Unknown,
        Err(Halt::Failed(why)) if why.starts_with("z3 stopped") || why.contains("out of memory") => {
            z3.reset().map_err(|h| h.to_string())?;
            Verdict::Unknown
        }
        Err(h) => return Err(h.to_string()),
    };
    match verdict {
        Verdict::Unsat => Ok(None),
        Verdict::Unknown => Ok(Some(Err(()))),
        Verdict::Sat => {
            let names: Vec<String> = words.iter().map(|(_, t)| terms.text(*t)).collect();
            let read = |z3: &mut Solver| -> Result<Vec<u64>, String> {
                let mut values = Vec::with_capacity(names.len());
                for chunk in names.chunks(512) {
                    let got = z3.values(chunk).map_err(|h| h.to_string())?;
                    values.extend(got.iter().map(|v| solver::number(v).unwrap_or(0)));
                }
                Ok(values)
            };
            let mut values = read(z3)?;
            // A smaller counterexample: as many words of the state before at 0 as z3 allows, a
            // group at a time.
            let first: Vec<usize> = (0..zeroable.min(words.len())).filter(|k| values[*k] != 0).collect();
            let mut groups = vec![first];
            let mut tries = 0;
            while let Some(group) = groups.pop() {
                if group.is_empty() || tries >= MINIMIZING {
                    continue;
                }
                tries += 1;
                let zeros: String = group.iter().map(|k| format!("(= {} {})", names[*k], zero(terms, words[*k].1))).collect::<Vec<_>>().join(" ");
                z3.send(&format!("(push)\n(assert (and true {zeros}))\n")).map_err(|h| h.to_string())?;
                let meter = Meter::new(solver::scale(QUERY_WORK), deadline());
                match z3.check_case(&meter) {
                    Ok(Verdict::Sat) => values = read(z3)?,
                    Ok(_) | Err(Halt::Work) => {
                        z3.send("(pop)\n").map_err(|h| h.to_string())?;
                        if group.len() > 1 {
                            let (a, b) = group.split_at(group.len() / 2);
                            groups.push(b.to_vec());
                            groups.push(a.to_vec());
                        }
                    }
                    Err(_) => break,
                }
            }
            Ok(Some(Ok(values)))
        }
    }
}

/// The most queries that [`parted`] asks of one step.
const PARTS: usize = 256;

/// [`witness`] of no site of `sites`, asked of a group of them at a time, each group halved where z3
/// gives up on it: None if no site can happen, a state where one does, or `Err` if z3 gave up on a
/// site by itself or the queries ran out.
fn parted(z3: &mut Solver, terms: &mut Terms, given: &[T], sites: &[T], words: &[(String, T)], zeroable: usize) -> Result<Option<Result<Vec<u64>, ()>>, String> {
    let mut groups: Vec<&[T]> = sites.chunks(32).rev().collect();
    let (mut asked, mut gave_up) = (0, false);
    while let Some(group) = groups.pop() {
        if asked >= PARTS {
            return Ok(Some(Err(())));
        }
        asked += 1;
        let any = terms.or(group);
        let none = terms.not(any);
        match witness(z3, terms, given, none, words, zeroable)? {
            None => {}
            Some(Ok(values)) => return Ok(Some(Ok(values))),
            Some(Err(())) if group.len() > 1 => {
                let (a, b) = group.split_at(group.len() / 2);
                groups.push(b);
                groups.push(a);
            }
            Some(Err(())) => gave_up = true,
        }
    }
    Ok(gave_up.then_some(Err(())))
}

/// Each scalar of the spec's state in `state`, by the name that the spec gives it.
fn shown(system: &System<'_>, terms: &mut Terms, state: &State, spec: &str) -> Vec<(String, T)> {
    let mut out = Vec::new();
    if let Some(Val::Struct(_, fields)) = state.globals.get(spec) {
        for (name, v) in fields {
            words(terms, name, v, &mut out);
        }
    }
    for (name, t, _) in &system.params {
        out.push((name.clone(), *t));
    }
    out
}

fn words(terms: &mut Terms, name: &str, v: &Val, out: &mut Vec<(String, T)>) {
    match v {
        Val::Int { t, .. } | Val::Bool(t) => out.push((name.to_owned(), *t)),
        Val::Words { len, words, .. } => {
            let Some(n) = terms.as_bv(*len).filter(|n| *n <= SHOWN_WORDS) else { return };
            for k in 0..n {
                let at = terms.bv(64, k);
                let t = terms.select(*words, at);
                out.push((format!("{name}[{k}]"), t));
            }
        }
        Val::Array(parts) => {
            for (k, part) in parts.iter().enumerate() {
                words(terms, &format!("{name}[{k}]"), part, out);
            }
        }
        Val::Struct(_, fields) => {
            for (field, part) in fields {
                words(terms, &format!("{name}.{field}"), part, out);
            }
        }
        Val::Tuple(parts) => {
            for (k, part) in parts.iter().enumerate() {
                words(terms, &format!("{name}.{k}"), part, out);
            }
        }
        _ => {}
    }
}

fn nonzero(words: &[(String, T)], values: &[u64]) -> Vec<(String, u64)> {
    words.iter().zip(values).filter(|(_, v)| **v != 0).map(|((n, _), v)| (n.clone(), *v)).collect()
}

fn changes(words: &[(String, T)], before: &[u64], after: &[u64]) -> Vec<(String, u64, u64)> {
    words.iter().zip(before.iter().zip(after)).filter(|(_, (a, b))| a != b).map(|((n, _), (a, b))| (n.clone(), *a, *b)).collect()
}

/// The text of `tokens`, for a note.
#[allow(dead_code)]
fn said(tokens: &[Token]) -> String {
    render(tokens)
}
