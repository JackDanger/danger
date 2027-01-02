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
//! A claim holds in a state only if reading it there neither panics nor overflows.
//! Nothing is taken for granted about the overflows of a guard or a split word: a guard reads what its
//! words wrap to, and whether anything overflows is a claim of its own.
//! A claim that z3 gives up on is no more known than one that breaks, so what rested on it is proved
//! again without it.
//!
//! What fails is shown as a counterexample to induction: the state before, the case that steps,
//! and what the step changes. It is not known to be reachable; it names a fact the claims lack.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

use super::eval::{Kind, Reading, Site, State, Val};
use super::facts::Keys;
use super::infer::{self, Goal, Overflow};
use super::solver::{self, Halt, Meter, Solver, Verdict};
use super::steps::{self, Setup, System};
use super::term::{Set, Terms, T};
use crate::ast::Program;
use crate::lexer::{lex, render, Token};
use crate::spec_proof::{Cells, Cond, ParamCond, Plan};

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
/// Fast per-step budget for shrinking an already-found counterexample.
const MINIMIZE_WORK: u64 = 1_000_000;

/// Maximum term count allowed for a shared unsplit batch step before falling back to per-case builds.
const BATCH_MAX_TERMS: usize = 500_000;

/// The most words of an array that a counterexample shows, and the most it lists.
const SHOWN_WORDS: u64 = 4096;
const LISTED: usize = 48;

/// What became of one claim.
#[derive(Clone, Debug)]
pub(crate) enum Fate {
    Proved,
    /// A step from a state where every assumed claim holds breaks it, with a real run if BMC/BFS finds one.
    Broken(Vec<Cti>, Option<super::saved::run::Run>),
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
    /// The arithmetic of the step, or of a claim after it, overflows and wraps.
    pub wraps: bool,
    /// The claims this proof did not assume that would keep the step from breaking it, each with
    /// why it was not assumed.
    pub rescued: Vec<(String, Left)>,
}

/// Why a claim of the file was not assumed in a proof.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Left {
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
        let wraps = if self.wraps { format!("\n{indent}arithmetic of the step or of a claim overflows here, which a lemma that bounds the words it computes with rules out") } else { String::new() };
        let rescued: String = self
            .rescued
            .iter()
            .map(|(name, why)| match why {
                Left::Broken => format!("\n{indent}`{name}` rules this step's counterexamples out, and is not proved, so it was not assumed: settle `{name}` first"),
            })
            .collect();
        format!("{indent}step: {}\n{indent}before (words that are not 0): {before}\n{indent}the step changes: {changed}{wraps}{rescued}", self.step)
    }
}

/// Words of a case, each with the literals it is compared with.
pub type Compared = Vec<(String, Vec<u64>)>;

/// The words that are not 0 in a state, or why there is none to show.
type Before = Result<Vec<(String, u64)>, String>;

pub(crate) type GiveUpInfo = (String, usize, Option<(String, u32, usize)>);

/// What a proof takes to be so of the params: those held at the model's value, and the limits on the others.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Limits {
    pub held: BTreeSet<String>,
    /// Limits that the model's values do not meet, and those that they do.
    pub assumed: BTreeSet<String>,
    pub bounds: BTreeSet<String>,
}

impl Limits {
    fn of(system: &System<'_>, program: &Program) -> Self {
        let free = |name: &str| system.params.iter().any(|(n, _, _)| n == name);
        Limits {
            held: program.params.iter().map(|p| p.name.clone()).filter(|n| !free(n)).collect(),
            assumed: system.assumed.iter().cloned().collect(),
            bounds: system.bounds.iter().cloned().collect(),
        }
    }

    fn join(&mut self, other: Limits) {
        self.held.extend(other.held);
        self.assumed.extend(other.assumed);
        self.bounds.extend(other.bounds);
    }

    /// The limits in words, to go after "every length". Empty if there are none.
    pub fn text(&self, program: &Program) -> String {
        if *self == Limits::default() {
            return String::new();
        }
        let free: Vec<&str> = program.params.iter().map(|p| p.name.as_str()).filter(|n| !self.held.contains(*n)).collect();
        let limits: Vec<&str> = self.assumed.iter().chain(&self.bounds).map(String::as_str).collect();
        super::params(program, &free, &limits)
    }
}

/// The outcome of a proof by cases.
pub(crate) struct Outcome {
    /// What every system that the proof asked about holds of the params, together.
    pub limits: Limits,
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
    /// Each case that z3 gave up on, by its process, with the words that decide its branches, the
    /// most telling first: each with the literals it is compared with.
    pub gave_up: Vec<(String, Compared)>,
    /// Largest case that z3 gave up on: `(step_shown, total_terms, Option<(subterm_label, line, delta_terms)>)`.
    pub largest_giveup: Option<GiveUpInfo>,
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
    /// Where z3 gave up on something, the words that decide the step's branches.
    words: Option<Vec<(String, Vec<u64>)>>,
    /// Largest sub-term recorded when z3 gave up on this case.
    largest: Option<(String, u32, usize)>,
    limits: Limits,
}

/// The step of a counterexample that is the start itself.
const START: &str = "the start";

/// Where code or a claim may panic, or with `overflow` may overflow. What cannot be read may do both.
fn failing(sites: &[Site], overflow: bool) -> Vec<T> {
    let fails = |kind| match kind {
        Kind::Overflow => overflow,
        Kind::Panic | Kind::Ghost => !overflow,
        Kind::Unread => true,
    };
    sites.iter().filter(|s| fails(s.kind)).map(|s| s.when).collect()
}

/// That `goal` is true in the state `on` and that reading it there overflows nowhere, with the places
/// where it may.
fn sound(system: &System<'_>, terms: &mut Terms, on: (&State, Option<&State>), goal: &Goal<'_>) -> Result<(T, Vec<T>), String> {
    let c = infer::claim(system, terms, on, goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).map_err(|r| r.what)?;
    let over: Vec<T> = c.overflows.iter().chain(&c.spared).map(|s| s.when).collect();
    let mut all = vec![c.holds];
    all.extend(over.iter().map(|when| terms.not(*when)));
    Ok((terms.and(&all), over))
}

/// That a step whose guard is `tokens` cannot be taken from `state`: the guard is false there, and
/// reading it neither panics nor overflows.
fn disabled(system: &System<'_>, terms: &mut Terms, tokens: &[Token]) -> Result<T, String> {
    let goal = Goal { name: "enabled", line: tokens.first().map_or(1, |t| t.line), expr: &tokens.to_vec(), step: false, lemma: false, helper: true, given: false, by: None, pre_all: false };
    let c = infer::claim(system, terms, (&system.state, None), &goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).map_err(|r| r.what)?;
    let any: Vec<T> = [c.holds].into_iter().chain(c.overflows.iter().chain(&c.spared).chain(&c.panics).map(|s| s.when)).collect();
    let any = terms.or(&any);
    Ok(terms.not(any))
}

/// Proves the claims of `program` with the variants `selected` on by the cases of `plan`, and that no
/// step panics, and with `overflows` that none overflows either.
pub(crate) fn prove(program: &Program, selected: &[String], plan: &Plan, spec: &str, overflows: bool) -> Result<Outcome, String> {
    let first = attempt(program, selected, plan, spec, overflows, &BTreeSet::new())?;
    standing(program, selected, plan, spec, first)
}

/// `out` with each claim that it proves proved again without the claims that z3 gave up on, which the
/// proof assumed before every step. This repeats while z3 gives up on more.
fn standing(program: &Program, selected: &[String], plan: &Plan, spec: &str, mut out: Outcome) -> Result<Outcome, String> {
    let mut without: BTreeSet<String> = BTreeSet::new();
    loop {
        let proved = |c: &(String, u32, bool, Fate)| matches!(c.3, Fate::Proved);
        let rests = out.claims.iter().any(|c| matches!(c.3, Fate::Unknown(_)) && !without.contains(&c.0));
        if !rests || !out.claims.iter().any(proved) {
            return Ok(out);
        }
        without = out.claims.iter().filter(|c| !proved(c)).map(|c| c.0.clone()).collect();
        let again = attempt(program, selected, plan, spec, false, &without)?;
        for claim in out.claims.iter_mut().filter(|c| proved(c)) {
            claim.3 = again.claims.iter().find(|c| c.0 == claim.0).map_or_else(|| Fate::Unsettled("it was not proved again".into()), |c| c.3.clone());
        }
        out.limits.join(again.limits);
        out.covers.extend(again.covers);
        out.settled &= again.settled;
        let named: Vec<String> = without.iter().map(|n| format!("`{n}`")).collect();
        out.notes.extend(again.notes.into_iter().map(|n| format!("without {}: {n}", named.join(" and "))));
    }
}

/// One proof of the claims that are not in `without`, each of which it assumes before every step.
fn attempt(program: &Program, selected: &[String], plan: &Plan, spec: &str, overflows: bool, without: &BTreeSet<String>) -> Result<Outcome, String> {
    crate::slice::record_ran();
    // The claims that `--only` leaves out of the proof are assumed here, never proved (F6.10).
    let mut given = super::saved::ASSUMED.get().cloned().unwrap_or_default();
    given.extend(super::saved::ONLY_GIVEN.get().cloned().unwrap_or_default());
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
    let mut fates: Vec<Option<Fate>> = goals.iter().map(|g| without.contains(g.name).then(|| Fate::Unsettled("it is left out of this proof".into()))).collect();
    let (mut start_panics, mut start_overflows) = (None, None);

    let mut limits = Limits::default();

    // The start.
    {
        let mut terms = Terms::default();
        let system = built(&base, selected, &mut terms)?;
        limits.join(Limits::of(&system, program));
        let mut z3 = Solver::start(deadline()).map_err(|h| h.to_string())?;
        let mut given = system.starts.clone();
        for site in system.start_sites.iter().filter(|s| s.kind == Kind::Panic) {
            given.push(terms.not(site.when));
        }
        for (overflow, found) in [(false, &mut start_panics), (true, &mut start_overflows)] {
            let sites = failing(&system.start_sites, overflow);
            if sites.is_empty() || overflow && !overflows {
                continue;
            }
            let any = terms.or(&sites);
            let none = terms.not(any);
            *found = Some(refuted(&mut z3, &terms, &system.starts, none)?);
        }
        for (g, goal) in goals.iter().enumerate().filter(|(_, goal)| !without.contains(goal.name)) {
            let (holds, _) = sound(&system, &mut terms, (&system.init, None), goal)?;
            match refuted(&mut z3, &terms, &given, holds)? {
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
    let (mut guard_overflows, mut guard_unknown) = (Vec::new(), Vec::new());
    let mut alive: Vec<bool> = fates.iter().map(Option::is_none).collect();
    let mut rounds = 0;
    let mut panics = Vec::new();
    let mut overflowed_ctis = Vec::new();
    let (mut unknown_panics, mut unknown_overflows) = (Vec::new(), Vec::new());
    let mut gave_up = Vec::new();
    let mut largest_giveup: Option<GiveUpInfo>;
    let mut settled;
    let mut unknown: Vec<Vec<String>> = vec![Vec::new(); goals.len()];
    loop {
        rounds += 1;
        covers.clear();
        guard_overflows.clear();
        guard_unknown.clear();
        let mut base_terms = Terms::default();
        let base_system = built(&base, selected, &mut base_terms)?;
        limits.join(Limits::of(&base_system, program));
        let base_assumed = assumed(&base_system, &mut base_terms, &base_system.state, &goals, &alive)?;
        base_terms.settle();
        {
            let mut cover_terms = base_terms.clone();
            let mut z3 = Solver::start(deadline()).map_err(|h| h.to_string())?;
            let mut cover_declared = Set::default();
            let mut text = String::new();
            declare_assert(&cover_terms, &base_assumed, &mut cover_declared, &mut text);
            if !text.is_empty() {
                z3.send(&text).map_err(|h| h.to_string())?;
            }
            for cover in &plan.covers {
                let tokens = predicate(&cover.outside);
                let goal = Goal { name: "cover", line: cover.line, expr: &tokens, step: false, lemma: false, helper: true, given: false, by: None, pre_all: false };
                let outside = infer::claim(&base_system, &mut cover_terms, (&base_system.state, None), &goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).map_err(|r| r.what)?;
                let words = shown(&base_system, &mut cover_terms, &base_system.state, spec);
                let mut ask = |terms: &Terms, never: T| -> Result<Option<Before>, String> {
                    let mut answer = witness_in_scope(&mut z3, terms, &base_assumed, &mut cover_declared, &[], never, &words, words.len())?;
                    if matches!(answer, Some(Err(()))) {
                        answer = witness_fresh(&mut z3, terms, &base_assumed, never, &words, words.len())?;
                        recover_scope(&mut z3, terms, &base_assumed, &mut cover_declared)?;
                    }
                    Ok(answer.map(|a| a.map(|values| nonzero(&words, &values)).map_err(|()| "z3 gave up on it".to_owned())))
                };
                let inside = cover_terms.not(outside.holds);
                if let Some(before) = ask(&cover_terms, inside)? {
                    covers.push((cover.shown.clone(), cover.split.clone(), before));
                }
                if !outside.panics.is_empty() {
                    let fine: Vec<T> = outside.panics.iter().map(|s| cover_terms.not(s.when)).collect();
                    let fine = cover_terms.and(&fine);
                    if let Some(before) = ask(&cover_terms, fine)? {
                        let why = before.map_or_else(|why| why, |at| format!("its guard or a split word may panic, from a state where every claim holds: {}", at.iter().map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", ")));
                        covers.push((cover.shown.clone(), cover.split.clone(), Err(why)));
                    }
                }
                if overflows && !outside.overflows.is_empty() {
                    let fine: Vec<T> = outside.overflows.iter().map(|s| cover_terms.not(s.when)).collect();
                    let fine = cover_terms.and(&fine);
                    match ask(&cover_terms, fine)? {
                        None => {}
                        Some(Ok(before)) => guard_overflows.push(Cti { step: cover.shown.clone(), before, changed: Vec::new(), wraps: true, rescued: Vec::new() }),
                        Some(Err(_)) => guard_unknown.push(cover.shown.clone()),
                    }
                }
            }
        }
        let next = AtomicUsize::new(0);
        let found: Vec<AtomicUsize> = (0..goals.len() * actions.len()).map(|_| AtomicUsize::new(0)).collect();
        let panicked: Vec<AtomicUsize> = (0..actions.len()).map(|_| AtomicUsize::new(0)).collect();
        let overflowed: Vec<AtomicUsize> = (0..actions.len()).map(|_| AtomicUsize::new(if overflows { 0 } else { CTIS })).collect();
        let jobs = jobs().min(plan.cases.len()).max(1);
        let mut batched_case = vec![false; plan.cases.len()];
        let mut batches = Vec::new();
        for batch in &plan.batches {
            if let Some(step) = build_batch(
                &base,
                selected,
                batch,
                plan,
                &action_of,
                &order,
                &goals,
                &alive,
                panicked[action_of[batch.cases[0]]].load(Ordering::Relaxed) < CTIS,
                overflowed[action_of[batch.cases[0]]].load(Ordering::Relaxed) < CTIS,
                spec,
            ) {
                for &(k, _) in &step.conds {
                    batched_case[k] = true;
                }
                limits.join(step.limits.clone());
                batches.push(step);
            }
        }
        let unbatched_order: Vec<usize> = order.iter().copied().filter(|&k| !batched_case[k]).collect();
        let results: Mutex<Vec<(usize, Answers)>> = Mutex::new(Vec::new());
        let failed: Mutex<Option<String>> = Mutex::new(None);
        for batch in &batches {
            let batch_next = AtomicUsize::new(0);
            let bjobs = jobs.min(batch.conds.len()).max(1);
            std::thread::scope(|scope| {
                for _ in 0..bjobs {
                    let (base_system, base_terms, base_assumed, goals, alive, enabled, found, panicked, overflowed, batch_next, results, failed) = (
                        &base_system,
                        &base_terms,
                        &base_assumed,
                        &goals,
                        &alive,
                        &enabled,
                        &found,
                        &panicked,
                        &overflowed,
                        &batch_next,
                        &results,
                        &failed,
                    );
                    scope.spawn(move || {
                        let mut batch_z3 = match Solver::start(deadline()) {
                            Ok(z3) => z3,
                            Err(h) => {
                                *failed.lock().unwrap() = Some(h.to_string());
                                return;
                            }
                        };
                        let mut scope_declared = Set::default();
                        if let Err(why) = recover_scope(&mut batch_z3, &batch.terms, &batch.given, &mut scope_declared) {
                            *failed.lock().unwrap() = Some(why);
                            return;
                        }
                        let mut preload = String::new();
                        batch.terms.declare(batch.every, &mut scope_declared, &mut preload);
                        for (_, w) in &batch.wanted {
                            batch.terms.declare(*w, &mut scope_declared, &mut preload);
                        }
                        for (_, t) in batch.before.iter().chain(&batch.after) {
                            batch.terms.declare(*t, &mut scope_declared, &mut preload);
                        }
                        if !preload.is_empty() {
                            if let Err(h) = batch_z3.send(&preload) {
                                *failed.lock().unwrap() = Some(h.to_string());
                                return;
                            }
                        }
                        let mut enabled_z3: Option<(Solver, Set)> = None;
                        let mut fallback_z3: Option<Solver> = None;
                        let a = batch.action;
                        let caps = (&found[a * goals.len()..(a + 1) * goals.len()], &panicked[a], &overflowed[a]);
                        loop {
                            let idx = batch_next.fetch_add(1, Ordering::Relaxed);
                            if idx >= batch.conds.len() || failed.lock().unwrap().is_some() {
                                return;
                            }
                            let (k, cond_k) = batch.conds[idx];
                            let res = run_batched_case(
                                program,
                                selected,
                                base_system,
                                base_terms,
                                base_assumed,
                                batch,
                                plan,
                                k,
                                cond_k,
                                enabled[k].as_deref(),
                                goals,
                                alive,
                                caps,
                                spec,
                                &mut batch_z3,
                                &mut scope_declared,
                                &mut enabled_z3,
                                &mut fallback_z3,
                            );
                            match res {
                                Ok(answers) => {
                                    if solver::tracing() {
                                        eprintln!(
                                            "danger prove: case {} of {}: `{}`: {}, {} terms (batched), {} ms",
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
            if let Some(why) = failed.lock().unwrap().take() {
                return Err(why);
            }
        }
        let ujobs = jobs.min(unbatched_order.len()).max(1);
        if !unbatched_order.is_empty() {
            std::thread::scope(|scope| {
                for _ in 0..ujobs {
                    let (base_system, base_terms, base_assumed, goals, alive, enabled, unbatched_order, action_of, found, panicked, overflowed, next, results, failed) = (
                        &base_system,
                        &base_terms,
                        &base_assumed,
                        &goals,
                        &alive,
                        &enabled,
                        &unbatched_order,
                        &action_of,
                        &found,
                        &panicked,
                        &overflowed,
                        &next,
                        &results,
                        &failed,
                    );
                    scope.spawn(move || {
                        let mut z3 = match Solver::start(deadline()) {
                            Ok(z3) => z3,
                            Err(h) => {
                                *failed.lock().unwrap() = Some(h.to_string());
                                return;
                            }
                        };
                        let mut enabled_z3: Option<(Solver, Set)> = None;
                        loop {
                            let k = next.fetch_add(1, Ordering::Relaxed);
                            if k >= unbatched_order.len() || failed.lock().unwrap().is_some() {
                                return;
                            }
                            let k = unbatched_order[k];
                            let a = action_of[k];
                            let caps = (&found[a * goals.len()..(a + 1) * goals.len()], &panicked[a], &overflowed[a]);
                            match case(program, selected, base_system, base_terms, base_assumed, plan, k, enabled[k].as_deref(), goals, alive, caps, spec, &mut z3, &mut enabled_z3) {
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
        }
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
        gave_up.clear();
        largest_giveup = None;
        for u in &mut unknown {
            u.clear();
        }
        for (k, mut answers) in results {
            limits.join(std::mem::take(&mut answers.limits));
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
                    match fates[g].get_or_insert_with(|| Fate::Broken(Vec::new(), None)) {
                        Fate::Broken(all, _) if all.len() < 64 => all.push(cti),
                        _ => {}
                    }
                    broke = true;
                }
            }
            for g in answers.unknown {
                unknown[g].push(plan.cases[k].shown.clone());
            }
            if let Some(words) = answers.words {
                gave_up.push((plan.cases[k].process.clone(), words));
                if largest_giveup.as_ref().is_none_or(|x| answers.terms > x.1) {
                    largest_giveup = Some((plan.cases[k].shown.clone(), answers.terms, answers.largest));
                }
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
    let mut claims: Vec<(String, u32, bool, Fate)> = goals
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
    if program.procs.len() <= 256 && claims.iter().any(|c| matches!(c.3, Fate::Broken(_, None))) {
        let mut terms = Terms::default();
        if let Ok(system) = built(program, selected, &mut terms) {
            let far = super::saved::run::far();
            for (g, claim) in claims.iter_mut().enumerate() {
                if let Fate::Broken(_, run @ None) = &mut claim.3 {
                    *run = infer::contradicted(&system, &mut terms, &goals[g], Some(&far));
                }
            }
        }
    }
    if overflowed_ctis.is_empty() {
        overflowed_ctis = guard_overflows;
    }
    unknown_overflows.extend(guard_unknown);
    for (found, ctis, unknown) in [(start_panics, &mut panics, &mut unknown_panics), (start_overflows, &mut overflowed_ctis, &mut unknown_overflows)] {
        match found {
            Some(Verdict::Sat) => ctis.push(Cti { step: START.to_owned(), before: Vec::new(), changed: Vec::new(), wraps: false, rescued: Vec::new() }),
            Some(Verdict::Unknown) => unknown.push(START.to_owned()),
            Some(Verdict::Unsat) | None => {}
        }
    }
    Ok(Outcome { limits, claims, covers, panics, overflows: overflowed_ctis, unknown_panics, unknown_overflows, settled, notes, gave_up, largest_giveup })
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

/// At most this many claims that were not assumed are tried on a counterexample, to name the one
/// that rules it out.
const RESCUERS: usize = 16;

/// The claims that a proof did not assume, each as it reads in `state`, with why it was left out.
fn unassumed(system: &System<'_>, terms: &mut Terms, state: &State, goals: &[Goal<'_>], alive: &[bool]) -> Result<Vec<(String, Left, Vec<T>)>, String> {
    let mut out = Vec::new();
    let broken = goals.iter().zip(alive).filter(|(_, a)| !**a).map(|(g, _)| (g.name, g.line, g.expr, Left::Broken));
    for (name, line, expr, why) in broken.take(RESCUERS) {
        let goal = Goal { name, line, expr, step: false, lemma: true, helper: false, given: false, by: None, pre_all: false };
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
        let goal = Goal { name, line: *line, expr, step: false, lemma: true, helper: false, given: false, by: None, pre_all: false };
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

struct BatchStep {
    terms: Terms,
    given: Vec<T>,
    wanted: Vec<(Want, T)>,
    every: T,
    before: Vec<(String, T)>,
    after: Vec<(String, T)>,
    unassumed: Vec<(String, Left, Vec<T>)>,
    conds: Vec<(usize, T)>,
    action: usize,
    limits: Limits,
}

#[allow(clippy::too_many_arguments)]
fn build_batch(
    base: &Program,
    selected: &[String],
    batch: &crate::spec_proof::Batch,
    plan: &Plan,
    action_of: &[usize],
    order: &[usize],
    goals: &[Goal<'_>],
    alive: &[bool],
    check_panics: bool,
    check_overflows: bool,
    spec: &str,
) -> Option<BatchStep> {
    if batch.cases.len() < 2 {
        return None;
    }
    let mut one = base.clone();
    one.procs = vec![batch.proc.clone()];
    let mut terms = Terms::default();
    let system = built(&one, selected, &mut terms).ok()?;
    if terms.len() > BATCH_MAX_TERMS || system.transitions.len() != 1 {
        return None;
    }
    let t = &system.transitions[0];
    if t.bare.is_some() {
        return None;
    }
    let mut given = assumed(&system, &mut terms, &system.state, goals, alive).ok()?;
    given.extend(&t.when);
    let mut wanted: Vec<(Want, T)> = Vec::new();
    let mut read_over: Vec<T> = Vec::new();
    for (g, goal) in goals.iter().enumerate().filter(|(g, _)| alive[*g]) {
        let (holds, over) = sound(&system, &mut terms, (&t.next, Some(&system.state)), goal).ok()?;
        read_over.extend(over);
        wanted.push((Want::Claim(g), holds));
    }
    let panics = failing(&t.sites, false);
    if !panics.is_empty() && check_panics {
        let any = terms.or(&panics);
        let safe = terms.not(any);
        wanted.push((Want::NoPanic, safe));
    }
    let overflows = failing(&t.sites, true);
    if !overflows.is_empty() && check_overflows {
        let any = terms.or(&overflows);
        let fits = terms.not(any);
        wanted.push((Want::NoOverflow, fits));
    }
    if wanted.is_empty() {
        return None;
    }
    let all: Vec<T> = wanted.iter().map(|(_, w)| *w).collect();
    let every = terms.and(&all);
    let before = shown(&system, &mut terms, &system.state, spec);
    let mut after = shown(&system, &mut terms, &t.next, spec);
    read_over.extend(&overflows);
    let overflow = terms.or(&read_over);
    after.push((OVERFLOWS.to_owned(), overflow));
    let unassumed = unassumed(&system, &mut terms, &system.state, goals, alive).ok()?;
    let mut conds = Vec::with_capacity(batch.cases.len());
    for &k in &batch.cases {
        let sel = plan.cases[k].batch.as_ref()?;
        let mut parts = Vec::new();
        for (idx, pcond) in &sel.params {
            let &choice_t = t.choices.get(*idx)?;
            if !terms.is_word(choice_t) {
                return None;
            }
            let w = terms.width(choice_t);
            let eq_val = |terms: &mut Terms, v: u64| {
                if w < 64 && v >= (1u64 << w) {
                    terms.bool(false)
                } else {
                    let lit = terms.bv(w, v);
                    terms.eq(choice_t, lit)
                }
            };
            match pcond {
                ParamCond::Is(v) => parts.push(eq_val(&mut terms, *v)),
                ParamCond::Outside(vs) => {
                    let any: Vec<T> = vs.iter().map(|v| eq_val(&mut terms, *v)).collect();
                    let in_any = terms.or(&any);
                    parts.push(terms.not(in_any));
                }
            }
        }
        if let Some(state_pred) = &sel.state {
            let tokens = predicate(state_pred);
            let goal = Goal { name: "in", line: tokens.first().map_or(1, |tok| tok.line), expr: &tokens, step: false, lemma: false, helper: true, given: false, by: None, pre_all: false };
            let c = infer::claim(&system, &mut terms, (&system.state, None), &goal, Reading::Claim(Vec::new()), Overflow::Excluded, (&Keys::new(), &[])).ok()?;
            if !c.overflows.is_empty() || !c.panics.is_empty() {
                return None;
            }
            parts.push(c.holds);
        }
        conds.push((k, terms.and(&parts)));
    }
    if terms.len() > BATCH_MAX_TERMS {
        return None;
    }
    let pos: std::collections::HashMap<usize, usize> = order.iter().enumerate().map(|(i, &k)| (k, i)).collect();
    conds.sort_by_key(|(k, _)| pos.get(k).copied().unwrap_or(usize::MAX));
    let action = action_of[batch.cases[0]];
    let limits = Limits::of(&system, base);
    terms.settle();
    Some(BatchStep { terms, given, wanted, every, before, after, unassumed, conds, action, limits })
}

#[allow(clippy::too_many_arguments)]
fn run_batched_case(
    program: &Program,
    selected: &[String],
    base_system: &System<'_>,
    base_terms: &Terms,
    base_assumed: &[T],
    batch: &BatchStep,
    plan: &Plan,
    k: usize,
    cond_k: T,
    enabled: Option<&[Token]>,
    goals: &[Goal<'_>],
    alive: &[bool],
    (found, panicked, overflowed): (&[AtomicUsize], &AtomicUsize, &AtomicUsize),
    spec: &str,
    batch_z3: &mut Solver,
    scope_declared: &mut Set,
    enabled_z3: &mut Option<(Solver, Set)>,
    fallback_z3: &mut Option<Solver>,
) -> Result<Answers, String> {
    let started = Instant::now();
    let mut out = Answers::default();
    let label = format!("case {}", plan.cases[k].shown);
    if (0..goals.len()).all(|g| !alive[g] || found[g].load(Ordering::Relaxed) >= CTIS) && panicked.load(Ordering::Relaxed) >= CTIS && overflowed.load(Ordering::Relaxed) >= CTIS {
        out.skipped = true;
        return Ok(out);
    }
    if let Some(tokens) = enabled {
        let mut terms = base_terms.clone();
        let off = disabled(base_system, &mut terms, tokens)?;
        let (ez3, edeclared) = match enabled_z3 {
            Some(pair) => pair,
            None => {
                let mut ez3 = Solver::start(deadline()).map_err(|h| h.to_string())?;
                let mut edeclared = Set::default();
                let mut text = String::new();
                declare_assert(base_terms, base_assumed, &mut edeclared, &mut text);
                if !text.is_empty() {
                    ez3.send(&text).map_err(|h| h.to_string())?;
                }
                enabled_z3.insert((ez3, edeclared))
            }
        };
        if solver::labelled(&label, || refuted_in_scope(ez3, &terms, base_assumed, edeclared, &[], off))? == Verdict::Unsat {
            out.vacuous = true;
            out.millis = started.elapsed().as_millis();
            return Ok(out);
        }
    }
    let fallback = |fallback_z3: &mut Option<Solver>, enabled_z3: &mut Option<(Solver, Set)>| {
        let z3 = match fallback_z3 {
            Some(z3) => z3,
            None => fallback_z3.insert(Solver::start(deadline()).map_err(|h| h.to_string())?),
        };
        case(program, selected, base_system, base_terms, base_assumed, plan, k, enabled, goals, alive, (found, panicked, overflowed), spec, z3, enabled_z3)
    };
    match solver::labelled(&label, || refuted_in_scope(batch_z3, &batch.terms, &batch.given, scope_declared, &[cond_k], batch.every))? {
        Verdict::Unsat => {
            out.terms = batch.terms.len();
            out.millis = started.elapsed().as_millis();
            return Ok(out);
        }
        Verdict::Unknown => return fallback(fallback_z3, enabled_z3),
        Verdict::Sat => {}
    }
    let words: Vec<(String, T)> = batch.before.iter().chain(&batch.after).cloned().collect();
    let shown_case = &plan.cases[k].shown;
    let mut local_broken = Vec::new();
    let mut local_panics = Vec::new();
    let mut local_overflows = Vec::new();
    for &(g, w) in &batch.wanted {
        match g {
            Want::Claim(idx) if !alive[idx] || found[idx].load(Ordering::Relaxed) >= CTIS => continue,
            Want::NoPanic if panicked.load(Ordering::Relaxed) >= CTIS => continue,
            Want::NoOverflow if overflowed.load(Ordering::Relaxed) >= CTIS => continue,
            _ => {}
        }
        let answer = solver::labelled(&label, || {
            witness_in_scope(batch_z3, &batch.terms, &batch.given, scope_declared, &[cond_k], w, &words, batch.before.len())
        })?;
        match answer {
            None => {}
            Some(Err(())) => return fallback(fallback_z3, enabled_z3),
            Some(Ok(values)) => {
                let (pre, post) = values.split_at(batch.before.len());
                let wraps = post.last().is_some_and(|v| *v != 0);
                let post = &post[..post.len() - 1];
                let mut rescued = Vec::new();
                for (name, why, holds) in &batch.unassumed {
                    let mut extra = Vec::with_capacity(1 + holds.len());
                    extra.push(cond_k);
                    extra.extend_from_slice(holds);
                    if solver::labelled(&label, || refuted_in_scope(batch_z3, &batch.terms, &batch.given, scope_declared, &extra, w))? == Verdict::Unsat {
                        rescued.push((name.clone(), *why));
                    }
                }
                let cti = Cti { step: shown_case.clone(), before: nonzero(&batch.before, pre), changed: changes(&batch.before, pre, post), wraps, rescued };
                match g {
                    Want::Claim(idx) => local_broken.push((idx, cti)),
                    Want::NoPanic => local_panics.push(cti),
                    Want::NoOverflow => local_overflows.push(cti),
                }
            }
        }
    }
    for (idx, cti) in local_broken {
        if solver::tracing() {
            eprintln!("danger prove: counterexample to `{}`:\n{}", goals[idx].name, cti.text("    "));
        }
        found[idx].fetch_add(1, Ordering::Relaxed);
        out.broken.push((idx, cti));
    }
    for cti in local_panics {
        if solver::tracing() {
            eprintln!("danger prove: counterexample to a panic:\n{}", cti.text("    "));
        }
        panicked.fetch_add(1, Ordering::Relaxed);
        out.panics.push(cti);
    }
    for cti in local_overflows {
        if solver::tracing() {
            eprintln!("danger prove: counterexample to an overflow:\n{}", cti.text("    "));
        }
        overflowed.fetch_add(1, Ordering::Relaxed);
        out.overflows.push(cti);
    }
    out.terms = batch.terms.len();
    out.millis = started.elapsed().as_millis();
    Ok(out)
}

/// One case in one round.
#[allow(clippy::too_many_arguments)]
fn case(
    program: &Program,
    selected: &[String],
    base_system: &System<'_>,
    base_terms: &Terms,
    base_assumed: &[T],
    plan: &Plan,
    k: usize,
    enabled: Option<&[Token]>,
    goals: &[Goal<'_>],
    alive: &[bool],
    (found, panicked, overflowed): (&[AtomicUsize], &AtomicUsize, &AtomicUsize),
    spec: &str,
    z3: &mut Solver,
    enabled_z3: &mut Option<(Solver, Set)>,
) -> Result<Answers, String> {
    let started = Instant::now();
    let mut out = Answers::default();
    let label = format!("case {}", plan.cases[k].shown);
    if (0..goals.len()).all(|g| !alive[g] || found[g].load(Ordering::Relaxed) >= CTIS) && panicked.load(Ordering::Relaxed) >= CTIS && overflowed.load(Ordering::Relaxed) >= CTIS {
        out.skipped = true;
        return Ok(out);
    }
    if let Some(tokens) = enabled {
        let mut terms = base_terms.clone();
        let off = disabled(base_system, &mut terms, tokens)?;
        let (ez3, edeclared) = match enabled_z3 {
            Some(pair) => pair,
            None => {
                let mut ez3 = Solver::start(deadline()).map_err(|h| h.to_string())?;
                let mut edeclared = Set::default();
                let mut text = String::new();
                declare_assert(base_terms, base_assumed, &mut edeclared, &mut text);
                if !text.is_empty() {
                    ez3.send(&text).map_err(|h| h.to_string())?;
                }
                enabled_z3.insert((ez3, edeclared))
            }
        };
        if solver::labelled(&label, || refuted_in_scope(ez3, &terms, base_assumed, edeclared, &[], off))? == Verdict::Unsat {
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
    out.limits = Limits::of(&system, program);
    let shown_case = &plan.cases[k].shown;
    for t in &system.transitions {
        let mut given = assumed(&system, &mut terms, &system.state, goals, alive)?;
        given.extend(&t.when);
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
        let mut read_over: Vec<T> = Vec::new();
        // A claim with enough counterexamples already fails this round: the next asks again.
        let wanted_goal = |g: usize| alive[g] && found[g].load(Ordering::Relaxed) < CTIS;
        for (g, goal) in goals.iter().enumerate().filter(|(g, _)| wanted_goal(*g)) {
            let (holds, over) = sound(&system, &mut terms, (&t.next, Some(&system.state)), goal)?;
            read_over.extend(over);
            wanted.push((Want::Claim(g), holds));
        }
        let panics = failing(&t.sites, false);
        if !panics.is_empty() && panicked.load(Ordering::Relaxed) < CTIS {
            let any = terms.or(&panics);
            let safe = terms.not(any);
            wanted.push((Want::NoPanic, safe));
        }
        let overflows = failing(&t.sites, true);
        if !overflows.is_empty() && overflowed.load(Ordering::Relaxed) < CTIS {
            let any = terms.or(&overflows);
            let fits = terms.not(any);
            wanted.push((Want::NoOverflow, fits));
        }
        let all: Vec<T> = wanted.iter().map(|(_, w)| *w).collect();
        let every = terms.and(&all);
        // What the invariant of a loop gives may not show that it holds.
        let bare: Option<Vec<T>> = t.bare.as_ref().map(|bare| given.iter().filter(|g| !t.when.contains(g)).chain(bare).copied().collect());
        let mut scope_declared = Set::default();
        let mut scope_is_bare = false;
        let mut scope_loaded = false;
        if bare.is_none() {
            recover_scope(z3, &terms, &given, &mut scope_declared)?;
            scope_loaded = true;
            match solver::labelled(&label, || refuted_in_scope(z3, &terms, &given, &mut scope_declared, &[], every))? {
                Verdict::Unsat => continue,
                Verdict::Unknown => {
                    if solver::labelled(&label, || refuted(z3, &terms, &given, every))? == Verdict::Unsat {
                        continue;
                    }
                    scope_loaded = false;
                }
                Verdict::Sat => {}
            }
        }
        let before = shown(&system, &mut terms, &system.state, spec);
        let mut after = shown(&system, &mut terms, &t.next, spec);
        read_over.extend(&overflows);
        let overflow = terms.or(&read_over);
        after.push((OVERFLOWS.to_owned(), overflow));
        let words: Vec<(String, T)> = before.iter().chain(&after).cloned().collect();
        let mut others: Option<Vec<(String, Left, Vec<T>)>> = None;
        for (g, w) in wanted {
            let want_bare = !matches!(g, Want::Claim(_)) && bare.is_some();
            let scope_given = if want_bare { bare.as_deref().unwrap() } else { &given };
            if !scope_loaded || scope_is_bare != want_bare {
                recover_scope(z3, &terms, scope_given, &mut scope_declared)?;
                scope_is_bare = want_bare;
                scope_loaded = true;
            }
            let answer = match solver::labelled(&label, || witness_in_scope(z3, &terms, scope_given, &mut scope_declared, &[], w, &words, before.len()))? {
                Some(Err(())) => {
                    let fallback = solver::labelled(&label, || witness_fresh(z3, &terms, scope_given, w, &words, before.len()))?;
                    recover_scope(z3, &terms, scope_given, &mut scope_declared)?;
                    fallback
                }
                other => other,
            };
            // Where z3 gives up on every site of a kind at once, it is asked of fewer at a time.
            let answer = match (answer, g) {
                (Some(Err(())), Want::NoPanic) if panics.len() > 1 => solver::labelled(&label, || parted_in_scope(z3, &mut terms, scope_given, &mut scope_declared, &panics, &words, before.len()))?,
                (Some(Err(())), Want::NoOverflow) if overflows.len() > 1 => solver::labelled(&label, || parted_in_scope(z3, &mut terms, scope_given, &mut scope_declared, &overflows, &words, before.len()))?,
                (answer, _) => answer,
            };
            if matches!(answer, Some(Err(()))) && out.words.is_none() {
                out.words = Some(deciding(&system, &mut terms, t, spec, &plan.cases[k].symbolic_params));
                out.largest = t.largest_subterm.clone();
            }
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
                    let rescuers = match &others {
                        Some(list) => list,
                        None => others.insert(unassumed(&system, &mut terms, &system.state, goals, alive)?),
                    };
                    let mut rescued = Vec::new();
                    for (name, why, holds) in rescuers {
                        if solver::labelled(&label, || refuted_in_scope(z3, &terms, scope_given, &mut scope_declared, holds, w))? == Verdict::Unsat {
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

/// The most words that a case that z3 gave up on names as ones to split it on.
const DECIDING: usize = 6;

/// The most values of a word that a split of it takes.
const SPLIT_VALUES: usize = 64;

/// The words of the spec's state and symbolic action parameters that decide the branches of `t`.
fn deciding(system: &System<'_>, terms: &mut Terms, t: &steps::Transition, spec: &str, symbolic_params: &[(String, Option<Vec<u64>>)]) -> Vec<(String, Vec<u64>)> {
    let mut words = shown(system, terms, &system.state, spec);
    words.truncate(words.len() - system.params.len());
    let mut param_domains: std::collections::BTreeMap<&str, Option<&[u64]>> = std::collections::BTreeMap::new();
    for ((name, dom), choice_t) in symbolic_params.iter().zip(&t.choices) {
        words.push((name.clone(), *choice_t));
        param_domains.insert(name.as_str(), dom.as_deref());
    }
    words.retain(|(_, w)| terms.is_word(*w) && terms.as_bv(*w).is_none());
    let roots: Vec<T> = t.when.iter().copied().chain(t.sites.iter().map(|s| s.when)).collect();
    let found = terms.compared(&roots, &words.iter().map(|(_, w)| *w).collect::<Vec<_>>());
    let mut ranked: Vec<(String, Vec<u64>, usize, usize)> = words
        .iter()
        .zip(found)
        .filter(|(_, (equal, _, _))| !equal.is_empty())
        .filter_map(|((name, _), (equal, bounds, many))| {
            let mut values: Vec<u64> = equal.iter().copied().chain(bounds).collect::<BTreeSet<u64>>().into_iter().collect();
            if let Some(Some(dom)) = param_domains.get(name.as_str()) {
                values.retain(|v| dom.contains(v));
                if values.is_empty() {
                    return None;
                }
            }
            (values.len() <= SPLIT_VALUES).then_some((name.clone(), values, equal.len(), many))
        })
        .collect();
    ranked.sort_by(|a, b| b.2.cmp(&a.2).then(b.3.cmp(&a.3)));
    let mut out: Vec<(String, Vec<u64>)> = ranked.into_iter().map(|(name, values, _, _)| (name, values)).collect();
    let root_consts = terms.constants(&roots);
    let mut fallback: Vec<(String, Vec<u64>)> = symbolic_params
        .iter()
        .zip(&t.choices)
        .filter_map(|((name, dom), choice_t)| {
            let vals = dom.as_ref()?;
            if (2..=SPLIT_VALUES).contains(&vals.len()) && !out.iter().any(|(n, _)| n == name) && root_consts.contains(choice_t) {
                Some((name.clone(), vals.clone()))
            } else {
                None
            }
        })
        .collect();
    fallback.sort_by_key(|(_, vals)| vals.len());
    out.extend(fallback);
    out.truncate(DECIDING);
    out
}

fn declare_assert(terms: &Terms, all: &[T], declared: &mut Set, out: &mut String) {
    for &t in all {
        terms.declare(t, declared, out);
    }
    for &t in all {
        out.push_str(&format!("(assert {})\n", terms.text(t)));
    }
}

fn recover_scope(z3: &mut Solver, terms: &Terms, base_asserted: &[T], base_declared: &mut Set) -> Result<(), String> {
    z3.reset().map_err(|h| h.to_string())?;
    z3.wait_until(deadline());
    base_declared.clear();
    let mut text = String::new();
    declare_assert(terms, base_asserted, base_declared, &mut text);
    if !text.is_empty() {
        z3.send(&text).map_err(|h| h.to_string())?;
    }
    Ok(())
}

/// Whether `base_asserted && extra_asserted` imply `holds`, checked in a pushed scope against
/// `base_declared`.
fn refuted_in_scope(
    z3: &mut Solver,
    terms: &Terms,
    base_asserted: &[T],
    base_declared: &mut Set,
    extra_asserted: &[T],
    holds: T,
) -> Result<Verdict, String> {
    let mut declared = base_declared.clone();
    let mut text = String::new();
    declare_assert(terms, extra_asserted, &mut declared, &mut text);
    terms.declare(holds, &mut declared, &mut text);
    text.push_str(&format!("(assert (not {}))\n", terms.text(holds)));
    z3.push().map_err(|h| h.to_string())?;
    z3.wait_until(deadline());
    let asked = z3.send(&text).and_then(|()| {
        let meter = Meter::new(solver::scale(QUERY_WORK), deadline());
        z3.check_case(&meter)
    });
    match asked {
        Ok(v) => {
            z3.pop().map_err(|h| h.to_string())?;
            Ok(v)
        }
        Err(Halt::Work) => {
            z3.pop().map_err(|h| h.to_string())?;
            Ok(Verdict::Unknown)
        }
        Err(Halt::Failed(why)) if why.starts_with("z3 stopped") || why.contains("out of memory") => {
            recover_scope(z3, terms, base_asserted, base_declared)?;
            Ok(Verdict::Unknown)
        }
        Err(h) => {
            let _ = z3.pop();
            Err(h.to_string())
        }
    }
}

/// Whether `given` imply `holds`.
fn refuted(z3: &mut Solver, terms: &Terms, given: &[T], holds: T) -> Result<Verdict, String> {
    z3.reset().map_err(|h| h.to_string())?;
    z3.wait_until(deadline());
    let mut declared = Set::default();
    let mut text = String::new();
    declare_assert(terms, given, &mut declared, &mut text);
    terms.declare(holds, &mut declared, &mut text);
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

fn read_words(z3: &mut Solver, names: &[String]) -> Result<Vec<u64>, String> {
    let mut values = Vec::with_capacity(names.len());
    for chunk in names.chunks(512) {
        let got = z3.values(chunk).map_err(|h| h.to_string())?;
        values.extend(got.iter().map(|v| solver::number(v).unwrap_or(0)));
    }
    Ok(values)
}

/// Shrinks a satisfying model by setting as many `zeroable` words to 0 as z3 allows quickly.
/// Returns `(values, pushed_min, recovered)` where `pushed_min` is the number of live pushed scopes
/// created here (0 when `recovered` is true).
fn minimize_model(
    z3: &mut Solver,
    terms: &Terms,
    words: &[(String, T)],
    names: &[String],
    zeroable: usize,
    mut values: Vec<u64>,
    recover: impl FnOnce(&mut Solver) -> Result<(), String>,
) -> (Vec<u64>, usize, bool) {
    let first: Vec<usize> = (0..zeroable.min(words.len())).filter(|k| values[*k] != 0).collect();
    let mut groups = vec![first];
    let mut tries = 0;
    let mut pushed_min = 0usize;
    let mut recover = Some(recover);
    while let Some(group) = groups.pop() {
        if group.is_empty() || tries >= MINIMIZING {
            continue;
        }
        tries += 1;
        let zeros: String = group.iter().map(|k| format!("(= {} {})", names[*k], zero(terms, words[*k].1))).collect::<Vec<_>>().join(" ");
        if z3.push().is_err() {
            if let Some(f) = recover.take() {
                let _ = f(z3);
            }
            return (values, 0, true);
        }
        let meter = Meter::new(solver::scale(MINIMIZE_WORK), deadline());
        match z3.send(&format!("(assert (and true {zeros}))\n")).and_then(|()| z3.check_once(&meter)) {
            Ok(Verdict::Sat) => match read_words(z3, names) {
                Ok(v) => {
                    values = v;
                    pushed_min += 1;
                }
                Err(_) => {
                    pushed_min += 1;
                    break;
                }
            },
            Ok(_) | Err(Halt::Work) => {
                if z3.pop().is_err() {
                    if let Some(f) = recover.take() {
                        let _ = f(z3);
                    }
                    return (values, 0, true);
                }
                if group.len() > 1 {
                    let (a, b) = group.split_at(group.len() / 2);
                    groups.push(b.to_vec());
                    groups.push(a.to_vec());
                }
            }
            Err(Halt::Failed(why)) if why.starts_with("z3 stopped") || why.contains("out of memory") => {
                if let Some(f) = recover.take() {
                    let _ = f(z3);
                }
                return (values, 0, true);
            }
            Err(_) => {
                pushed_min += 1;
                break;
            }
        }
    }
    (values, pushed_min, false)
}

/// Depth-0 non-incremental witness query used when an incremental scope returns `Unknown`.
/// Callers that reuse `z3` with a base scope must call `recover_scope` afterwards.
fn witness_fresh(
    z3: &mut Solver,
    terms: &Terms,
    given: &[T],
    holds: T,
    words: &[(String, T)],
    zeroable: usize,
) -> Result<Option<Result<Vec<u64>, ()>>, String> {
    z3.reset().map_err(|h| h.to_string())?;
    z3.wait_until(deadline());
    let mut declared = Set::default();
    let mut text = String::new();
    declare_assert(terms, given, &mut declared, &mut text);
    terms.declare(holds, &mut declared, &mut text);
    text.push_str(&format!("(assert (not {}))\n", terms.text(holds)));
    let verdict = match z3.send(&text).and_then(|()| {
        let meter = Meter::new(solver::scale(QUERY_WORK), deadline());
        z3.check_case(&meter)
    }) {
        Ok(v) => v,
        Err(Halt::Work) => Verdict::Unknown,
        Err(Halt::Failed(why)) if why.starts_with("z3 stopped") || why.contains("out of memory") => {
            z3.reset().map_err(|h| h.to_string())?;
            return Ok(Some(Err(())));
        }
        Err(h) => return Err(h.to_string()),
    };
    match verdict {
        Verdict::Unsat => Ok(None),
        Verdict::Unknown => Ok(Some(Err(()))),
        Verdict::Sat => {
            let mut word_text = String::new();
            for (_, t) in words {
                terms.declare(*t, &mut declared, &mut word_text);
            }
            let names: Vec<String> = words.iter().map(|(_, t)| terms.text(*t)).collect();
            let values = if z3.in_fixed_model() {
                if !word_text.is_empty() {
                    z3.declare_for_model(&word_text).map_err(|h| h.to_string())?;
                }
                let values = read_words(z3, &names)?;
                if !word_text.is_empty() {
                    z3.send(&word_text).map_err(|h| h.to_string())?;
                }
                values
            } else {
                if !word_text.is_empty() {
                    z3.send(&word_text).map_err(|h| h.to_string())?;
                }
                read_words(z3, &names)?
            };
            let (values, _, _) = minimize_model(z3, terms, words, &names, zeroable, values, |_| Ok(()));
            Ok(Some(Ok(values)))
        }
    }
}

/// None if `base_asserted && extra_asserted` imply `holds`; otherwise the values of `words` in a
/// state where it fails, or `Err` if z3 gave up. Runs inside a pushed scope over `base_declared`.
#[allow(clippy::too_many_arguments)]
fn witness_in_scope(
    z3: &mut Solver,
    terms: &Terms,
    base_asserted: &[T],
    base_declared: &mut Set,
    extra_asserted: &[T],
    holds: T,
    words: &[(String, T)],
    zeroable: usize,
) -> Result<Option<Result<Vec<u64>, ()>>, String> {
    let mut declared = base_declared.clone();
    let mut text = String::new();
    declare_assert(terms, extra_asserted, &mut declared, &mut text);
    terms.declare(holds, &mut declared, &mut text);
    text.push_str(&format!("(assert (not {}))\n", terms.text(holds)));
    z3.push().map_err(|h| h.to_string())?;
    z3.wait_until(deadline());
    let verdict = match z3.send(&text).and_then(|()| {
        let meter = Meter::new(solver::scale(QUERY_WORK), deadline());
        z3.check_case(&meter)
    }) {
        Ok(v) => v,
        Err(Halt::Work) => Verdict::Unknown,
        Err(Halt::Failed(why)) if why.starts_with("z3 stopped") || why.contains("out of memory") => {
            recover_scope(z3, terms, base_asserted, base_declared)?;
            return Ok(Some(Err(())));
        }
        Err(h) => {
            let _ = z3.pop();
            return Err(h.to_string());
        }
    };
    match verdict {
        Verdict::Unsat => {
            z3.pop().map_err(|h| h.to_string())?;
            Ok(None)
        }
        Verdict::Unknown => {
            z3.pop().map_err(|h| h.to_string())?;
            Ok(Some(Err(())))
        }
        Verdict::Sat => {
            let mut word_text = String::new();
            for (_, t) in words {
                terms.declare(*t, &mut declared, &mut word_text);
            }
            let names: Vec<String> = words.iter().map(|(_, t)| terms.text(*t)).collect();
            let values = if z3.in_fixed_model() {
                if !word_text.is_empty() {
                    if let Err(e) = z3.declare_for_model(&word_text) {
                        let _ = z3.pop();
                        return Err(e.to_string());
                    }
                }
                let values = match read_words(z3, &names) {
                    Ok(v) => v,
                    Err(e) => {
                        let _ = z3.pop();
                        return Err(e);
                    }
                };
                if !word_text.is_empty() {
                    if let Err(e) = z3.send(&word_text) {
                        let _ = z3.pop();
                        return Err(e.to_string());
                    }
                }
                values
            } else {
                if !word_text.is_empty() {
                    if let Err(e) = z3.send(&word_text) {
                        let _ = z3.pop();
                        return Err(e.to_string());
                    }
                }
                match read_words(z3, &names) {
                    Ok(v) => v,
                    Err(e) => {
                        let _ = z3.pop();
                        return Err(e);
                    }
                }
            };
            let (values, pushed_min, recovered) = minimize_model(z3, terms, words, &names, zeroable, values, |z3| recover_scope(z3, terms, base_asserted, base_declared));
            if !recovered {
                for _ in 0..=pushed_min {
                    z3.pop().map_err(|h| h.to_string())?;
                }
            }
            Ok(Some(Ok(values)))
        }
    }
}

/// The most queries that [`parted_in_scope`] asks of one step.
const PARTS: usize = 256;

/// [`witness_in_scope`] of no site of `sites`, asked of a group of them at a time, each group halved
/// where z3 gives up on it: None if no site can happen, a state where one does, or `Err` if z3 gave
/// up on a site by itself or the queries ran out.
fn parted_in_scope(
    z3: &mut Solver,
    terms: &mut Terms,
    base_asserted: &[T],
    base_declared: &mut Set,
    sites: &[T],
    words: &[(String, T)],
    zeroable: usize,
) -> Result<Option<Result<Vec<u64>, ()>>, String> {
    let mut groups: Vec<&[T]> = sites.chunks(32).rev().collect();
    let (mut asked, mut gave_up) = (0, false);
    while let Some(group) = groups.pop() {
        if asked >= PARTS {
            return Ok(Some(Err(())));
        }
        asked += 1;
        let any = terms.or(group);
        let none = terms.not(any);
        match witness_in_scope(z3, terms, base_asserted, base_declared, &[], none, words, zeroable)? {
            None => {}
            Some(Ok(values)) => return Ok(Some(Ok(values))),
            Some(Err(())) if group.len() > 1 => {
                let (a, b) = group.split_at(group.len() / 2);
                groups.push(b);
                groups.push(a);
            }
            Some(Err(())) => {
                let fallback = witness_fresh(z3, terms, base_asserted, none, words, zeroable)?;
                recover_scope(z3, terms, base_asserted, base_declared)?;
                match fallback {
                    None => {}
                    Some(Ok(values)) => return Ok(Some(Ok(values))),
                    Some(Err(())) => gave_up = true,
                }
            }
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
        Val::Words { len, words, .. } | Val::Slice { len, words, .. } => {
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

/// How many times a proof splits the cases that z3 gave up on, each time on one more word.
const SPLIT_ROUNDS: usize = 3;

/// The most cells that one case is split into.
const MOST_CELLS: usize = 1024;

/// What makes the program and plan of the spec with some cases split into cells.
pub(crate) type Relower<'a> = dyn Fn(&Cells) -> Result<(Program, Plan), String> + 'a;

/// [`prove`], and where z3 gives up on a case and on nothing else, the case split by a word that its
/// branches compare with literals, one cell for each literal and one for the rest, and its cells
/// proved, up to [`SPLIT_ROUNDS`] times. The cells of a case are all of its states by construction,
/// and a cover proves that they are. A cell proves nothing alone: the outcome proves a claim only
/// where every case and cell that is left proves it, and every cover holds.
pub(crate) fn prove_split(program: &Program, selected: &[String], plan: &Plan, spec: &str, overflows: bool, relower: Option<&Relower<'_>>) -> Result<Outcome, String> {
    let first = attempt(program, selected, plan, spec, overflows, &BTreeSet::new())?;
    let Some(relower) = relower else { return standing(program, selected, plan, spec, first) };
    let mut cells: Cells = Cells::new();
    for c in plan.cases.iter().filter(|c| !c.cell.is_empty()) {
        cells.entry(c.unit.clone()).or_default().push(c.cell.clone());
    }
    let mut levels: Vec<(Plan, Outcome)> = vec![(plan.clone(), first)];
    let mut split_on: Vec<String> = Vec::new();
    for _ in 0..SPLIT_ROUNDS {
        let (last_plan, last) = levels.last().expect("one level");
        if !only_gave_up(last) {
            break;
        }
        let mut fresh: Vec<(String, Vec<Cond>)> = Vec::new();
        for (process, words) in &last.gave_up {
            let Some(c) = last_plan.cases.iter().find(|c| c.process == *process) else { continue };
            let Some((word, values)) = words.iter().find(|(w, _)| !c.cell.iter().any(|d| d.word() == w)) else { continue };
            let unit = cells.entry(c.unit.clone()).or_insert_with(|| vec![Vec::new()]);
            let Some(at) = unit.iter().position(|cell| *cell == c.cell) else { continue };
            if unit.len() + values.len() > MOST_CELLS {
                continue;
            }
            unit.remove(at);
            let exact = c.symbolic_params.iter().any(|(p, dom)| p == word && dom.as_ref().is_some_and(|d| d.iter().all(|v| values.contains(v))));
            let children: Vec<Cond> = if exact {
                values.iter().map(|v| Cond::Is(word.clone(), *v)).collect()
            } else {
                values.iter().map(|v| Cond::Is(word.clone(), *v)).chain([Cond::Outside(word.clone(), values.clone())]).collect()
            };
            for cond in children {
                let cell: Vec<Cond> = c.cell.iter().cloned().chain([cond]).collect();
                unit.push(cell.clone());
                fresh.push((c.unit.clone(), cell));
            }
            split_on.push(format!("`{}` on {word} in {}", c.shown, crate::spec_proof::domain_text(values)));
        }
        if fresh.is_empty() {
            break;
        }
        let (relowered, mut next) = relower(&cells)?;
        next.retain_cases(|c| fresh.contains(&(c.unit.clone(), c.cell.clone())));
        next.covers.retain(|c| c.cells && cells.contains_key(&c.unit));
        let outcome = attempt(&relowered, selected, &next, spec, overflows, &BTreeSet::new())?;
        levels.push((next, outcome));
    }
    if levels.len() == 1 {
        return standing(program, selected, plan, spec, levels.pop().expect("one level").1);
    }
    let (relowered, whole) = relower(&cells)?;
    standing(&relowered, selected, &whole, spec, merged(levels, &cells, &split_on))
}

/// Whether z3 gave up on something in `o`, and that is all that keeps it from proving everything.
fn only_gave_up(o: &Outcome) -> bool {
    let fates = o.claims.iter().all(|c| matches!(c.3, Fate::Proved | Fate::Unknown(_)));
    let unknown = o.claims.iter().any(|c| matches!(c.3, Fate::Unknown(_))) || !o.unknown_panics.is_empty() || !o.unknown_overflows.is_empty();
    o.settled && fates && unknown && o.covers.is_empty() && o.panics.is_empty() && o.overflows.is_empty() && !o.gave_up.is_empty()
}

/// The outcome of the levels of a split proof together. A case or cell is left when the last cells
/// still hold it: a case that was split into cells is not, and only what is left counts. Anything
/// that failed at any level fails the whole, and so does a cover of any level.
fn merged(levels: Vec<(Plan, Outcome)>, cells: &Cells, split_on: &[String]) -> Outcome {
    let left = |plan: &Plan, shown: &str| {
        plan.cases.iter().find(|c| c.shown == shown).is_none_or(|c| cells.get(&c.unit).map_or(c.cell.is_empty(), |all| all.contains(&c.cell)))
    };
    let left_process = |plan: &Plan, process: &str| {
        plan.cases.iter().find(|c| c.process == process).is_none_or(|c| cells.get(&c.unit).map_or(c.cell.is_empty(), |all| all.contains(&c.cell)))
    };
    let mut claims: Vec<(String, u32, bool, Fate)> = levels[0].1.claims.iter().map(|(n, l, lemma, _)| (n.clone(), *l, *lemma, Fate::Proved)).collect();
    let mut out = Outcome { limits: Limits::default(), claims: Vec::new(), covers: Vec::new(), panics: Vec::new(), overflows: Vec::new(), unknown_panics: Vec::new(), unknown_overflows: Vec::new(), settled: true, notes: Vec::new(), gave_up: Vec::new(), largest_giveup: None };
    let mut names: std::collections::BTreeMap<&str, &str> = std::collections::BTreeMap::new();
    let mut still: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for (plan, o) in &levels {
        for c in &plan.cases {
            names.entry(c.unit.as_str()).or_insert(c.of.as_str());
        }
        for (p, _) in o.gave_up.iter().filter(|(p, _)| left_process(plan, p)) {
            still.extend(plan.cases.iter().filter(|c| c.process == *p).map(|c| c.unit.clone()));
        }
    }
    let names: Vec<(String, String)> = cells.keys().map(|u| (u.clone(), names.get(u.as_str()).map_or_else(|| u.clone(), |s| (*s).to_owned()))).collect();
    let mut split_broke_claim = false;
    for (k, (plan, o)) in levels.into_iter().enumerate() {
        for (g, (name, _, _, fate)) in o.claims.into_iter().enumerate() {
            let Some(claim) = claims.get_mut(g).filter(|c| c.0 == name) else {
                out.settled = false;
                continue;
            };
            if k > 0 && matches!(fate, Fate::Broken(..) | Fate::Initial(_) | Fate::Unsettled(_)) {
                split_broke_claim = true;
            }
            claim.3 = match (std::mem::replace(&mut claim.3, Fate::Proved), fate) {
                (Fate::Broken(mut a, ra), Fate::Broken(b, rb)) => {
                    a.extend(b.into_iter().take(64usize.saturating_sub(a.len())));
                    Fate::Broken(a, ra.or(rb))
                }
                (failed @ (Fate::Broken(..) | Fate::Initial(_) | Fate::Unsettled(_)), _) => failed,
                (_, failed @ (Fate::Broken(..) | Fate::Initial(_) | Fate::Unsettled(_))) => failed,
                (before, Fate::Unknown(steps)) => {
                    let mut all = if let Fate::Unknown(s) = before { s } else { Vec::new() };
                    all.extend(steps.into_iter().filter(|s| left(&plan, s)));
                    if all.is_empty() { Fate::Proved } else { Fate::Unknown(all) }
                }
                (before, Fate::Proved) => before,
            };
        }
        out.limits.join(o.limits);
        out.covers.extend(o.covers);
        out.panics.extend(o.panics);
        out.overflows.extend(o.overflows);
        out.unknown_panics.extend(o.unknown_panics.into_iter().filter(|s| left(&plan, s)));
        out.unknown_overflows.extend(o.unknown_overflows.into_iter().filter(|s| left(&plan, s)));
        out.gave_up.extend(o.gave_up.into_iter().filter(|(p, _)| left_process(&plan, p)));
        if let Some(cand) = o.largest_giveup {
            if left(&plan, &cand.0) && out.largest_giveup.as_ref().is_none_or(|x| cand.1 > x.1) {
                out.largest_giveup = Some(cand);
            }
        }
        out.settled &= o.settled;
        out.notes.extend(o.notes.into_iter().map(|n| if k == 0 { n } else { format!("split {k}: {n}") }));
    }
    // A claim that was unknown only in cases that were split is proved once no cell is unknown.
    // However, if a split level broke any claim, earlier levels proved other claims while assuming
    // it held on cases that were not re-checked in the split level, so those proofs cannot stand.
    if split_broke_claim {
        out.settled = false;
        for claim in &mut claims {
            if !matches!(claim.3, Fate::Broken(..) | Fate::Initial(_) | Fate::Unsettled(_)) {
                claim.3 = Fate::Unsettled("another claim failed in a split cell after earlier cases had assumed it".into());
            }
        }
    } else {
        for claim in &mut claims {
            if matches!(&claim.3, Fate::Unknown(s) if s.is_empty()) {
                claim.3 = Fate::Proved;
            }
        }
    }
    out.claims = claims;
    out.notes.push(format!("z3 gave up, so the cases were split: {}", split_on.join("; ")));
    for (unit, shown) in names {
        let all = &cells[&unit];
        let hint = crate::spec_proof::hint(all);
        if hint.is_empty() {
            continue;
        }
        if still.contains(&unit) {
            out.notes.push(format!("`{shown}` in {} cells, and z3 still gave up on some", all.len()));
        } else {
            out.notes.push(format!("`{shown}` in {} cells, none of which z3 gave up on: to split it so every time, give its action `split on {hint}`", all.len()));
        }
    }
    out
}
