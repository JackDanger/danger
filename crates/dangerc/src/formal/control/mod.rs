//! Induction over control flow: process positions, locals, parameters and process sets of any size.
//!
//! The scalar engine (`unbounded`) stays the fast path. What it cannot prove comes here, where the
//! model is a transition system ([`steps`]) and the solver certifies an inductive strengthening of
//! the claims ([`infer`]). A construct without an exact meaning is refused by line.

mod eval;
mod facts;
mod infer;
mod saved;
mod solver;
mod steps;
mod syntax;
mod term;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use danger_rt::claims;

use self::eval::Kind;
use self::infer::{Goal, Overflow, Plan, Source};
use self::saved::stuck::Stuck;
use self::saved::{command, Book, ByClaim, Fact, Seeds, MOST_FACTS};
use self::solver::{Halt, Meter, GUARD, SPENT};
use self::steps::Setup;
use self::term::Terms;
use super::{Arithmetic, Certificate, Engine, Finding, MemoryOrder, ParamScope};
use super::claims::Subject;
use crate::ast::{Program, SharedKind};
use crate::lexer::Token;

/// In the units of [`Meter`], for every attempt together.
const BUDGET: u64 = 1_000_000_000;
/// What the first attempt may spend, which settles a small model fast.
const GUESSING: u64 = 6_000_000;
/// What cutting the facts of a proof to a few may cost.
const REDUCING: u64 = 200_000_000;
/// What a search may spend to show that a proof also outlives an overflow.
const UPGRADE: u64 = 4_000_000;

/// The findings of `--prove`, given what the scalar engine found, and whether they come from here.
pub(super) fn settle(
    module: &str,
    path: &Path,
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
    let book = Book::load(path);
    let seeds = book.as_ref().and_then(|b| b.select(selected));
    let job = Job { path, seeds: seeds.as_ref(), ..Job::new(module, program, selected, BUDGET) };
    let (mut findings, settled) = settled(&job, scalar, lowered, failed, ordered);
    let problems = book.iter().flat_map(|b| &b.problems);
    findings.extend(problems.map(|(line, why)| {
        let file = saved::beside(path);
        Finding::warn(module, "saved-proof", None, format!("{}:{line}: skipped, {why}", file.display()))
    }));
    (findings, settled)
}

fn settled(job: &Job<'_>, scalar: Vec<Finding>, lowered: bool, failed: bool, ordered: bool) -> (Vec<Finding>, bool) {
    let (module, program) = (job.module, job.program);
    match prove(job) {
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

/// One request to prove the claims of a program.
struct Job<'j> {
    module: &'j str,
    path: &'j Path,
    program: &'j Program,
    selected: &'j [String],
    budget: u64,
    /// Facts to start from, and none for a program without a saved proof.
    seeds: Option<&'j Seeds>,
    /// Name a few facts that suffice, and look for them for at most this much work.
    reduce: Option<u64>,
    search: Effort,
}

impl<'j> Job<'j> {
    fn new(module: &'j str, program: &'j Program, selected: &'j [String], budget: u64) -> Self {
        Job { module, path: Path::new(""), program, selected, budget, seeds: None, reduce: None, search: Effort::Full }
    }
}

/// How far to look for facts when the given ones fall short.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Effort {
    None,
    /// The plainest facts only.
    Quick,
    Full,
}

/// What became of a fact that the proof started from.
#[derive(Clone)]
enum Fate {
    Proved,
    Failed { failure: Box<infer::Failure>, run: Option<saved::run::Run> },
    /// It says nothing about this program.
    Refused(String),
}

struct Report {
    findings: Vec<Finding>,
    proved: bool,
    /// A real run breaks a claim.
    broken: bool,
    /// The facts that prove each claim without a search.
    facts: Option<ByClaim>,
    held: Vec<String>,
    /// Each fact that the last attempt started from.
    fates: Vec<(Fact, Fate)>,
}

/// The facts of a proof, as the source writes them.
#[derive(Clone, Default)]
struct Found {
    /// A few that suffice.
    few: Option<ByClaim>,
    /// As many as a file may hold.
    all: Vec<Fact>,
}

struct Tried {
    missed: usize,
    /// A real run breaks a claim.
    broken: bool,
    /// More facts cannot prove every claim.
    over: bool,
    /// The claims that a real run breaks, which stay broken whatever else an attempt proves.
    refuted: BTreeMap<usize, infer::Failure>,
    overflows: bool,
    /// What the proof used beyond the given facts.
    helpers: Vec<facts::Fact>,
    findings: Vec<Finding>,
    facts: Found,
    /// Each fact that the last attempt started from.
    fates: Vec<(Fact, Fate)>,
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

/// The goals that the program itself states: its lemmas, invariants and transitions.
fn stated(program: &Program) -> Vec<Goal<'_>> {
    let mut goals = Vec::new();
    for (list, step) in [(&program.lemmas, false), (&program.invariants, false), (&program.transitions, true)] {
        for inv in list {
            goals.push(Goal { name: &inv.name, line: inv.expr.first().map_or(1, |t| t.line), expr: &inv.expr, step, helper: false });
        }
    }
    goals
}

/// The parts of a job that every attempt shares.
struct Attempts<'t, 'j> {
    job: &'t Job<'j>,
    goals: Vec<Goal<'j>>,
    offsets: Vec<String>,
    guard: Instant,
    left: u64,
    refuted: BTreeMap<usize, infer::Failure>,
}

impl Attempts<'_, '_> {
    fn once(&self, pinned: &[String], plan: &Plan, overflow: Overflow, seeds: Option<&Seeds>, meter: &Meter) -> Result<Tried, Halt> {
        let Job { program, selected, .. } = *self.job;
        let mut terms = Terms::default();
        let system = steps::build(&Setup { program, selected, pinned, offsets: &self.offsets }, &mut terms)?;
        let mut goals = self.goals.clone();
        let mut places = Vec::new();
        for fact in seeds.iter().flat_map(|s| &s.facts) {
            let goal = Goal { name: &fact.text, line: fact.line, expr: &fact.expr, step: false, helper: true };
            places.push(infer::meaning(&system, &mut terms, &goal).map(|()| {
                goals.push(goal);
                goals.len() - 1
            }));
        }
        let (mut outcome, mut terms) = infer::run(&system, terms, &goals, overflow, plan, &self.refuted, meter)?;
        for (g, failure) in outcome.failures.iter_mut().filter(|(g, f)| self.job.reduce.is_some() && f.real && **g < self.goals.len() && !self.refuted.contains_key(g)) {
            if let Some(run) = infer::contradicted(&system, &mut terms, &goals[*g]) {
                failure.example = Some(run.text());
                failure.values = run.values;
            }
        }
        let mut fates = Vec::new();
        for (fact, place) in seeds.iter().flat_map(|s| &s.facts).zip(places) {
            let fate = match place {
                Err(why) => Fate::Refused(why),
                Ok(g) => match outcome.failures.remove(&g) {
                    None => Fate::Proved,
                    Some(failure) => {
                        let run = if self.job.reduce.is_some() { infer::contradicted(&system, &mut terms, &goals[g]) } else { None };
                        Fate::Failed { failure: Box::new(failure), run }
                    }
                },
            };
            fates.push((fact.clone(), fate));
        }
        let given = fates.iter().filter(|(_, f)| matches!(f, Fate::Proved)).count();
        let known = if matches!(&plan.source, Source::Given(facts) if facts.is_empty()) { format!("{given} saved helper facts proved again") } else { format!("{} helper facts found{}", outcome.helpers.len() + given, if self.job.reduce.is_some() { "" } else { ", which `danger prove` can cut to a few and save" }) };
        let written = outcome.facts.take().unwrap_or_default();
        let read = |facts: &[String]| facts.iter().filter_map(|f| Fact::parse(f).ok()).take(MOST_FACTS).collect::<Vec<Fact>>();
        let facts = Found {
            few: written.few.map(|few| few.iter().map(|(g, facts)| (goals[*g].name.to_owned(), read(facts))).collect()),
            all: read(&written.all),
        };
        Ok(Tried {
            missed: outcome.failures.len(),
            broken: outcome.failures.values().any(|f| f.real),
            over: outcome.failures.values().all(|f| f.real || (f.example.is_some() && f.stuck.is_none())),
            refuted: outcome.failures.iter().filter(|(_, f)| f.real).map(|(g, f)| (*g, f.clone())).collect(),
            overflows: outcome.open.iter().any(|(_, kind)| *kind == Kind::Overflow),
            findings: report(self.job, &self.goals, &system, &outcome, overflow, &known),
            helpers: std::mem::take(&mut outcome.helpers),
            facts,
            fates,
        })
    }

    /// One attempt, and a second one that covers wrapping arithmetic if the first leaves an
    /// overflow open.
    fn attempt(&mut self, pinned: &[String], plan: &Plan, seeds: Option<&Seeds>, share: u64) -> Result<Tried, Halt> {
        let meter = Meter::new(share, self.guard);
        let tried = self.once(pinned, plan, Overflow::Excluded, seeds, &meter);
        self.left -= meter.spent();
        let tried = tried?;
        self.refuted.clone_from(&tried.refuted);
        if tried.missed == 0 && tried.overflows {
            let found = Source::Given(tried.helpers.clone());
            let mut sources = vec![(found, meter.spent())];
            if matches!(plan.source, Source::Search) {
                sources.push((Source::Search, UPGRADE));
            }
            for (source, share) in sources {
                let meter = Meter::new(self.left.min(share), self.guard);
                let wrapping = self.once(pinned, &Plan { source, explain: false, ..*plan }, Overflow::Wraps, seeds, &meter);
                self.left -= meter.spent();
                match wrapping {
                    Ok(wrapping) if wrapping.missed == 0 => return Ok(wrapping),
                    Err(Halt::Clock) => return Err(Halt::Clock),
                    _ => {}
                }
            }
        }
        Ok(tried)
    }

    /// What to make of saved facts after an edit: each names a statement of this program, and each
    /// part of a merged fact stands on its own.
    fn adapted(&self, seeds: &Seeds) -> Option<Seeds> {
        let Job { program, selected, .. } = *self.job;
        let system = steps::build(&Setup { program, selected, pinned: &[], offsets: &self.offsets }, &mut Terms::default()).ok()?;
        let places = system.world.procs.iter().map(|p| (p.name.clone(), p.places.iter().filter(|p| p.label.is_none()).map(|p| p.statement.clone()).collect()));
        let followed = seeds.follow(&places.collect());
        let split = followed.as_ref().unwrap_or(seeds).split();
        split.or(followed)
    }

    /// Checks the claims and `seeds` against each other, without a search.
    fn recheck(&mut self, seeds: &Seeds, pins: &[String], reduce: Option<u64>) -> Result<Option<(Tried, Vec<String>)>, Halt> {
        let held: Vec<String> = seeds.held.iter().filter(|h| self.job.program.params.iter().any(|p| p.name == **h)).cloned().collect();
        let contexts = if !held.is_empty() {
            vec![held]
        } else if pins.is_empty() {
            vec![Vec::new()]
        } else {
            vec![Vec::new(), pins.to_vec()]
        };
        let plan = Plan { source: Source::Given(Vec::new()), reduce, explain: true };
        let mut best: Option<(Tried, Vec<String>)> = None;
        for held in contexts {
            let share = self.left / 4;
            let tried = match self.attempt(&held, &plan, Some(seeds), share) {
                Ok(tried) => tried,
                Err(Halt::Clock) => return Err(Halt::Clock),
                Err(_) => continue,
            };
            let done = tried.missed == 0;
            let lost = |t: &Tried| (t.missed, t.fates.iter().filter(|(_, f)| !matches!(f, Fate::Proved)).count());
            if best.as_ref().is_none_or(|(b, _)| lost(&tried) < lost(b)) {
                best = Some((tried, held));
            }
            if done {
                break;
            }
        }
        Ok(best)
    }

    /// The proof that `facts` alone give, if they do.
    fn again(&mut self, facts: &[Fact], held: &[String], reduce: Option<u64>) -> Result<Option<Tried>, Halt> {
        let mut seeds = Seeds { held: held.iter().cloned().collect(), ..Seeds::default() };
        seeds.add(facts);
        self.left = self.job.budget;
        let found = self.recheck(&seeds, &[], reduce)?;
        Ok(found.filter(|(tried, _)| tried.missed == 0).map(|(tried, _)| tried))
    }

    /// What to save of a proof: the few facts of `found`, or more if those do not suffice as they
    /// are written. Whatever is returned was proved again from its text alone.
    fn kept(&mut self, found: &Found, held: &[String]) -> Result<Option<(ByClaim, Vec<Finding>)>, Halt> {
        let together = |facts: &ByClaim| -> Vec<Fact> { facts.values().flatten().cloned().collect() };
        if let Some(few) = &found.few {
            if let Some(tried) = self.again(&together(few), held, None)? {
                return Ok(Some((few.clone(), tried.findings)));
            }
        }
        let Some(whole) = self.again(&found.all, held, self.job.reduce)? else { return Ok(None) };
        let first = self.goals.first().map(|g| g.name.to_owned()).unwrap_or_default();
        for facts in whole.facts.few.into_iter().chain([ByClaim::from([(first, whole.facts.all)])]) {
            if let Some(tried) = self.again(&together(&facts), held, None)? {
                return Ok(Some((facts, tried.findings)));
            }
        }
        Ok(None)
    }
}

/// Says that a check had to do more than read the saved proof.
fn outdated(job: &Job<'_>, fates: &[(Fact, Fate)], more: &str) -> Option<Finding> {
    if job.reduce.is_some() || job.seeds.is_none() {
        return None;
    }
    let file = saved::beside(job.path);
    let hold = fates.iter().filter(|(_, f)| matches!(f, Fate::Proved)).count();
    let text = format!("{} is out of date: {hold} of its {} facts still hold{more}. Run `{}`", file.display(), fates.len(), command::again(job.path, job.selected));
    Some(Finding::warn(job.module, "saved-proof", None, text))
}

fn prove(job: &Job<'_>) -> Result<Report, Halt> {
    let guard = Instant::now() + GUARD;
    solver::Solver::probe(guard)?;
    let program = job.program;
    let tokens = sources(program);
    let Pins { params: pins, needed } = structural(program, &tokens);
    let offsets: Vec<String> = tokens
        .windows(2)
        .filter(|w| ["+", "-", "+=", "-="].iter().any(|op| w[0].is(op)) && program.params.iter().any(|p| w[1].is(&p.name)))
        .map(|w| w[1].text.clone())
        .collect();
    let mut all = Attempts { job, goals: stated(program), offsets, guard, left: job.budget, refuted: BTreeMap::new() };
    let mut saved = Vec::new();
    let mut fallback = None;
    let split = job.seeds.filter(|_| job.search != Effort::None).and_then(|s| all.adapted(s));
    if let Some(seeds) = job.seeds {
        for seeds in [Some(seeds), split.as_ref()].into_iter().flatten() {
            let Some((tried, held)) = all.recheck(seeds, &pins, job.reduce)? else { continue };
            let proved = tried.missed == 0;
            if proved || job.search == Effort::None {
                let mut report = Report { findings: tried.findings, proved, broken: tried.broken, facts: None, held, fates: tried.fates };
                if proved && job.reduce.is_some() {
                    report.facts = all.kept(&tried.facts, &report.held)?.map(|(facts, _)| facts);
                }
                if proved && !saved.is_empty() {
                    report.findings.extend(outdated(job, &saved, ""));
                }
                return Ok(report);
            }
            if saved.is_empty() {
                saved.clone_from(&tried.fates);
            }
            fallback = Some(tried);
        }
        if job.search == Effort::None {
            return Err(Halt::Failed("the given facts could not be checked against this program".into()));
        }
    }
    let seeds = split.as_ref().or(job.seeds);
    let no_pins: &[String] = &[];
    let plan = |source| Plan { source, reduce: job.reduce, explain: true };
    let mut attempts = vec![(no_pins, plan(Source::Plain))];
    if needed {
        attempts.push((&pins, plan(Source::Plain)));
    }
    if job.search == Effort::Full {
        attempts.push((no_pins, plan(Source::Search)));
        if !pins.is_empty() {
            attempts.push((&pins, plan(Source::Search)));
        }
    }
    let mut best: Option<(Tried, &[String])> = None;
    let mut refusals: Vec<String> = Vec::new();
    for (n, (pinned, plan)) in attempts.iter().enumerate() {
        let share = match plan.source {
            Source::Plain => all.left.min(GUESSING),
            _ if n + 1 == attempts.len() => all.left,
            _ => all.left / 2,
        };
        let tried = match all.attempt(pinned, plan, seeds, share) {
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
        let done = tried.missed == 0 || tried.over;
        if done || best.as_ref().is_none_or(|(least, _)| tried.missed < least.missed) {
            best = Some((tried, pinned));
        }
        if done {
            break;
        }
    }
    let Some((tried, pinned)) = best else {
        return match fallback {
            Some(tried) => Ok(Report { findings: tried.findings, proved: false, broken: false, facts: None, held: Vec::new(), fates: tried.fates }),
            None => Err(Halt::Failed(refusals.join("; "))),
        };
    };
    let mut report = Report {
        proved: tried.missed == 0,
        findings: tried.findings,
        broken: tried.broken,
        facts: None,
        held: pinned.to_vec(),
        fates: tried.fates,
    };
    if report.proved && job.reduce.is_some() {
        if let Some((facts, findings)) = all.kept(&tried.facts, pinned)? {
            report.findings = findings;
            report.facts = Some(facts);
        }
    }
    if report.proved {
        report.findings.extend(outdated(job, &saved, " and a search found the rest"));
    }
    Ok(report)
}

/// Runs `danger prove`.
pub(crate) fn prove_command(args: &[std::ffi::OsString]) -> Result<std::process::ExitCode, String> {
    command::run(args)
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
    let report = prove(&Job::new("test", program, &[], budget)).ok().filter(|r| r.proved)?;
    let proof = report.findings.iter().find_map(|f| f.certificate.as_ref())?;
    Some(proof.arithmetic == Arithmetic::Wraps)
}

/// What became of a proof that started from facts of unknown worth.
#[cfg(test)]
pub(super) struct Helped {
    pub proved: bool,
    pub wraps: bool,
    /// Whether each given fact was proved.
    pub facts: Vec<bool>,
    /// The facts that the proof would save.
    pub saved: Vec<String>,
}

/// Proves the claims of `program` from `facts`, and searches for more if `search` is set.
#[cfg(test)]
pub(super) fn helped(program: &Program, budget: u64, facts: &[String], search: bool) -> Option<Helped> {
    let mut seeds = Seeds::default();
    seeds.add(&facts.iter().map(|f| Fact::parse(f).unwrap()).collect::<Vec<_>>());
    let search = if search { Effort::Quick } else { Effort::None };
    let report = prove(&Job { seeds: Some(&seeds), search, reduce: Some(REDUCING), ..Job::new("test", program, &[], budget) }).ok()?;
    let wraps = report.findings.iter().find_map(|f| f.certificate.as_ref()).is_some_and(|c| c.arithmetic == Arithmetic::Wraps);
    let proved = |text: &String| report.fates.iter().any(|(f, fate)| f.text == *text && matches!(fate, Fate::Proved));
    Some(Helped {
        proved: report.proved,
        wraps,
        facts: facts.iter().map(|f| proved(&Fact::parse(f).unwrap().text)).collect(),
        saved: report.facts.iter().flat_map(|all| all.values().flatten()).map(|f| f.text.clone()).collect(),
    })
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
    job: &Job<'_>,
    goals: &[Goal<'_>],
    system: &steps::System<'_>,
    outcome: &infer::Outcome,
    overflow: Overflow,
    known: &str,
) -> Vec<Finding> {
    let Job { module, program, selected, path, .. } = *job;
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
                // Reads of a weakly ordered location return any value here, so such a run may not exist.
                let model = |name: &str| system.params.iter().find(|(n, _, _)| n == name).and_then(|(_, _, v)| *v);
                let other = if f.values.is_empty() { !system.params.is_empty() } else { f.values.iter().any(|(n, v)| model(n) != Some(*v)) };
                let elsewhere = f.real && other && system.world.weak.is_empty();
                let values: Vec<String> = f.values.iter().map(|(n, v)| format!("{n} = {v};")).collect();
                let next = match &f.stuck {
                    _ if elsewhere && values.is_empty() => {
                        "add a `model other { .. }` with the values that the params have below, and check again with --model other".to_owned()
                    }
                    _ if elsewhere => format!("add `model other {{ {} }}`, and check again with --model other for the run's trace", values.join(" ")),
                    _ if f.real => "a real run breaks it: fix the program or the claim".to_owned(),
                    None if f.example.is_some() => format!("use `seqcst` for {}, or claim only what holds whatever they read", system.world.weak.join(", ")),
                    Some(Stuck { excluded_by: Some(fact), .. }) => format!("if no run reaches that state, try the fact that excludes it, or a stronger one: {}", command::try_line(path, selected, fact)),
                    _ => format!("find a fact that rules the step out and try it: {}", command::try_line(path, selected, "FACT")),
                };
                let example = f.example.as_ref().map_or_else(String::new, |e| format!("\n{e}"));
                let finding = Finding::error(module, analysis, line, format!("{noun} `{}` is not proved: {}{example}\n    next: {next}", goal.name, f.reason));
                if analysis == "lemma" {
                    finding
                } else {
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
    out.push(Finding::info(module, "induction", None, format!("{orders}; {known}")));
    out
}
