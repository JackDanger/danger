//! Induction over control flow: process positions, locals, parameters and process sets of any size.
//!
//! The scalar engine (`unbounded`) stays the fast path. What it cannot prove comes here, where the
//! model is a transition system ([`steps`]) and the solver certifies an inductive strengthening of
//! the claims ([`infer`]). A construct without an exact meaning is refused by line.

mod apart;
mod beside;
pub(super) mod cases;
pub(crate) mod contracts;
pub(crate) mod elide;
mod cover;
mod eval;
mod facts;
mod infer;
mod mail;
pub(crate) mod mutate;
pub(crate) mod paths;
mod pure;
mod races;
mod response;
pub(super) mod saved;
mod sets;
mod shared;
mod sizes;
pub(crate) mod solver;
mod steps;
pub(crate) mod syntax;
pub(crate) use saved::searched;
pub(crate) use syntax::quoted;
mod term;
mod vals;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;

use danger_rt::claims;

use self::beside::{Answer, Answers};
use self::eval::Kind;
use self::infer::{Goal, Offers, Overflow, Plan, Say, Source};
use self::saved::{command, Book, ByClaim, Fact, Seeds, MOST_FACTS};
use self::solver::{Halt, Meter, SPENT};
pub use self::solver::once::remember as remember_answers;
pub(crate) use self::solver::recent;
use self::steps::Setup;
use self::term::Terms;
use super::{Arithmetic, Certificate, Engine, Finding, MemoryOrder, ParamScope};
use super::claims::Subject;
use crate::ast::{Program, SharedKind};
use crate::lexer::Token;

/// In the units of [`Meter`], for every attempt together.
const BUDGET: u64 = 1_000_000_000;
/// What the first attempt may spend, which settles a small model fast. It never takes more than a
/// twelfth of what is left, so that the attempts after it can still search.
const GUESSING: u64 = 16_000_000;
/// What an attempt may spend that leaves the sizes of the process sets free in a program with mailboxes.
const UNHELD: u64 = 100_000_000;
/// What a proof from the declared lemmas alone may cost, which `danger audit` tries without each.
const ABLATING: u64 = 24_000_000;
/// What cutting the facts of a proof to a few may cost.
const REDUCING: u64 = 200_000_000;
/// What a search for a fact to suggest may cost, and what trying one may.
const OFFERING: u64 = 40_000_000;
const TRYING: u64 = 8_000_000;
/// The claims tried at a time when each is tried by itself.
const ABREAST: usize = 4;
/// How many suggestions `danger prove` follows by itself, and what that may cost.
const TURNS: usize = 10;
const FOLLOWING: u64 = 60_000_000;
/// What one attempt with the facts that small runs show may cost.
const MEASURING: u64 = 20_000_000;
/// What cutting them to a few may cost: there are more of them than from a search.
const CUTTING: u64 = 8_000_000;
/// The places at which processes are counted for facts that small runs show.
const COUNTED: usize = 24;
/// The suggested facts that are tried before one is printed.
const OFFERS: usize = 6;
/// The facts on one command line after which nothing more is suggested. Each step adds one, so an
/// agent that only follows suggestions comes to an end.
const MOST_TRIES: usize = 6;
/// What a search may spend to show that a proof also outlives an overflow.
const UPGRADE: u64 = 4_000_000;

/// Keeps the facts of this run beside those of the program, under the name of its spec.
pub(crate) fn proves_spec(name: String) {
    let _ = saved::SPEC.set(name);
}

/// The findings of `--prove`, given what the scalar engine found, and whether they come from here.
///
/// A program with accesses weaker than `seqcst` is read as it stands first. What that leaves open is
/// tried with its words in one order, if no two such accesses race. What the saved proof says is open was
/// tried so when it was written, and is not again.
pub(super) fn settle(module: &str, path: &Path, program: &Program, selected: &[String], scalar: Vec<Finding>, lowered: bool, spec: bool) -> (Vec<Finding>, bool) {
    let known = Book::load(path).and_then(|b| b.select(selected));
    let saved = races::saved(known.as_ref());
    let copied = |copy: Program| {
        let (mut findings, by_control) = settle_as(module, path, &copy, selected, Vec::new(), true, spec);
        races::within(&copy, &mut findings);
        races::explained(&mut findings);
        (findings, by_control)
    };
    if let Some(copy) = saved.then(|| races::in_order(program, selected)).flatten() {
        return copied(copy);
    }
    let mut copy = None;
    if races::read(program, selected) {
        let better = races::calm(program, selected).ok().map(copied);
        let whole = |f: &[Finding]| {
            let names = races::proved(f).into_iter().map(|(_, name)| name).collect::<BTreeSet<_>>();
            program.invariants.iter().chain(&program.transitions).map(|c| c.name.as_str()).chain(program.properties.iter().map(|p| p.name.as_str())).all(|name| names.contains(name))
        };
        match better {
            Some(better) if whole(&better.0) => return better,
            better => copy = Some(better),
        }
    }
    let found = settle_as(module, path, program, selected, scalar, lowered, spec);
    let all_props = program.properties.iter().all(|p| found.0.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == p.name)));
    let tried = |claim: &str| known.as_ref().is_some_and(|k| k.open.get(claim).is_some_and(Vec::is_empty));
    if all_props && found.0.iter().all(|f| f.subject.as_ref().is_none_or(|s| tried(&s.id)) && f.severity != super::Severity::Error) {
        return found;
    }
    match copy.unwrap_or_else(|| races::calm(program, selected).ok().map(copied)) {
        Some(better) if races::proved(&better.0).len() > races::proved(&found.0).len() => better,
        _ => found,
    }
}

fn settle_as(
    module: &str,
    path: &Path,
    program: &Program,
    selected: &[String],
    scalar: Vec<Finding>,
    lowered: bool,
    spec: bool,
) -> (Vec<Finding>, bool) {
    let contract_report = contracts::verify_at(module, path, program, selected);
    if !contract_report.findings.is_empty()
        && program.procs.is_empty()
        && program.invariants.is_empty()
        && program.transitions.is_empty()
    {
        return (contract_report.findings, true);
    }
    contracts::with_proved(&contract_report.proved, || {
        let follows = super::claims::follows_steps(program);
        let scalar = if program.invariants.is_empty() || !follows { Vec::new() } else { scalar };
        let failed = scalar.iter().any(|f| f.severity == super::Severity::Error);
        let ordered = follows && !relates_weak(&steps::selected(program, selected), lowered);
        let book = Book::load(path);
        book.iter().for_each(|b| saved::trail::follow(&b.trail));
        let seeds = book.as_ref().and_then(|b| b.select(selected));
        let job = Job { path, seeds: seeds.as_ref(), spec, ..Job::new(module, program, selected, solver::scale(BUDGET)) };
        let declared = spec
            || program.in_order
            || !program.transitions.is_empty()
            || (!program.invariants.is_empty() && (failed || !ordered || !contract_report.proved.is_empty()));
        let mut all = match Attempts::new(&job) {
            Ok(all) => all,
            Err(halt) => {
                let beside = beside::every(module, program, selected, &Answers::default(), &halt);
                let (mut findings, by_control) = if declared { settled(&job, Err(halt), scalar, lowered, failed, ordered) } else { (scalar, false) };
                findings.extend(beside);
                findings.extend(contract_report.findings);
                return (findings, by_control);
            }
        };
        let (mut findings, by_control) = if declared {
            let report = search(&mut all);
            settled(&job, report, scalar, lowered, failed, ordered)
        } else {
            (scalar, false)
        };
        let found = all.helpers.clone();
        let outright = all.outright.clone();
        let ((more, _), (told, _)) = both(|| beside::settle(&mut all, job.seeds), || response::settle(&job, &findings, &found, &outright));
        join(program, &mut findings, more);
        findings.extend(told);
        let problems = book.iter().flat_map(|b| &b.problems);
        findings.extend(problems.map(|(line, why)| {
            let file = saved::beside(path);
            Finding::warn(module, "saved-proof", None, format!("{}:{line}: skipped, {why}", file.display()))
        }));
        findings.extend(contract_report.findings);
        (findings, by_control)
    })
}

/// Says of an attempt which params it holds.
fn which_held(pinned: &[String]) -> String {
    if pinned.is_empty() { String::new() } else { format!(" with {} held", pinned.join(" and ")) }
}

/// Runs both at once, on what this thread holds to be proved.
fn both<A, B: Send>(here: impl FnOnce() -> A, there: impl FnOnce() -> B + Send) -> (A, B) {
    let proved = contracts::proved();
    #[cfg(test)]
    let is_blind = is_blind();
    std::thread::scope(|scope| {
        let there = scope.spawn(move || {
            #[cfg(test)]
            let _blind = blind(is_blind);
            contracts::with_proved(&proved, there)
        });
        let here = here();
        (here, there.join().unwrap_or_else(|why| std::panic::resume_unwind(why)))
    })
}

/// What `now` does with `all`, while `ahead` asks what is likely to come next, until that is done. Only the answers of
/// the solver and the outcomes of whole attempts stay of the latter, so whoever does ask has them at once, and nothing
/// else depends on it.
fn meanwhile<'t, 'j, O>(all: &mut Attempts<'t, 'j>, now: impl FnOnce(&mut Attempts<'t, 'j>) -> O, ahead: impl FnOnce(Attempts<'t, 'j>) + Send) -> O {
    unless(all, now, |_| false, ahead)
}

/// The same, but `ahead` goes on to its end if what `now` found says that it `comes` next.
fn unless<'t, 'j, O>(all: &mut Attempts<'t, 'j>, now: impl FnOnce(&mut Attempts<'t, 'j>) -> O, comes: impl FnOnce(&O) -> bool, ahead: impl FnOnce(Attempts<'t, 'j>) + Send) -> O {
    if !solver::Tiring::is_kept_for_later() {
        return now(all);
    }
    let (guard, unwanted) = all.guard.mute().unless();
    let own = Attempts { guard, ..all.clone() };
    let now = || {
        let out = now(all);
        if !comes(&out) {
            unwanted.raise();
        }
        out
    };
    both(now, || ahead(own)).0
}

/// What `each` says of all of `jobs`, one thread for each.
fn side_by_side<J: Sync, O: Send>(jobs: &[J], each: impl Fn(&J) -> O + Sync) -> Vec<O> {
    let proved = contracts::proved();
    #[cfg(test)]
    let is_blind = is_blind();
    std::thread::scope(|scope| {
        let (each, proved) = (&each, &proved);
        let run = |job| {
            scope.spawn(move || {
                #[cfg(test)]
                let _blind = blind(is_blind);
                contracts::with_proved(proved, || each(job))
            })
        };
        let all: Vec<_> = jobs.iter().map(run).collect();
        all.into_iter().map(|t| t.join().unwrap_or_else(|why| std::panic::resume_unwind(why))).collect()
    })
}

/// Whether the proof covers every run of the program.
fn whole(c: &Certificate) -> bool {
    let free = c.params.iter().all(|(_, s)| *s == ParamScope::Every) && c.assumptions.is_empty() && c.bounds.is_empty();
    free && c.arithmetic == Arithmetic::Wraps && c.outlives_panics && c.given.is_empty()
}

/// Adds what `more` proves beyond `known`. A proof up to an overflow or a panic covers every run
/// once no run has one, and a proof that covers every run replaces one that does not.
fn join(program: &Program, known: &mut Vec<Finding>, more: Vec<Finding>) {
    let never = |kind| more.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.kind == kind && whole(c));
    let (overflows, panics) = (!never(claims::Kind::Overflow), !never(claims::Kind::Panic));
    for found in std::mem::take(known).into_iter().chain(more) {
        let mut found = found;
        if let Some(new) = &mut found.certificate {
            let before = (new.arithmetic, new.outlives_panics);
            if !overflows {
                new.arithmetic = Arithmetic::Wraps;
            }
            new.outlives_panics |= !panics;
            if before != (Arithmetic::Wraps, true) && (new.arithmetic, new.outlives_panics) == (Arithmetic::Wraps, true) {
                found.message = format!("`{}`: {}", new.invariant, super::claims::covers(new, program));
            }
            let about = |c: &Certificate| (c.kind, &c.invariant) == (new.kind, &new.invariant);
            let same = |c: &Certificate| {
                (&c.params, &c.assumptions, &c.bounds, c.arithmetic, c.outlives_panics) == (&new.params, &new.assumptions, &new.bounds, new.arithmetic, new.outlives_panics)
            };
            if known.iter().filter_map(|f| f.certificate.as_ref()).any(|c| about(c) && (same(c) || whole(c))) {
                continue;
            }
            if whole(new) {
                known.retain(|f| f.certificate.as_ref().is_none_or(|c| !about(c)));
            }
        }
        known.push(found);
    }
}

fn settled(job: &Job<'_>, report: Result<Report, Halt>, scalar: Vec<Finding>, lowered: bool, failed: bool, ordered: bool) -> (Vec<Finding>, bool) {
    let (module, program) = (job.module, job.program);
    match report {
        Ok(report) if report.proved || program.in_order => (report.findings, report.proved),
        Ok(report) if failed && (!lowered || report.broken) || !ordered => (report.findings, false),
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
#[derive(Clone)]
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
    /// The given facts are only worth having if every one of them holds.
    every: bool,
    /// What one search may spend.
    most: u64,
    /// The named parameter set, for the commands that a report prints.
    model: Option<&'j str>,
    /// Proving a lowered spec, where lemmas are also certified as claims.
    spec: bool,
    /// The spec has a constant parameter domain wider than the explicit checker can list.
    wide_spec: bool,
    /// What the attempts of a search came to, for whoever makes the same ones again.
    shared: Option<&'static shared::Shared>,
    /// When its attempts end, if somebody else says so.
    guard: Option<solver::Guard>,
    /// Some declared claim is not proved: a promise is tried in its cheapest turns only, so that what
    /// it comes to is said without the search that a proved program is worth.
    spare: bool,
}

impl<'j> Job<'j> {
    fn new(module: &'j str, program: &'j Program, selected: &'j [String], budget: u64) -> Self {
        Job { module, path: Path::new(""), program, selected, budget, seeds: None, reduce: None, search: Effort::Full, every: false, most: budget, model: None, spec: false, wide_spec: false, shared: None, guard: None, spare: false }
    }

    /// What a file says that holds `facts` for the declared claims, and for the others what it says now.
    fn saying(&self, facts: &ByClaim, held: &[String]) -> Seeds {
        let mut seeds = Seeds {
            held: held.iter().cloned().collect(),
            beside: self.seeds.map(|s| s.beside.clone()).unwrap_or_default(),
            open: self.seeds.map(|s| s.open.clone()).unwrap_or_default(),
            ..Seeds::default()
        };
        facts.values().for_each(|f| seeds.add(f));
        seeds
    }
}

/// How far to look for facts when the given ones fall short.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Effort {
    None,
    /// The plainest facts only.
    Quick,
    /// Those that the failing steps ask for, too.
    Full,
}

/// A fact that rules out the step at which a proof is stuck.
#[derive(Clone)]
struct Offer {
    fact: String,
    /// It is proved, but does not suffice. Otherwise only the runs tried speak for it.
    holds: bool,
}

/// What became of a fact that the proof started from.
#[derive(Clone)]
enum Fate {
    /// In the runs that [`scope`] names.
    Proved { scope: String },
    Failed { failure: Box<infer::Failure>, run: Option<saved::run::Run> },
    /// It says nothing about this program.
    Refused(String),
}

/// What a stuck proof comes to once a few suggestions are tried.
enum Turn {
    Nothing,
    Suggests(Offer),
    /// A suggestion completes the proof.
    Proves(Box<Tried>),
    /// A run reaches this state, which contradicts the given fact with this number.
    Refutes(usize, String, Vec<(String, u64)>),
}

#[derive(Default)]
struct Report {
    findings: Vec<Finding>,
    proved: bool,
    /// A real run breaks a claim.
    broken: bool,
    /// The facts that prove each claim without a search.
    facts: Option<ByClaim>,
    /// Why the proof has no such facts.
    unsaved: Option<String>,
    held: Vec<String>,
    /// What each claim holds of these, where claims were proved apart.
    holds: BTreeMap<String, Vec<String>>,
    /// The lemmas that hold only up to an overflow.
    until: BTreeSet<String>,
    /// The claims that every program makes needed facts beyond those given, or not all of those.
    more: bool,
    /// The built-in claims that a file says are open.
    open: saved::Open,
    /// Wordings of the facts to save that did not prove the claims again.
    refused: Vec<BTreeSet<String>>,
    /// Each fact that the last attempt started from.
    fates: Vec<(Fact, Fate)>,
    offer: Option<Offer>,
    /// The one command to run next, if a proof is stuck.
    next: Option<String>,
}

/// The facts of a proof, as the source writes them.
#[derive(Clone, Default)]
struct Found {
    /// A few that suffice.
    few: Option<ByClaim>,
    /// A few that rule out each panic and overflow that the proof does.
    sites: Vec<Fact>,
    /// As many as a file may hold.
    all: Vec<Fact>,
    /// Those that all claims need together, as the search found them.
    chosen: Vec<facts::Fact>,
    /// A claim that needs a fact which the source cannot state, and what that fact is about.
    unsaid: Option<(String, String)>,
    /// What each held param was held at.
    held: Vec<(String, u64)>,
}

/// What an attempt gave, and the params that it held at the model's values.
type Best<'p> = Option<(Tried, &'p [String])>;

#[derive(Clone)]
#[cfg_attr(test, derive(Default))]
struct Tried {
    missed: usize,
    /// A real run breaks a claim.
    broken: bool,
    /// More facts cannot prove every claim.
    over: bool,
    /// The claims that a real run breaks, which stay broken whatever else an attempt proves.
    refuted: BTreeMap<usize, infer::Failure>,
    /// Every goal that failed, the given facts after the claims.
    failed: BTreeMap<usize, infer::Failure>,
    overflows: bool,
    /// Every claim is proved, up to the first panic, and up to the first overflow too if this says so.
    until: Option<bool>,
    /// What the proof used beyond the given facts.
    helpers: Vec<facts::Fact>,
    findings: Vec<Finding>,
    facts: Found,
    /// Each fact that the last attempt started from.
    fates: Vec<(Fact, Fate)>,
    /// The model has a constraint on its params.
    limited: bool,
    answers: Vec<Answer>,
}

impl Tried {
    fn proves(&self, goal: usize) -> bool {
        self.findings[goal].severity == super::Severity::Pass
    }

    /// Keeps the facts of the proof `alone` too.
    fn adopt(&mut self, alone: Tried, few: &mut ByClaim) {
        for (claim, facts) in alone.facts.few.into_iter().flatten() {
            let of = few.entry(claim).or_default();
            let new: Vec<Fact> = facts.into_iter().filter(|f| !of.iter().any(|o| o.text == f.text)).collect();
            of.extend(new);
        }
        let new: Vec<Fact> = alone.facts.all.into_iter().filter(|f| !self.facts.all.iter().any(|o| o.text == f.text)).collect();
        self.facts.all.extend(new);
        self.facts.chosen.extend(alone.facts.chosen);
        self.facts.held = alone.facts.held;
        self.helpers.extend(alone.helpers);
    }
}

fn every_token(program: &Program, visit: &mut dyn FnMut(&[Token])) {
    for item in &program.rust_items {
        visit(&item.body);
        if let Some(src) = &item.module_source {
            if let Ok(tokens) = crate::lexer::lex(src) {
                visit(&tokens);
            }
        }
    }
    for s in &program.shared {
        visit(&s.init);
        match &s.kind {
            SharedKind::AtomicArray { len, .. } => visit(len),
            SharedKind::Mutex { inner, len } => {
                visit(inner);
                if let Some(len) = len {
                    visit(len);
                }
            }
            SharedKind::Atomic { .. } => {}
        }
    }
    for a in &program.auxes {
        visit(&a.init);
        visit(&a.ty);
    }
    for m in &program.monitors {
        for v in &m.vars {
            visit(&v.ty);
            visit(&v.init);
        }
        for state in &m.states {
            for h in &state.handlers {
                visit(&h.pattern);
                if let Some(guard) = &h.guard {
                    visit(guard);
                }
                visit(&h.body);
            }
        }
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

/// What a proof covers. It says nothing of what comes after a panic, and an attempt at the built-in claims
/// that may use it says no more.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Outright {
    /// It covers each run only up to the first overflow, so only an attempt that does the same may use it.
    until: bool,
    /// The params that it held at the model's values.
    held: Vec<String>,
    /// It took messages to keep their order.
    ordered: bool,
    /// The facts that it proved beside the claims.
    facts: BTreeSet<String>,
}

impl Outright {
    fn says_all_of(&self, other: &Outright) -> bool {
        let Outright { until, held, ordered, facts } = other;
        self.ordered == *ordered && (*until || !self.until) && self.held.iter().all(|h| held.contains(h)) && facts.is_subset(&self.facts)
    }
}

#[derive(Clone)]
struct Pins {
    params: Vec<String>,
    /// Params that make the arithmetic nonlinear or an array's length unknown.
    structural: BTreeSet<String>,
    /// Some of them make the arithmetic nonlinear or an array's length unknown, so an attempt that
    /// leaves them free rarely ends.
    needed: bool,
}

/// Collects tokens appearing as array lengths (`[T; LEN]`) inside `tokens`.
fn bracket_lengths(tokens: &[Token], out: &mut Vec<Token>) {
    let mut i = 0;
    while i < tokens.len() {
        if tokens[i].is("[") {
            let mut depth = 0i32;
            let mut semi = None;
            let mut j = i;
            while j < tokens.len() {
                if tokens[j].is("[") {
                    depth += 1;
                } else if tokens[j].is("]") {
                    depth -= 1;
                    if depth == 0 {
                        if let Some(s) = semi {
                            out.extend_from_slice(&tokens[s + 1..j]);
                        }
                        break;
                    }
                } else if depth == 1 && tokens[j].is(";") {
                    semi = Some(j);
                }
                j += 1;
            }
        }
        i += 1;
    }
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
        match &s.kind {
            SharedKind::AtomicArray { len, .. } => lengths.extend_from_slice(len),
            SharedKind::Mutex { inner, len } => {
                lengths.extend_from_slice(inner);
                if let Some(len) = len {
                    lengths.extend_from_slice(len);
                }
            }
            SharedKind::Atomic { .. } => {}
        }
    }
    for a in &program.auxes {
        lengths.extend_from_slice(&a.ty);
    }
    for m in &program.monitors {
        for v in &m.vars {
            lengths.extend_from_slice(&v.ty);
        }
    }
    for item in &program.rust_items {
        bracket_lengths(&item.body, &mut lengths);
        if let Some(src) = &item.module_source {
            if let Ok(mod_tokens) = crate::lexer::lex(src) {
                bracket_lengths(&mod_tokens, &mut lengths);
            }
        }
    }
    if program.procs.iter().any(|p| p.mailbox.is_some()) {
        let bounds = program.procs.iter().filter_map(|p| p.index.as_ref()).flat_map(|(_, lo, hi)| lo.iter().chain(hi));
        lengths.extend(bounds.cloned());
    }
    out.extend(lengths.iter().filter(|t| named(t)).map(|t| t.text.clone()));
    let structural = out.clone();
    let needed = !out.is_empty();
    out.extend(ranges);
    Pins { params: out.into_iter().collect(), structural, needed }
}

fn is_counting(expr: &[Token]) -> bool {
    expr.iter().any(|t| t.is("count"))
}

/// The goals that the program itself states: its lemmas, invariants and transitions.
fn stated(program: &Program) -> Vec<Goal<'_>> {
    let mut goals = Vec::new();
    for (list, step) in [(&program.lemmas, false), (&program.invariants, false), (&program.transitions, true)] {
        for inv in list {
            let lemma = std::ptr::eq(list, &program.lemmas);
            goals.push(Goal { name: &inv.name, line: inv.expr.first().map_or(1, |t| t.line), expr: &inv.expr, step, lemma, helper: false, given: false, by: inv.by.as_deref(), pre_all: inv.pre == crate::ast::PreScope::All });
        }
    }
    goals
}

/// The parts of a job that every attempt shares.
#[derive(Clone)]
struct Attempts<'t, 'j> {
    job: &'t Job<'j>,
    /// Those that take an induction.
    goals: Vec<Goal<'j>>,
    /// The claims that read only params, and what became of each.
    decided: Arc<Vec<pure::Decided<'j>>>,
    offsets: Vec<String>,
    guard: solver::Guard,
    left: u64,
    pins: Pins,
    refuted: BTreeMap<usize, infer::Failure>,
    /// What proved the declared claims, beyond the given facts.
    helpers: Vec<facts::Fact>,
    /// The most that an attempt took that proved them.
    needed: u64,
    /// What the claims that every program makes need beyond the plain guesses, as the source writes it.
    deeper: ByClaim,
    /// The built-in claims that no attempt proves, where the facts of a file give all that the search did.
    unproved: saved::Open,
    /// Such a fact that was given holds in no attempt.
    lost: bool,
    /// Wordings of the facts that did not prove the claims again.
    refused: Vec<BTreeSet<String>>,
    outright: Vec<Outright>,
    /// Facts that an attempt may take for granted, since one of `outright` covers it.
    sure: BTreeSet<String>,
    /// Leave out the model's constraints on its params.
    unlimited: bool,
    /// Counts of the processes at each place, for facts that a claim does not lead to.
    counts: Vec<crate::ast::Tokens>,
    /// The promise whose steps are counted.
    promise: Option<response::Promise>,
    /// Keep the order of messages from one sender.
    ordered: bool,
    /// What an outline at every size may spend, if one with sizes held proved every claim before its turn came.
    waiting: Option<(u64, Option<Vec<facts::Fact>>)>,
    /// Whether an attempt at every claim ran out of work.
    tired: bool,
    /// Whether the claims that every program makes are asked for too.
    entire: bool,
    /// An attempt that proved the declared claims together with those, and the params that it holds.
    whole: Option<Arc<(Vec<String>, Tried)>>,
}

impl<'t, 'j> Attempts<'t, 'j> {
    fn new(job: &'t Job<'j>) -> Result<Self, Halt> {
        let guard = Instant::now() + solver::hang_guard();
        // The proof reports the pinned solver before the first query, not a
        // mismatched answer from one it found along the way.
        crate::formal::z3::prepare().map_err(Halt::Failed)?;
        solver::Solver::probe(guard)?;
        let program = job.program;
        let tokens = sources(program);
        let offsets: Vec<String> = tokens
            .windows(2)
            .filter(|w| ["+", "-", "+=", "-="].iter().any(|op| w[0].is(op)) && program.params.iter().any(|p| w[1].is(&p.name)))
            .map(|w| w[1].text.clone())
            .collect();
        let pins = structural(program, &tokens);
        let mut goals = stated(program);
        // Lemmas that an earlier run of this very file proved, which this run assumes of every
        // state, and the claims that `--only` leaves out of the proof, which it assumes at both
        // endpoints of every step (F6.10: it limits what is reported, not what is assumed).
        let mut given = saved::ASSUMED.get().cloned().unwrap_or_default();
        given.extend(saved::ONLY_GIVEN.get().cloned().unwrap_or_default());
        goals.iter_mut().for_each(|g| g.given = given.iter().any(|n| n == g.name));
        let decided = pure::decide(job, &goals, &offsets, guard)?;
        let mut place = 0;
        goals.retain(|_| {
            place += 1;
            !decided.iter().any(|d| d.place + 1 == place)
        });
        Ok(Attempts { job, goals, decided: Arc::new(decided), offsets, guard: job.guard.unwrap_or_else(|| if job.reduce.is_some() { solver::Guard::from(guard).brisk() } else { guard.into() }), left: job.budget, pins, refuted: BTreeMap::new(), helpers: Vec::new(), needed: 0, deeper: ByClaim::new(), unproved: BTreeMap::new(), lost: false, refused: Vec::new(), outright: Vec::new(), sure: BTreeSet::new(), unlimited: false, counts: Vec::new(), promise: None, ordered: false, waiting: None, tired: false, entire: false, whole: None })
    }

    /// The same for some of the goals of `all`.
    fn with(job: &'t Job<'j>, goals: Vec<Goal<'j>>, all: &Attempts<'_, '_>) -> Self {
        Attempts { job, goals, decided: Arc::default(), offsets: all.offsets.clone(), guard: all.guard, left: job.budget, pins: all.pins.clone(), refuted: BTreeMap::new(), helpers: Vec::new(), needed: 0, deeper: ByClaim::new(), unproved: BTreeMap::new(), lost: false, refused: Vec::new(), outright: Vec::new(), sure: BTreeSet::new(), unlimited: false, counts: Vec::new(), promise: None, ordered: false, waiting: None, tired: false, entire: false, whole: None }
    }

    /// What these become once the facts of a file prove the claims as the file says, which a check expects.
    fn foreseen(&self) -> Option<Self> {
        let seeds = self.job.seeds.filter(|_| self.job.reduce.is_none() && self.job.search == Effort::None && !self.goals.is_empty())?;
        let goals = self.goals.clone();
        let until = goals.iter().any(|g| seeds.until(g.name));
        let held = seeds.held.iter().filter(|h| self.job.program.params.iter().any(|p| p.name == **h)).cloned().collect();
        let facts = seeds.facts.iter().map(|f| f.text.clone()).collect();
        let outright = vec![Outright { until, held, ordered: false, facts }];
        Some(Attempts { decided: self.decided.clone(), outright, ..Attempts::with(self.job, goals, self) })
    }

    /// The same, with these goals and with the steps of `promise` counted.
    fn promised(&self, goals: Vec<Goal<'j>>, promise: &response::Promise) -> Attempts<'t, 'j> {
        let (counts, promise) = (self.counts.clone(), Some(promise.clone()));
        Attempts { goals, decided: self.decided.clone(), offsets: self.offsets.clone(), pins: self.pins.clone(), refuted: BTreeMap::new(), helpers: self.helpers.clone(), deeper: ByClaim::new(), unproved: BTreeMap::new(), lost: false, refused: Vec::new(), outright: Vec::new(), sure: BTreeSet::new(), counts, promise, whole: None, waiting: None, ..*self }
    }

    /// What the claims and `seeds` say.
    fn asked<'e>(&'e self, seeds: Option<&'e Seeds>) -> Vec<&'e [Token]>
    where
        'j: 'e,
    {
        let facts = seeds.into_iter().flat_map(|s| &s.facts).map(|f| f.expr.as_slice());
        self.goals.iter().map(|g| g.expr.as_slice()).chain(facts).chain(self.counts.iter().map(Vec::as_slice)).collect()
    }

    /// One attempt. That it spends all of its work is kept, since it would again: such an attempt
    /// proves nothing and says nothing else, so whoever repeats it only loses the time.
    fn once(&self, pinned: &[String], plan: &Plan, overflow: Overflow, seeds: Option<&Seeds>, meter: &Meter) -> Result<Tried, Halt> {
        let (left, limit) = (meter.left(), meter.limit());
        let key = solver::Tiring::of(|| self.worded(pinned, plan, overflow, seeds, left));
        if key.as_ref().is_some_and(solver::Tiring::is_known) {
            meter.exhaust()?;
        }
        let shared = self.job.shared.zip(key.as_ref().and_then(solver::Tiring::name));
        let duty = match shared.map(|(shared, name)| shared.attempts.take(name, meter)).transpose()? {
            Some(shared::Turn::Known(ended)) if !(ended.partly_noted && meter.notes_whole()) => {
                meter.charge(ended.spent)?;
                ended.notes.iter().cloned().for_each(|note| meter.note(note));
                meter.settle(true);
                if solver::tracing() {
                    eprintln!("danger prove: attempt {}{}, overflow {overflow:?}: as before", plan.source.name(), which_held(pinned));
                }
                return Ok(ended.tried.clone());
            }
            Some(shared::Turn::Ours(duty)) => {
                // Whoever was at it may have found out meanwhile.
                if key.as_ref().is_some_and(solver::Tiring::is_known) {
                    meter.exhaust()?;
                }
                Some(duty)
            }
            _ => None,
        };
        let proof = self.job.shared.filter(|_| solver::Tiring::is_kept_for_later() && matches!(plan.source, Source::Given(_))).map(|shared| (shared, self.proof(pinned, plan, overflow, seeds)));
        if let Some(ended) = proof.as_ref().filter(|_| plan.reduce.is_none() && self.job.reduce.is_none()).and_then(|(shared, name)| shared.proofs.lock().unwrap().get(name).cloned()) {
            meter.charge(ended.spent)?;
            ended.notes.iter().cloned().for_each(|note| meter.note(note));
            meter.settle(true);
            if solver::tracing() {
                eprintln!("danger prove: attempt {}{}, overflow {overflow:?}: proved before", plan.source.name(), which_held(pinned));
            }
            return Ok(ended.tried.clone());
        }
        let vain = proof.as_ref().filter(|_| plan.reduce.is_none()).map(|(shared, name)| (&shared.vain, format!("{:?}\n{name}", plan.say)));
        if vain.as_ref().is_some_and(|(vain, name)| vain.lock().unwrap().get(name).is_some_and(|spent| *spent >= left)) {
            meter.exhaust()?;
        }
        let started = solver::tracing().then(Instant::now);
        let tried = self.anew(pinned, plan, overflow, seeds, meter);
        if let Some(started) = started {
            tried.iter().flat_map(|t| &t.answers).for_each(beside::Answer::told);
            let end = match &tried {
                Ok(tried) => format!("{} of {} claims open", tried.missed, self.goals.len()),
                Err(halt) => format!("ends early: {halt}"),
            };
            let held = which_held(pinned);
            eprintln!("danger prove: attempt {}{held}, overflow {overflow:?}: {end}, {} of {} units, {} ms", plan.source.name(), meter.spent(), meter.spent() + meter.left(), started.elapsed().as_millis());
        }
        // Where the limit came down meanwhile, no more than that is known to be too little.
        let enough = left.saturating_sub(limit - meter.limit());
        let key = if enough == left { key } else { solver::Tiring::of(|| self.worded(pinned, plan, overflow, seeds, enough)).filter(|_| tried.is_err()) };
        if let Some((vain, name)) = vain.filter(|_| matches!(tried, Err(Halt::Work))) {
            vain.lock().unwrap().insert(name, enough);
        }
        if let Some(key) = key {
            let about = || format!("{} with {pinned:?} held, overflow {overflow:?}, {} units and {} left", plan.source.name(), meter.spent(), meter.left());
            key.learn(matches!(tried, Err(Halt::Work)), about);
        }
        if let Ok(tried) = &tried {
            let (notes, partly_noted) = meter.noted();
            let ended = || shared::Ended { tried: tried.clone(), spent: meter.spent(), notes: notes.clone(), partly_noted };
            let is_proved = !partly_noted && tried.missed == 0 && tried.fates.iter().all(|(_, fate)| matches!(fate, Fate::Proved { .. }));
            if let Some((shared, name)) = proof.filter(|_| is_proved) {
                shared.proofs.lock().unwrap().insert(name, Arc::new(ended()));
            }
            if let Some(duty) = duty {
                duty.done(ended());
            }
        }
        meter.settle(tried.is_ok());
        tried
    }

    /// All that the outcome of an attempt depends on, apart from the programs that make it.
    fn worded(&self, pinned: &[String], plan: &Plan, overflow: Overflow, seeds: Option<&Seeds>, left: u64) -> String {
        // Every field by name, so that a new one has to be thought of here.
        let Attempts { job, goals, decided, offsets, guard: _, left: _, pins: _, refuted, helpers: _, needed: _, unlimited, counts, promise, ordered, waiting: _, tired: _, deeper: _, unproved: _, lost: _, refused: _, outright: _, sure, entire: _, whole: _ } = self;
        let Job { module: _, path: _, program, selected, budget: _, seeds: _, reduce, search: _, every: _, most: _, model: _, spec: _, wide_spec: _, shared: _, guard: _, spare: _ } = job;
        let lemmas: Vec<&Goal<'_>> = decided.iter().filter(|d| d.whole && d.goal.lemma).map(|d| &d.goal).collect();
        format!("{program:?}\n{selected:?}\n{reduce:?}\n{goals:?}\n{lemmas:?}\n{offsets:?}\n{refuted:?}\n{unlimited}\n{counts:?}\n{promise:?}\n{ordered}\n{pinned:?}\n{plan:?}\n{overflow:?}\n{sure:?}\n{seeds:?}\n{}\n{left}", saved::trail::known())
    }

    /// What an attempt with given facts proves if it proves all, whatever else it is to tell.
    fn proof(&self, pinned: &[String], plan: &Plan, overflow: Overflow, seeds: Option<&Seeds>) -> String {
        let Attempts { job, goals, decided, offsets, refuted, unlimited, counts, promise, ordered, sure, .. } = self;
        let lemmas: Vec<&Goal<'_>> = decided.iter().filter(|d| d.whole && d.goal.lemma).map(|d| &d.goal).collect();
        let facts: BTreeSet<&str> = seeds.iter().flat_map(|s| &s.facts).map(|f| f.text.as_str()).collect();
        format!("{:?}\n{:?}\n{goals:?}\n{lemmas:?}\n{offsets:?}\n{refuted:?}\n{unlimited}\n{counts:?}\n{promise:?}\n{ordered}\n{pinned:?}\n{:?}\n{overflow:?}\n{sure:?}\n{facts:?}", job.program, job.selected, plan.source)
    }

    fn anew(&self, pinned: &[String], plan: &Plan, overflow: Overflow, seeds: Option<&Seeds>, meter: &Meter) -> Result<Tried, Halt> {
        let Job { program, selected, .. } = *self.job;
        let mut terms = Terms::default();
        let (witnesses, most) = match plan.source {
            Source::Witnessed(_, most, _) | Source::Checked(_, most, _) => (true, most),
            Source::Sifted | Source::Eventual { .. } => (true, None),
            _ => (false, None),
        };
        let asked = self.asked(seeds);
        let mut system = steps::build(&Setup { program, selected, unlimited: self.unlimited, pinned, offsets: &self.offsets, witnesses, promise: self.promise.as_ref(), asked: &asked, facts: worded(program, seeds), most, ordered: self.ordered }, &mut terms)?;
        let limited = system.stated > 0;
        if self.unlimited {
            system.shape.drain(..system.stated);
            (system.stated, system.assumed, system.bounds) = (0, Vec::new(), Vec::new());
        }
        // Such a lemma may hold only because of the constraints.
        for lemma in self.decided.iter().filter(|d| !self.unlimited && d.whole && d.goal.lemma) {
            system.shape.extend(pure::known(&system, &mut terms, &lemma.goal));
        }
        let value = |name: &String| match system.world.constants.get(name)? {
            eval::Val::Int { t, .. } => terms.as_bv(*t).map(|n| (name.clone(), n)),
            _ => None,
        };
        let held = pinned.iter().filter_map(value).collect();
        let (mut goals, places) = posed(program, &self.goals, &system, &mut terms, seeds);
        goals.iter_mut().filter(|g| g.helper && self.sure.contains(g.name)).for_each(|g| g.given = true);
        let (mut outcome, mut terms) = infer::run(&system, terms, &goals, overflow, plan, &self.refuted, meter)?;
        for (g, failure) in outcome.failures.iter_mut().filter(|(g, f)| self.job.reduce.is_some() && f.real && **g < self.goals.len() && !self.refuted.contains_key(g)) {
            if let Some(run) = infer::contradicted(&system, &mut terms, &goals[*g], None) {
                failure.example = Some(run.text());
                failure.movers = run.movers.clone();
                failure.values = run.values;
            }
        }
        let failed = outcome.failures.clone();
        let proved = Fate::Proved { scope: scope(program, &system, &outcome, overflow) };
        let mut fates = Vec::new();
        for (fact, place) in seeds.iter().flat_map(|s| &s.facts).zip(places) {
            let fate = match place {
                Err(why) => Fate::Refused(why),
                Ok(g) => match outcome.failures.remove(&g) {
                    None => proved.clone(),
                    Some(failure) => {
                        let run = if self.job.reduce.is_some() { infer::contradicted(&system, &mut terms, &goals[g], fact.tried.then(saved::run::far).as_ref()) } else { None };
                        Fate::Failed { failure: Box::new(failure), run }
                    }
                },
            };
            fates.push((fact.clone(), fate));
        }
        let given = fates.iter().filter(|(_, f)| matches!(f, Fate::Proved { .. })).count();
        let known = if matches!(&plan.source, Source::Given(facts) if facts.is_empty()) { format!("{given} saved helper facts proved again") } else { format!("{} helper facts found{}", outcome.helpers.len() + given, if self.job.reduce.is_some() { "" } else { ", which `danger prove` can cut to a few and save" }) };
        let whole = !matches!(plan.source, Source::Sifted | Source::Doubted { .. } | Source::Demanded(..) | Source::Timed(..) | Source::Eventual { .. }) && outcome.failures.is_empty();
        let written = outcome.facts.take().unwrap_or_default();
        let read = |facts: &[String]| facts.iter().filter_map(|f| Fact::parse(f).ok()).take(MOST_FACTS).collect::<Vec<Fact>>();
        let facts = Found {
            few: written.few.map(|few| few.iter().map(|(g, facts)| (goals[*g].name.to_owned(), read(facts))).collect()),
            sites: read(&written.sites),
            all: read(&written.all),
            chosen: written.chosen,
            unsaid: written.unsaid,
            held,
        };
        let tried = Tried {
            missed: outcome.failures.len(),
            broken: outcome.failures.values().any(|f| f.real),
            over: outcome.failures.values().all(|f| f.reached),
            refuted: outcome.failures.iter().filter(|(_, f)| f.real).map(|(g, f)| (*g, f.clone())).collect(),
            failed,
            overflows: outcome.open.iter().any(|(_, kind)| *kind == Kind::Overflow),
            until: whole.then(|| overflow == Overflow::Excluded && outcome.open.iter().any(|(_, kind)| *kind == Kind::Overflow)),
            findings: report(self.job, &self.goals, &system, &outcome, overflow, &known),
            helpers: outcome.helpers.clone(),
            facts,
            fates,
            limited,
            answers: beside::answers(program, self.goals.len(), &system, &outcome, overflow),
        };
        Terms::discard(vec![terms]);
        Ok(tried)
    }

    /// One attempt, and a second one that covers wrapping arithmetic if the first leaves an
    /// overflow open.
    fn attempt(&mut self, pinned: &[String], plan: &Plan, seeds: Option<&Seeds>, share: u64) -> Result<Tried, Halt> {
        let meter = Meter::new(share, self.guard);
        let tried = self.once(pinned, plan, Overflow::Excluded, seeds, &meter);
        self.left -= meter.spent();
        let tried = tried?;
        self.refuted.clone_from(&tried.refuted);
        self.helpers.clone_from(&tried.helpers);
        if tried.missed == 0 {
            self.needed = self.needed.max(meter.spent());
        }
        self.note(pinned, &tried);
        let told = self.job.reduce.is_none() && self.goals.iter().any(|g| seeds.is_some_and(|s| s.until(g.name)));
        if tried.missed == 0 && tried.overflows && !told {
            // If it holds no longer than that, what comes next is to keep the facts chosen.
            let wrapping = unless(
                self,
                |all| all.outlasting(pinned, plan, &tried, seeds, meter.spent()),
                |wrapping| matches!(wrapping, Ok(None)),
                |own| {
                    // As [`Self::at_once`] notes of it.
                    let whole = if matches!(plan.source, Source::Witnessed(..)) { Some(Arc::new((pinned.to_vec(), tried.clone()))) } else { own.whole.clone() };
                    Attempts { whole, ..own }.go_ahead(&tried.facts, &tried.findings, pinned);
                },
            )?;
            if let Some(wrapping) = wrapping {
                self.note(pinned, &wrapping);
                return self.widened(pinned, wrapping, Overflow::Wraps, seeds);
            }
        }
        self.widened(pinned, tried, Overflow::Excluded, seeds)
    }

    /// The proof of what `tried` proves up to an overflow for runs that go on past one, if there is one. `spent` is what
    /// `tried` took.
    fn outlasting(&mut self, pinned: &[String], plan: &Plan, tried: &Tried, seeds: Option<&Seeds>, spent: u64) -> Result<Option<Tried>, Halt> {
        let mut sources = vec![(Source::Given(tried.helpers.clone()), spent)];
        if matches!(plan.source, Source::Search) && (self.job.reduce.is_some() || self.job.program.procs.iter().any(|p| p.mailbox.is_some())) {
            sources.push((Source::Search, UPGRADE));
        }
        for (source, share) in sources {
            let meter = Meter::new(self.left.min(share), self.guard);
            let say = if plan.say == Say::Every { Say::Every } else { Say::First };
            let wrapping = self.once(pinned, &Plan { source, say, ..*plan }, Overflow::Wraps, seeds, &meter);
            self.left -= meter.spent();
            match wrapping {
                Ok(wrapping) if wrapping.missed == 0 => return Ok(Some(wrapping)),
                Err(Halt::Clock) => return Err(Halt::Clock),
                _ => {}
            }
        }
        Ok(None)
    }

    /// An attempt at the declared claims together with those that every program makes. With messages both start from
    /// much the same guesses, so it takes little more than an attempt at either. Nothing if it does not prove
    /// the former, since other attempts then say more.
    fn at_once(&mut self, pinned: &[String], plan: &Plan, seeds: Option<&Seeds>, share: u64) -> Option<Result<Tried, Halt>> {
        let job = self.job;
        if !self.entire || job.reduce.is_none() || job.spec || seeds.is_some_and(|s| !s.facts.is_empty()) || self.goals.iter().any(|g| g.given) {
            return None;
        }
        let mut own = self.clone();
        let tried = own.attempt(pinned, &Plan { source: Source::Witnessed(Vec::new(), None, None), ..plan.clone() }, seeds, share);
        match &tried {
            Ok(tried) if tried.over || (tried.missed == 0 && tried.facts.few.is_some()) => {
                own.whole = (tried.missed == 0).then(|| Arc::new((pinned.to_vec(), tried.clone())));
            }
            Err(Halt::Clock) => {}
            _ => return None,
        }
        *self = own;
        Some(tried)
    }

    /// Takes note of an attempt that proved every claim, and of the facts that it proved with them.
    fn note(&mut self, pinned: &[String], tried: &Tried) {
        let plain = !self.unlimited && self.promise.is_none() && self.counts.is_empty() && !self.goals.iter().any(|g| g.given);
        if let Some(until) = tried.until.filter(|_| plain) {
            let facts = tried.fates.iter().filter(|(_, fate)| matches!(fate, Fate::Proved { .. })).map(|(f, _)| f.text.clone()).collect();
            let proof = Outright { until, held: pinned.to_vec(), ordered: self.ordered, facts };
            self.outright.retain(|o| !proof.says_all_of(o));
            self.outright.push(proof);
        }
    }

    /// Whether the claims are proved with no more than `pinned` held, but only up to an overflow.
    fn only_until(&self, pinned: &[String]) -> bool {
        self.known(pinned, Overflow::Excluded).0.iter().any(|g| g.given) && !self.known(pinned, Overflow::Wraps).0.iter().any(|g| g.given)
    }

    /// The claims, `given` where an earlier attempt proved them all with no more than `pinned` held, and
    /// the facts that such attempts proved. What holds in whichever order messages come holds where they keep it.
    fn known(&self, pinned: &[String], overflow: Overflow) -> (Vec<Goal<'j>>, BTreeSet<String>) {
        let covers = |o: &&Outright| !self.unlimited && (self.ordered || !o.ordered) && o.held.iter().all(|h| pinned.contains(h)) && (!o.until || overflow == Overflow::Excluded);
        let all: Vec<&Outright> = self.outright.iter().filter(covers).collect();
        let claims = self.goals.iter().map(|g| Goal { given: g.given || !all.is_empty(), ..*g }).collect();
        (claims, all.iter().flat_map(|o| o.facts.iter().cloned()).collect())
    }

    /// Whether the search that wrote the file found nothing to hold without the constraints on the params.
    fn bounded(&self, seeds: Option<&Seeds>) -> bool {
        self.job.reduce.is_none() && seeds.is_some_and(|s| s.bounded == Some(true))
    }

    /// `tried`, where each claim that needs no constraint on the params is proved without them.
    fn widened(&mut self, pinned: &[String], mut tried: Tried, overflow: Overflow, seeds: Option<&Seeds>) -> Result<Tried, Halt> {
        if !tried.limited || tried.missed > 0 || self.bounded(seeds) {
            return Ok(tried);
        }
        let meter = Meter::new(self.left.min(UPGRADE), self.guard);
        let plan = Plan { source: Source::Given(tried.helpers.clone()), reduce: None, say: Say::Names };
        self.unlimited = true;
        let wide = self.once(pinned, &plan, overflow, seeds, &meter);
        self.unlimited = false;
        self.left -= meter.spent();
        match wide {
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(_) => {}
            Ok(wide) => {
                for (now, wide) in tried.findings.iter_mut().zip(wide.findings).take(self.goals.len()) {
                    let within = |a: &Certificate, b: &Certificate| {
                        (b.outlives_panics || !a.outlives_panics) && (b.arithmetic == Arithmetic::Wraps || a.arithmetic != Arithmetic::Wraps)
                    };
                    if now.certificate.as_ref().zip(wide.certificate.as_ref()).is_some_and(|(a, b)| within(a, b)) {
                        *now = wide;
                    }
                }
            }
        }
        Ok(tried)
    }

    /// What to make of saved facts after an edit: each names a statement of this program, and each
    /// part of a merged fact stands on its own.
    fn adapted(&self, seeds: &Seeds) -> Option<Seeds> {
        let Job { program, selected, .. } = *self.job;
        let system = steps::build(&Setup { program, selected, unlimited: false, pinned: &[], offsets: &self.offsets, witnesses: false, promise: None, asked: &[], most: None, facts: Vec::new(), ordered: self.ordered }, &mut Terms::default()).ok()?;
        let places = system.world.procs.iter().map(|p| (p.name.clone(), p.places.iter().filter(|p| p.label.is_none()).map(|p| p.statement.clone()).collect()));
        let followed = seeds.follow(&places.collect());
        let split = followed.as_ref().unwrap_or(seeds).split();
        split.or(followed)
    }

    /// Whether each claim can be read with only `pinned` held, which takes no step to see. No attempt ends well otherwise.
    fn is_readable(&self, pinned: &[String], seeds: Option<&Seeds>) -> bool {
        let Job { program, selected, .. } = *self.job;
        let (mut terms, asked) = (Terms::default(), self.asked(seeds));
        let setup = Setup { program, selected, unlimited: false, pinned, offsets: &self.offsets, witnesses: false, promise: None, asked: &asked, facts: worded(program, seeds), most: None, ordered: self.ordered };
        let Ok(system) = steps::still(&setup, &mut terms) else { return false };
        self.goals.iter().filter(|g| !g.step).all(|g| infer::is_readable(&system, &mut terms, g))
    }

    /// An attempt with no search. Each claim that names what it rests on brings work of its own, as if
    /// proved by a run of its own, so that a long proof in small parts needs no larger limit.
    fn plainly(&mut self, pinned: &[String], plan: &Plan, seeds: Option<&Seeds>, share: u64) -> Result<Tried, Halt> {
        let apart = self.goals.iter().filter(|g| g.by.is_some()).count() as u64;
        let own = self.job.budget / 8 * apart;
        self.left += own;
        let tried = self.attempt(pinned, plan, seeds, share + own);
        self.left = self.left.saturating_sub(own);
        tried
    }

    /// Checks the claims and `seeds` against each other, without a search.
    fn recheck(&mut self, seeds: &Seeds, pins: &[String], reduce: Option<u64>, say: Say) -> Result<Option<(Tried, Vec<String>)>, Halt> {
        let held: Vec<String> = seeds.held.iter().filter(|h| self.job.program.params.iter().any(|p| p.name == **h)).cloned().collect();
        let contexts = if !held.is_empty() {
            vec![held]
        } else if pins.is_empty() {
            vec![Vec::new()]
        } else {
            vec![Vec::new(), pins.to_vec()]
        };
        let plan = Plan { source: Source::Given(Vec::new()), reduce, say };
        let mut best: Option<(Tried, Vec<String>)> = None;
        for held in contexts {
            let share = self.left / 4;
            let tried = match self.plainly(&held, &plan, Some(seeds), share) {
                Ok(tried) => tried,
                Err(Halt::Clock) => return Err(Halt::Clock),
                Err(_) => continue,
            };
            let done = tried.missed == 0;
            let lost = |t: &Tried| (t.missed, t.fates.iter().filter(|(_, f)| !matches!(f, Fate::Proved { .. })).count());
            if best.as_ref().is_none_or(|(b, _)| lost(&tried) < lost(b)) {
                best = Some((tried, held));
            }
            if done {
                break;
            }
        }
        Ok(best)
    }

    /// Looks for a fact that helps the first goal at which `tried` is stuck, and tries a few.
    fn offer(&mut self, tried: &Tried, pinned: &[String], seeds: Option<&Seeds>, work: &Meter) -> Result<Turn, Halt> {
        let Job { program, selected, .. } = *self.job;
        let started = seeds.map_or(&[][..], |s| &s.facts);
        let mut terms = Terms::default();
        let asked = self.asked(seeds);
        let system = steps::build(&Setup { program, selected, unlimited: false, pinned, offsets: &self.offsets, witnesses: false, promise: None, asked: &asked, facts: worded(program, seeds), most: None, ordered: self.ordered }, &mut terms)?;
        let (goals, places) = posed(program, &self.goals, &system, &mut terms, seeds);
        let suggested: Vec<usize> = started.iter().zip(&places).filter(|(f, _)| f.tried).filter_map(|(_, p)| p.as_ref().ok().copied()).collect();
        let stuck = |g: usize| tried.failed.get(&g).filter(|f| !f.real && f.stuck.is_some()).map(|f| (f.round, g));
        let target = suggested.into_iter().filter_map(stuck).min().or_else(|| (0..self.goals.len()).filter_map(stuck).min());
        let Some((_, target)) = target else { return Ok(Turn::Nothing) };
        let meter = Meter::new(OFFERING, self.guard);
        let found = infer::offers(&system, terms, &goals, &tried.helpers, &tried.failed, target, &meter);
        work.charge(meter.spent())?;
        let texts = match found? {
            Offers::Facts(texts) => texts,
            Offers::Refuted(state, values) => return Ok(places.iter().position(|p| *p == Ok(target)).map_or(Turn::Nothing, |k| Turn::Refutes(k, state, values))),
        };
        let mut best: Option<(bool, bool, Offer)> = None;
        for text in texts.into_iter().filter(|t| !started.iter().any(|f| f.text == *t)).take(OFFERS) {
            let Ok(fact) = Fact::parse(&text) else { continue };
            let mut more = seeds.cloned().unwrap_or_default();
            more.add(&[fact]);
            let place = self.goals.len() + places.iter().filter(|p| p.is_ok()).count();
            let plan = Plan { source: Source::Given(tried.helpers.clone()), reduce: None, say: Say::Names };
            let meter = Meter::new(TRYING, self.guard);
            let now = self.once(pinned, &plan, Overflow::Excluded, Some(&more), &meter);
            work.charge(meter.spent())?;
            let now = match now {
                Ok(now) => now,
                Err(Halt::Clock) => return Err(Halt::Clock),
                Err(_) => {
                    best.get_or_insert((false, false, Offer { fact: text, holds: false }));
                    continue;
                }
            };
            if now.missed == 0 {
                let plan = Plan { reduce: self.job.reduce, say: Say::Steps, ..plan };
                self.left = self.left.max(OFFERING);
                return Ok(Turn::Proves(Box::new(self.attempt(pinned, &plan, Some(&more), OFFERING)?)));
            }
            let (holds, helps) = (!now.failed.contains_key(&place), !now.failed.contains_key(&target));
            if best.as_ref().is_none_or(|(h, p, _)| (holds, helps) > (*h, *p)) {
                best = Some((holds, helps, Offer { fact: text, holds }));
            }
            if holds && helps {
                break;
            }
        }
        Ok(best.map_or(Turn::Nothing, |b| Turn::Suggests(b.2)))
    }

    /// Tries the facts that small runs show, all at once, with a count of the processes at each place.
    fn measured(&mut self, pinned: &[String], seeds: Option<&Seeds>) -> Result<Option<Tried>, Halt> {
        let Job { program, selected, .. } = *self.job;
        let mailboxes = program.procs.iter().any(|p| p.mailbox.is_some());
        let system = steps::build(&Setup { program, selected, unlimited: false, pinned, offsets: &self.offsets, witnesses: false, promise: None, asked: &[], most: None, facts: Vec::new(), ordered: self.ordered }, &mut Terms::default())?;
        let counts: Vec<crate::ast::Tokens> = saved::written::counts(&system).iter().take(COUNTED).filter_map(|t| Fact::parse(t).ok()).map(|f| f.expr).collect();
        let sources = [(counts, false), (Vec::new(), true)];
        for (counts, all) in sources.into_iter().filter(|(_, all)| *all || !mailboxes) {
            self.counts = counts;
            let plan = Plan { source: Source::Measured { all }, reduce: self.job.reduce.map(|most| most.min(CUTTING)), say: Say::Names };
            let left = self.left;
            self.left = left.max(MEASURING);
            let tried = self.attempt(pinned, &plan, seeds, MEASURING);
            self.left = left;
            match tried {
                Ok(tried) if tried.missed == 0 => return Ok(Some(tried)),
                Err(Halt::Clock) => return Err(Halt::Clock),
                _ => {}
            }
        }
        self.counts = Vec::new();
        Ok(None)
    }

    /// Suggests a fact to go on from `tried`. With `on`, follows the suggestions itself first, and
    /// suggests one only if neither that nor what small runs show ends in a proof.
    fn advise(&mut self, tried: &Tried, pinned: &[String], seeds: Option<&Seeds>, on: bool) -> Result<Turn, Halt> {
        let turn = self.follow(tried, pinned, seeds, on)?;
        let priced = self.goals.iter().any(|g| has_multiply(g.expr));
        if (!on && !priced) || matches!(turn, Turn::Proves(_) | Turn::Refutes(..)) {
            return Ok(turn);
        }
        Ok(self.measured(pinned, seeds)?.map_or(turn, |done| Turn::Proves(Box::new(done))))
    }

    fn follow(&mut self, tried: &Tried, pinned: &[String], seeds: Option<&Seeds>, on: bool) -> Result<Turn, Halt> {
        let started = seeds.cloned().unwrap_or_default();
        if started.facts.iter().filter(|f| f.tried).count() >= MOST_TRIES {
            return Ok(Turn::Nothing);
        }
        let work = Meter::new(FOLLOWING, self.guard);
        let mut more = started.clone();
        let mut first: Option<Offer> = None;
        let mut now: Option<Tried> = None;
        for _ in 0..TURNS {
            let offer = match self.offer(now.as_ref().unwrap_or(tried), pinned, Some(&more), &work) {
                Ok(Turn::Suggests(offer)) => offer,
                Ok(Turn::Proves(mut done)) => {
                    done.fates.retain(|(f, _)| started.facts.iter().any(|s| s.text == f.text));
                    return Ok(Turn::Proves(done));
                }
                Err(Halt::Clock) => return Err(Halt::Clock),
                Ok(turn) if first.is_none() => return Ok(turn),
                _ => break,
            };
            let fact = Fact::parse(&offer.fact).map(|f| Fact { tried: true, ..f });
            first.get_or_insert(offer);
            let (true, Ok(fact)) = (on, fact) else { break };
            more.add(&[fact]);
            let plan = Plan { source: Source::Given(tried.helpers.clone()), reduce: None, say: Say::Steps };
            let meter = Meter::new(TRYING, self.guard);
            let next = self.once(pinned, &plan, Overflow::Excluded, Some(&more), &meter);
            if work.charge(meter.spent()).is_err() {
                break;
            }
            match next {
                Ok(next) => now = Some(next),
                Err(Halt::Clock) => return Err(Halt::Clock),
                Err(_) => break,
            }
        }
        Ok(first.map_or(Turn::Nothing, Turn::Suggests))
    }

    /// The facts beside which a lemma that counts processes fails at every size, with all other claims taken for
    /// granted: those of an outline and `facts`, or only the latter if it does not look for more. Then no proof of all
    /// claims rests on them. Nothing if it does not fail.
    fn doubt(&self, facts: Vec<facts::Fact>, looks: bool, seeds: Option<&Seeds>, share: u64) -> Result<Option<Vec<facts::Fact>>, Halt> {
        let doubted: Vec<usize> = (0..self.goals.len()).filter(|g| self.goals[*g].lemma && is_counting(self.goals[*g].expr)).collect();
        let meter = Meter::new(share, self.guard);
        let plan = Plan { source: Source::Doubted { few: doubted, facts, looks }, reduce: None, say: Say::First };
        match self.once(&[], &plan, Overflow::Excluded, seeds, &meter) {
            Err(Halt::Clock) => Err(Halt::Clock),
            tried => Ok(tried.ok().filter(|tried| tried.missed > 0).map(|tried| tried.helpers)),
        }
    }

    /// What the attempt at place `n` may spend of what is left.
    fn share(&self, attempts: &[(&[String], Plan)], n: usize) -> u64 {
        let (pinned, plan) = &attempts[n];
        let share = match plan.source {
            Source::Plain if !self.job.program.procs.iter().any(|p| p.mailbox.is_some()) => GUESSING.min(self.left / 12),
            Source::Given(_) => self.left / 4,
            // The attempt at the author's lemmas beside the pointwise facts is the one that proves
            // a model with lemmas at all: the searches after it are fallbacks, not its peers. Its
            // first pass over the pool pays for the whole of it; what it learns of the proofs makes
            // every pass after that cheap, so it earns most of what is left.
            Source::Pointwise(_) => self.left / 4 * 3,
            Source::Outline { helped: true } => self.left / 4 * 3,
            Source::Outline { .. } if pinned.is_empty() && self.pins.needed => UNHELD.min(self.left / 4),
            _ if n + 1 == attempts.len() => self.left,
            _ => self.left / 2,
        };
        share.min(self.job.most)
    }

    /// The first attempt that settles every claim, or the one that comes closest, and why others
    /// gave nothing.
    fn first<'p>(&mut self, attempts: &[(&'p [String], Plan)], seeds: Option<&Seeds>) -> Result<(Best<'p>, Vec<String>), Halt> {
        let mut best: Best<'p> = None;
        let mut refusals: Vec<String> = Vec::new();
        let mut ahead = None;
        for (n, (pinned, plan)) in attempts.iter().enumerate() {
            let share = self.share(attempts, n);
            let bare = matches!(&plan.source, Source::Given(facts) | Source::Pointwise(facts) if facts.is_empty());
            let tried = if let Some((own, tried)) = ahead.take() {
                *self = Attempts { tired: self.tired, ..own };
                tried
            } else if bare {
                self.plainly(pinned, plan, seeds, share)
            } else if let [(all, Plan { source: Source::Outline { helped: false }, .. }), (some, next @ Plan { source: Source::Outline { helped: false }, .. }), ..] = &attempts[n..] {
                if all.is_empty() && !some.is_empty() {
                    let mut own = Attempts { left: self.left.saturating_sub(share), ..self.clone() };
                    // Mostly some lemma fails at every size, and that takes long to see.
                    let (guard, unwanted) = self.guard.mute().unless();
                    let early = Attempts { guard, ..self.clone() };
                    let now = || {
                        let held = match own.at_once(some, next, seeds, own.share(attempts, n + 1)) {
                            Some(tried) => tried,
                            None => own.attempt(some, next, seeds, own.share(attempts, n + 1)),
                        };
                        if !held.as_ref().is_ok_and(|held| held.missed == 0) {
                            unwanted.raise();
                        }
                        held
                    };
                    let (held, doubt) = both(now, || early.doubt(Vec::new(), true, seeds, share));
                    if matches!(held, Err(Halt::Clock)) || held.as_ref().is_ok_and(|held| held.missed == 0) {
                        *self = Attempts { waiting: Some((share, doubt.ok().flatten())), ..own };
                        return Ok((Some((held?, some)), refusals));
                    }
                    let tried = self.attempt(pinned, plan, seeds, share);
                    ahead = matches!(tried, Err(Halt::Work)).then_some((own, held));
                    tried
                } else {
                    self.attempt(pinned, plan, seeds, share)
                }
            } else {
                self.attempt(pinned, plan, seeds, share)
            };
            let tried = match tried {
                Ok(tried) => tried,
                Err(Halt::Clock) => return Err(Halt::Clock),
                Err(halt) => {
                    self.tired |= matches!(halt, Halt::Work);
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
            // It looks at no runs, so the attempts after it say more of a claim that fails.
            if tried.missed > 0 && matches!(plan.source, Source::Given(_)) {
                continue;
            }
            let done = tried.missed == 0 || tried.over;
            // On a tie, the attempt that found more real runs breaking a claim says more: an
            // attempt with the author's lemmas alone runs first and knows of none.
            let real = |t: &Tried| t.failed.iter().filter(|(_, f)| f.real).count();
            if done || best.as_ref().is_none_or(|(least, _)| tried.missed < least.missed || (tried.missed == least.missed && real(&tried) > real(least))) {
                best = Some((tried, pinned));
            }
            if done {
                break;
            }
        }
        Ok((best, refusals))
    }

    /// What becomes of each claim in `next`, proved beside those `carried` with the work that is
    /// left, and what is left of it then.
    fn beside<'p>(&self, carried: &[Goal<'j>], next: &[Goal<'j>], attempts: &[(&'p [String], Plan)], seeds: Option<&Seeds>) -> VecDeque<Result<(Best<'p>, u64), Halt>> {
        let alone = |goal: Goal<'j>| {
            let goals = carried.iter().copied().chain([goal]).collect();
            let mut own = Attempts { goals, decided: self.decided.clone(), offsets: self.offsets.clone(), pins: self.pins.clone(), refuted: BTreeMap::new(), helpers: Vec::new(), deeper: ByClaim::new(), unproved: BTreeMap::new(), lost: false, refused: Vec::new(), outright: Vec::new(), sure: BTreeSet::new(), counts: self.counts.clone(), promise: None, whole: None, waiting: None, ..*self };
            own.first(attempts, seeds).map(|(best, _)| (best, own.left))
        };
        if let [goal] = next {
            return [alone(*goal)].into();
        }
        side_by_side(next, |goal| alone(*goal)).into()
    }

    /// Goes on from `tried` one claim at a time, each with an equal part of the work, so that one
    /// that needs too much takes nothing from the others. Claims that need no helper fact are proved
    /// again beside each later one, which may rest on them. Says whether a proof holds the params, as those in `tried`
    /// do where it `holds` some.
    ///
    /// Several are tried at once, but they count in order, and only those tried beside every claim
    /// carried by then. So the outcome is that of one after another.
    fn each(&mut self, tried: &mut Tried, mut holds: bool, attempts: &[(&[String], Plan)], seeds: Option<&Seeds>) -> Result<bool, Halt> {
        let goals = self.goals.clone();
        let bare = Plan { source: Source::Given(Vec::new()), reduce: self.job.reduce, say: Say::Steps };
        let attempts: Vec<(&[String], Plan)> = [(&[][..], bare)].into_iter().chain(attempts.iter().cloned()).collect();
        let (settled, rest): (Vec<usize>, Vec<usize>) = (0..goals.len()).partition(|g| tried.proves(*g));
        let mut carried: Vec<Goal<'_>> = settled.iter().map(|g| goals[*g]).collect();
        let mut few: ByClaim = settled.iter().map(|g| (goals[*g].name.to_owned(), Vec::new())).collect();
        let share = self.job.budget / 2 / rest.len().max(1) as u64;
        let mut rest: VecDeque<usize> = rest.into_iter().filter(|g| !tried.refuted.contains_key(g)).collect();
        // Those tried beside the carried claims as they are now, and how many to try at a time.
        let (mut ready, mut most) = (VecDeque::new(), 1);
        while let Some(g) = rest.pop_front() {
            if ready.is_empty() {
                let next: Vec<Goal<'_>> = [g].iter().chain(&rest).take(most).map(|g| goals[*g]).collect();
                self.left = share;
                ready = self.beside(&carried, &next, &attempts, seeds);
                most = (2 * most).min(ABREAST);
            }
            let place = carried.len();
            let Some(done) = ready.pop_front() else { continue };
            let (best, left) = done?;
            self.left = left;
            let Some((mut alone, pinned)) = best else { continue };
            tried.findings[g] = alone.findings.swap_remove(place);
            tried.broken |= alone.broken;
            if let Some(failure) = alone.failed.remove(&place) {
                if failure.real {
                    tried.refuted.insert(g, failure.clone());
                }
                tried.failed.insert(g, failure);
                continue;
            }
            if tried.failed.remove(&g).is_some() {
                tried.missed -= 1;
            }
            holds |= !pinned.is_empty();
            if alone.helpers.is_empty() && pinned.is_empty() {
                carried.push(goals[g]);
                (ready, most) = (VecDeque::new(), 1);
            }
            tried.adopt(alone, &mut few);
        }
        self.left = share;
        self.resting(tried, &mut few, &attempts, seeds, &mut holds)?;
        self.refuted.clone_from(&tried.refuted);
        self.helpers.clone_from(&tried.helpers);
        tried.facts.few = Some(few);
        tried.over = tried.failed.values().all(|f| f.real);
        Ok(holds)
    }

    /// Tries each claim that is left once more, beside all those proved and with the facts that
    /// proved them, for as long as that proves another. These have to share the work that is left.
    /// `holds` says whether a proof held the params, and then every later one may.
    fn resting(&mut self, tried: &mut Tried, few: &mut ByClaim, attempts: &[(&[String], Plan)], seeds: Option<&Seeds>, holds: &mut bool) -> Result<(), Halt> {
        let goals = self.goals.clone();
        let mut open: VecDeque<usize> = (0..goals.len()).filter(|g| !tried.proves(*g) && !tried.refuted.contains_key(g)).collect();
        let mut since = 0;
        while let Some(g) = open.pop_front().filter(|_| !tried.helpers.is_empty() && self.left > 0) {
            let beside = (0..goals.len()).filter(|k| *k != g && tried.proves(*k)).chain([g]).map(|k| goals[k]).collect::<Vec<_>>();
            let place = beside.len() - 1;
            let mut known = seeds.cloned().unwrap_or_default();
            few.values().for_each(|facts| known.add(facts));
            let held = attempts.iter().map(|(pinned, _)| *pinned).find(|pinned| *holds != pinned.is_empty()).unwrap_or(&[]);
            let helpers = if few.values().all(Vec::is_empty) { tried.helpers.clone() } else { Vec::new() };
            let given = Plan { source: Source::Pointwise(helpers), reduce: self.job.reduce, say: Say::Steps };
            let mut own = Attempts { goals: beside, decided: self.decided.clone(), offsets: self.offsets.clone(), pins: self.pins.clone(), refuted: BTreeMap::new(), helpers: Vec::new(), deeper: ByClaim::new(), unproved: BTreeMap::new(), lost: false, refused: Vec::new(), outright: Vec::new(), sure: BTreeSet::new(), counts: self.counts.clone(), promise: None, whole: None, waiting: None, ..*self };
            own.left = self.left / (open.len() as u64 + 1);
            let before = own.left;
            let best = match own.attempt(held, &given, Some(&known), before.min(self.job.most)) {
                Ok(done) if done.missed == 0 => Some((done, held)),
                Err(Halt::Clock) => return Err(Halt::Clock),
                _ => own.first(attempts, Some(&known))?.0,
            };
            self.left = self.left.saturating_sub(before - own.left.min(before));
            match best {
                Some((mut alone, pinned)) if alone.missed == 0 => {
                    *holds |= !pinned.is_empty();
                    tried.findings[g] = alone.findings.swap_remove(place);
                    if tried.failed.remove(&g).is_some() {
                        tried.missed -= 1;
                    }
                    tried.adopt(alone, few);
                    since = 0;
                }
                _ => {
                    open.push_back(g);
                    since += 1;
                }
            }
            if since >= open.len() {
                break;
            }
        }
        Ok(())
    }

    /// What to go on from when no attempt says anything of any claim.
    fn nothing(&self, reason: &str, cause: Option<danger_rt::claims::Cause>) -> Tried {
        let findings: Vec<Finding> = self.goals.iter().map(|g| unsettled(self.job, g, reason, cause)).collect();
        Tried {
            missed: self.goals.len(),
            broken: false,
            over: false,
            refuted: BTreeMap::new(),
            failed: BTreeMap::new(),
            overflows: false,
            until: None,
            helpers: Vec::new(),
            findings,
            facts: Found::default(),
            fates: Vec::new(),
            limited: false,
            answers: Vec::new(),
        }
    }

    /// The proof that `facts` alone give, or the claims that they leave open. It names none if its
    /// work ran out first.
    fn again(&mut self, facts: &[Fact], held: &[String], reduce: Option<u64>, say: Say) -> Result<Result<Tried, Vec<String>>, Halt> {
        let mut seeds = Seeds { held: held.iter().cloned().collect(), ..Seeds::default() };
        seeds.add(facts);
        self.left = self.job.budget;
        let found = self.recheck(&seeds, &[], reduce, say)?;
        let open = |tried: &Tried| tried.failed.keys().filter_map(|g| self.goals.get(*g)).map(|g| g.name.to_owned()).collect();
        Ok(match found {
            Some((tried, _)) if tried.missed == 0 => Ok(tried),
            Some((tried, _)) => Err(open(&tried)),
            None => Err(Vec::new()),
        })
    }

    /// The wordings of `few` facts that a file may hold, in the order in which they are tried.
    fn wordings(&self, few: &ByClaim) -> Vec<ByClaim> {
        // The file says them of every process of a set where it can. What was suggested stays as it is.
        let suggested = self.job.seeds.is_some_and(|s| s.facts.iter().any(|f| f.tried));
        if suggested { Vec::new() } else { command::wider(self.job.program, few) }
    }

    /// Asks what comes next once the proof that `found` these facts is kept, and at the same time whether it can be.
    /// Only the answers of the solver and the outcomes of attempts stay, so whoever does ask has them at once, and
    /// nothing else depends on this. Of some of the claims, only the latter: what comes next is asked of all of them.
    fn go_ahead(self, found: &Found, findings: &[Finding], held: &[String]) {
        let Some(few) = found.few.as_ref().filter(|_| self.job.reduce.is_some()) else { return };
        let mut wordings = self.wordings(few);
        let wide = wordings.len();
        wordings.push(few.clone());
        for (n, facts) in wordings.iter().enumerate() {
            let (guard, unwanted) = self.guard.filed().unless();
            let seeds = self.job.saying(facts, held);
            let mut own = Attempts { guard, ..self.clone() };
            own.helpers.clear();
            for proof in &mut own.outright {
                proof.facts = texts(facts);
            }
            let again = || {
                let holds = Attempts { guard: self.guard.filed(), ..self.clone() }.is_kept(facts, held, n < wide);
                if !matches!(holds, Ok(Some(_))) {
                    unwanted.raise();
                }
                holds
            };
            let outright = own.outright.clone();
            let told = || response::settle(&Job { seeds: Some(&seeds), guard: Some(guard), ..*self.job }, findings, &[], &outright);
            let mut next = || {
                if self.entire {
                    both(|| drop(beside::settle(&mut own, Some(&seeds))), || drop(told()));
                }
            };
            if !matches!(both(again, &mut next).0, Ok(None)) {
                return;
            }
        }
    }

    /// The proof that `facts` give as a file states them, if they do. Those that say more than what was `found` must
    /// all hold.
    fn is_kept(&mut self, facts: &ByClaim, held: &[String], wide: bool) -> Result<Option<Tried>, Halt> {
        let together: Vec<Fact> = facts.values().flatten().cloned().collect();
        let tried = self.again(&together, held, None, if wide { Say::Every } else { Say::Steps })?.ok();
        Ok(tried.filter(|tried| !wide || tried.fates.iter().all(|(_, fate)| matches!(fate, Fate::Proved { .. }))))
    }

    /// What to save of a proof: the few facts of `found`, or more if those do not suffice as they
    /// are written. Whatever is returned was proved again from its text alone. Otherwise says why
    /// nothing can be saved.
    fn kept(&mut self, found: &Found, held: &[String]) -> Result<Result<(ByClaim, Vec<Finding>), String>, Halt> {
        self.counts.clear();
        // From here on all that is asked is what a check of the file asks.
        self.guard = self.guard.filed();
        let together = |facts: &ByClaim| -> Vec<Fact> { facts.values().flatten().cloned().collect() };
        if let Some(few) = &found.few {
            for wide in self.wordings(few) {
                if let Some(tried) = self.is_kept(&wide, held, true)? {
                    return Ok(Ok((wide, tried.findings)));
                }
                self.refused.push(texts(&wide));
            }
            if let Some(tried) = self.is_kept(few, held, false)? {
                // The proof stands without any that does not hold as it is written.
                let holds = |fact: &Fact| tried.fates.iter().any(|(f, fate)| f.text == fact.text && matches!(fate, Fate::Proved { .. }));
                let few = few.iter().map(|(claim, facts)| (claim.clone(), facts.iter().filter(|f| holds(f)).cloned().collect())).collect();
                return Ok(Ok((few, tried.findings)));
            }
        }
        if let Some((claim, about)) = &found.unsaid {
            return Ok(Err(format!("the proof of `{claim}` needs to know {about}, and no fact in a file can say that")));
        }

        let whole = match self.again(&found.all, held, self.job.reduce, Say::Steps)? {
            Ok(whole) => whole,
            Err(open) if open.is_empty() => return Ok(Err(format!("checking the {} facts that the search found, as a file states them, reaches the work limit", found.all.len()))),
            Err(open) => return Ok(Err(format!("{} {} not proved again from the {} facts that the search found, as a file states them", names(&open), if open.len() == 1 { "is" } else { "are" }, found.all.len()))),
        };
        let first = self.goals.first().map(|g| g.name.to_owned()).unwrap_or_default();
        for facts in whole.facts.few.into_iter().chain([ByClaim::from([(first, whole.facts.all)])]) {
            if let Ok(tried) = self.again(&together(&facts), held, None, Say::Steps)? {
                return Ok(Ok((facts, tried.findings)));
            }
        }
        Ok(Err("no part of the facts that the search found proves the claims again".into()))
    }
}

/// Every fact in `facts`, whichever claim needs it.
fn texts(facts: &ByClaim) -> BTreeSet<String> {
    facts.values().flatten().map(|f| f.text.clone()).collect()
}

fn names(claims: &[String]) -> String {
    claims.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ")
}

/// The facts whose messages the program could send.
fn worded<'s>(program: &Program, seeds: Option<&'s Seeds>) -> Vec<&'s crate::ast::Tokens> {
    seeds.iter().flat_map(|s| &s.facts).map(|f| &f.expr).filter(|e| crate::messages::fits(program, e).is_ok()).collect()
}

/// `claims` and each of `seeds` that means something as goals, with the place of each seed.
fn posed<'g>(program: &Program, claims: &[Goal<'g>], system: &steps::System<'_>, terms: &mut Terms, seeds: Option<&'g Seeds>) -> (Vec<Goal<'g>>, Vec<Result<usize, String>>) {
    let mut goals = claims.to_vec();
    let mut places = Vec::new();
    for fact in seeds.iter().flat_map(|s| &s.facts) {
        let goal = Goal { name: &fact.text, line: fact.line, expr: &fact.expr, step: false, lemma: false, helper: true, given: false, by: None, pre_all: false };
        let fits = crate::messages::fits(program, &fact.expr).map_err(|e| e.message);
        places.push(fits.and_then(|()| infer::meaning(system, terms, &goal)).map(|()| {
            goals.push(goal);
            goals.len() - 1
        }));
    }
    (goals, places)
}

/// Says that a check had to do more than read the saved proof.
fn outdated(job: &Job<'_>, fates: &[(Fact, Fate)], more: &str) -> Option<Finding> {
    if job.reduce.is_some() || job.seeds.is_none() {
        return None;
    }
    let file = saved::beside(job.path);
    let hold = fates.iter().filter(|(_, f)| matches!(f, Fate::Proved { .. })).count();
    let text = format!("{} is out of date: {hold} of its {} facts still hold{more}. Run `{}`", file.display(), fates.len(), command::again(job.path, job.selected));
    Some(Finding::warn(job.module, "saved-proof", None, text))
}

/// Whether claims may be tried one at a time once no attempt at all of them ends.
fn goals_alone(job: &Job<'_>, goals: &[Goal<'_>]) -> bool {
    job.search == Effort::Full && goals.len() > 1
}

/// What to say of a claim for which every attempt ended early.
fn unsettled(job: &Job<'_>, goal: &Goal<'_>, reason: &str, cause: Option<danger_rt::claims::Cause>) -> Finding {
    let (analysis, kind) = if goal.step { ("transition", claims::Kind::Transition) } else { ("unbounded", claims::Kind::Invariant) };
    let next = if reason.starts_with("line ") {
        "the prover cannot read that line, and no fact helps. Write it another way for the proof, or rely on `danger check`".to_owned()
    } else {
        format!("find a fact that it needs and try it: {}", command::try_line(job.path, job.selected, job.model, &["FACT"]))
    };
    let finding = Finding::error(job.module, analysis, Some(goal.line), format!("`{}` is not proved: {reason}\n    next: {next}", goal.name));
    if job.program.lemmas.iter().any(|l| l.name == goal.name) {
        return finding;
    }
    finding.about(Subject { kind, id: goal.name.to_owned(), reason: reason.to_owned(), stuck: None, elsewhere: false, run: None, movers: Vec::new(), taken: false, declined: false, cause, trace: None, next })
}

fn prove(job: &Job<'_>) -> Result<Report, Halt> {
    search(&mut Attempts::new(job)?)
}

/// Proves the declared claims, and once they stand also those that every program makes. These start
/// from the facts that a file would hold, so the file alone gives the same answer later.
fn entire(job: &Job<'_>) -> Result<Report, Halt> {
    let all = Attempts::new(job)?;
    match all.foreseen() {
        Some(ahead) => at_once(all, ahead),
        None => {
            let mut all = Attempts { entire: true, ..all };
            let report = search(&mut all)?;
            with_built_in(all, report)
        }
    }
}

/// Proves the claims from a file, and at the same time those that every program makes, as if the others were proved
/// already in the way that the file says. If they turn out otherwise, that work is lost.
fn at_once<'t, 'j>(mut all: Attempts<'t, 'j>, mut ahead: Attempts<'t, 'j>) -> Result<Report, Halt> {
    let job = all.job;
    let expected = ahead.outright.clone();
    let (guard, unwanted) = ahead.guard.unless();
    ahead.guard = guard;
    let (found, every) = both(
        || {
            let found = search(&mut all);
            let report = found.as_ref().ok().filter(|report| report.proved && !report.broken && all.helpers.is_empty() && !all.ordered);
            let same = report.is_some_and(|report| all.outright == expected && job.seeds.is_some_and(|s| report.held.iter().collect::<BTreeSet<_>>() == s.held.iter().collect()));
            let Some(report) = report.filter(|_| same) else {
                unwanted.raise();
                return (found, None);
            };
            let told = response::settle(job, &report.findings, &[], &all.outright);
            (found, Some(told))
        },
        || beside::settle(&mut ahead, job.seeds),
    );
    match found {
        (Ok(report), Some(told)) => {
            ahead.refused = all.refused;
            Ok(put_together(ahead, report, every, told))
        }
        (found, _) => with_built_in(all, found?),
    }
}

/// Adds what is proved of the claims that every program makes, and of each promise.
fn with_built_in(mut all: Attempts<'_, '_>, mut report: Report) -> Result<Report, Halt> {
    let job = all.job;
    if report.proved {
        let has_facts = report.facts.is_some();
        let kept = match report.facts.as_ref() {
            Some(facts) => Some(job.saying(facts, &report.held)),
            None if !report.held.is_empty() => {
                let mut seeds = job.seeds.cloned().unwrap_or_default();
                seeds.held = report.held.iter().cloned().collect();
                Some(seeds)
            }
            None => None,
        };
        let found = all.helpers.clone();
        if has_facts {
            all.helpers.clear();
        }
        let seeds = kept.as_ref().or(job.seeds);
        let outright = all.outright.clone();
        let (every, told) = both(|| beside::settle(&mut all, seeds), || response::settle(&Job { seeds, ..*job }, &report.findings, &found, &outright));
        return Ok(put_together(all, report, every, told));
    }
    // A promise rests only on the claims that its own attempt proves, so it is attempted though some declared
    // claim is not proved: it is never left out unsaid.
    if !job.program.properties.is_empty() {
        let (found, outright) = (all.helpers.clone(), all.outright.clone());
        report.findings.extend(response::settle(&Job { spare: true, ..*job }, &report.findings, &found, &outright).0);
    }
    races::within(job.program, &mut report.findings);
    Ok(report)
}

fn put_together(all: Attempts<'_, '_>, mut report: Report, (more, until): (Vec<Finding>, BTreeSet<String>), (told, tired): (Vec<Finding>, saved::Open)) -> Report {
    let program = all.job.program;
    join(program, &mut report.findings, more);
    report.open = all.unproved;
    report.open.extend(tired);
    report.refused = all.refused;
    report.until = until;
    report.more = !all.deeper.is_empty() || all.lost;
    if let Some(facts) = report.facts.as_mut() {
        facts.extend(all.deeper);
    }
    report.findings.extend(told);
    races::within(program, &mut report.findings);
    report
}

/// What is proved of the claims that every program makes, and of each bound on steps, when another
/// engine proves the declared ones.
fn alongside(job: &Job<'_>) -> Vec<Finding> {
    let mut findings = Attempts::new(job).map_or_else(|_| Vec::new(), |mut all| beside::settle(&mut all, None).0);
    findings.extend(response::settle(job, &findings, &[], &[]).0);
    races::within(job.program, &mut findings);
    findings
}

/// Proves the declared claims: at once those that read only params, and the others by induction.
fn search(all: &mut Attempts<'_, '_>) -> Result<Report, Halt> {
    if all.decided.is_empty() {
        return in_order(all);
    }
    let job = all.job;
    let bare = || Report { until: BTreeSet::new(), findings: Vec::new(), proved: true, broken: false, facts: job.reduce.map(|_| ByClaim::new()), unsaved: None, held: Vec::new(), holds: BTreeMap::new(), more: false, open: BTreeMap::new(), refused: Vec::new(), fates: Vec::new(), offer: None, next: None };
    let mut report = if all.goals.is_empty() && job.seeds.is_none_or(|s| s.facts.is_empty()) {
        bare()
    } else {
        match in_order(all) {
            Err(halt @ (Halt::Failed(_) | Halt::Work)) if job.search == Effort::Full => {
                let cause = matches!(halt, Halt::Work).then_some(danger_rt::claims::Cause::WorkLimit);
                let reason = if let Halt::Failed(reason) = halt { reason } else { SPENT.into() };
                Report { findings: all.nothing(&reason, cause).findings, proved: false, facts: None, ..bare() }
            }
            report => report?,
        }
    };
    for d in all.decided.iter() {
        report.findings.insert(d.place.min(report.findings.len()), d.finding.clone());
    }
    report.proved &= all.decided.iter().all(|d| d.proved);
    report.broken |= all.decided.iter().any(|d| d.refuted.as_ref().is_some_and(|f| f.real));
    Ok(report)
}

/// Proves the claims that take an induction, those that share no state apart from each other.
fn in_order(all: &mut Attempts<'_, '_>) -> Result<Report, Halt> {
    match apart::search(all, whichever_order) {
        Some(report) => report,
        None => whichever_order(all),
    }
}

/// Proves the claims without the order of messages, which most proofs do not need, and with it if
/// some claim is left.
fn whichever_order(all: &mut Attempts<'_, '_>) -> Result<Report, Halt> {
    let first = induct(all);
    let left = match &first {
        Ok(report) => !report.proved && !report.broken,
        Err(halt) => !matches!(halt, Halt::Clock),
    };
    if !left || all.tired || all.ordered || all.job.search == Effort::None || !mail::in_order(all.job.program) {
        return first;
    }
    let kept = (std::mem::take(&mut all.refuted), std::mem::take(&mut all.helpers));
    all.ordered = true;
    all.left = all.job.budget;
    let passed = |report: &Report| report.findings.iter().filter(|f| f.severity == super::Severity::Pass).count();
    match induct(all) {
        Ok(second) if second.proved || first.as_ref().map_or(true, |first| passed(&second) > passed(first)) => Ok(second),
        Err(Halt::Clock) => Err(Halt::Clock),
        _ => {
            all.ordered = false;
            (all.refuted, all.helpers) = kept;
            first
        }
    }
}

/// Proves the claims that take an induction.
fn induct(all: &mut Attempts<'_, '_>) -> Result<Report, Halt> {
    let job = all.job;
    let Pins { params: pins, needed, structural } = all.pins.clone();
    let mut saved = Vec::new();
    let mut fallback = None;
    let split = job.seeds.filter(|_| job.search != Effort::None).and_then(|s| all.adapted(s));
    if let Some(seeds) = job.seeds {
        for seeds in [Some(seeds), split.as_ref()].into_iter().flatten() {
            let Some((mut tried, mut held)) = all.recheck(seeds, &pins, job.reduce, if job.every { Say::Every } else { Say::Steps })? else { continue };
            let proved = tried.missed == 0;
            if proved && seeds.held.is_empty() && held.len() > 1 {
                // Greedily unpin range-only params first, then structural params, when `seeds.held` did not fix them.
                let mut order: Vec<String> = held.iter().filter(|p| !structural.contains(p.as_str())).cloned().collect();
                order.extend(held.iter().filter(|p| structural.contains(p.as_str())).cloned());
                let recheck_plan = Plan { source: Source::Given(Vec::new()), reduce: job.reduce, say: Say::First };
                for drop_param in order {
                    let candidate: Vec<String> = held.iter().filter(|p| *p != &drop_param).cloned().collect();
                    if candidate.is_empty() || !all.is_readable(&candidate, Some(seeds)) {
                        continue;
                    }
                    let saved_helpers = all.helpers.clone();
                    all.left = job.budget / 2;
                    match all.attempt(&candidate, &recheck_plan, Some(seeds), job.budget / 4) {
                        Ok(wider) if wider.missed == 0 => {
                            tried = wider;
                            held = candidate;
                        }
                        Err(Halt::Clock) => return Err(Halt::Clock),
                        _ => all.helpers = saved_helpers,
                    }
                }
            }
            if proved || job.search == Effort::None {
                let mut report = Report { until: BTreeSet::new(), findings: tried.findings, proved, broken: tried.broken, facts: None, unsaved: None, held, holds: BTreeMap::new(), more: false, open: BTreeMap::new(), refused: Vec::new(), fates: tried.fates, offer: None, next: None };
                if proved && job.reduce.is_some() {
                    match all.kept(&tried.facts, &report.held)? {
                        Ok((facts, _)) => report.facts = Some(facts),
                        Err(why) => report.unsaved = Some(why),
                    }
                }
                if proved && !saved.is_empty() {
                    report.findings.extend(outdated(job, &saved, ""));
                }
                return Ok(report);
            }
            if saved.is_empty() {
                saved.clone_from(&tried.fates);
            }
            fallback = Some((tried, held));
        }
        if job.search == Effort::None {
            return Err(Halt::Failed("the given facts could not be checked against this program".into()));
        }
    }
    let seeds = split.as_ref().or(job.seeds);
    let no_pins: &[String] = &[];
    let plan = |source| Plan { source, reduce: job.reduce, say: Say::Steps };
    // Only a proof of every claim counts where one with sizes held is there already.
    let whole = |source| Plan { say: Say::First, ..plan(source) };
    let program = job.program;
    let mailboxes = program.procs.iter().any(|p| p.mailbox.is_some());
    let mut attempts = vec![(no_pins, plan(Source::Plain))];
    if needed {
        attempts.push((&pins, plan(Source::Plain)));
    }
    if mailboxes && !program.lemmas.is_empty() {
        let held = if needed { &pins } else { no_pins };
        attempts.splice(0..0, [false, true].map(|helped| (held, plan(Source::Outline { helped }))));
        // A lemma that counts processes may say what a proof for any number of them needs.
        if needed && program.lemmas.iter().any(|l| is_counting(&l.expr)) {
            attempts.insert(0, (no_pins, plan(Source::Outline { helped: false })));
        }
    }
    if job.search == Effort::Full && !mailboxes {
        let at = if job.reduce.is_some() { 1 } else { attempts.len() };
        attempts.insert(at, (no_pins, plan(Source::Search)));
        if !pins.is_empty() {
            attempts.push((&pins, plan(Source::Search)));
        }
    }
    // The pointwise facts take several times the work, so they come once it is known that something is missing.
    let bare = || [Source::Given(Vec::new()), Source::Pointwise(Vec::new())];
    // Claims that name what they rest on have small questions, and seldom need a fact beyond.
    if mailboxes && job.search == Effort::Full && all.goals.iter().any(|g| g.by.is_some()) {
        let held = if needed { &pins } else { no_pins };
        attempts.splice(0..0, bare().map(|source| (held, plan(source))));
    }
    // The lemmas often say all that a proof needs.
    if !program.lemmas.is_empty() && job.search == Effort::Full && !mailboxes {
        attempts.splice(0..0, bare().map(|source| (no_pins, plan(source))));
    }
    let alone = !mailboxes && goals_alone(job, &all.goals);
    if alone {
        all.left /= 2;
    }
    let (best, refusals) = all.first(&attempts, seeds)?;
    let mut best: Option<(Tried, Vec<String>)> = best.map(|(tried, pinned)| (tried, pinned.to_vec()));
    if best.is_none() && job.search == Effort::Full {
        all.left = all.left.max(job.budget / 2);
        let started = match fallback.take() {
            None => all.recheck(&Seeds::default(), &pins, None, Say::Steps)?,
            started => started,
        };
        let started = started.or_else(|| alone.then(|| (all.nothing(&refusals.join("; "), None), Vec::new())));
        if let Some((mut started, mut held)) = started {
            if alone {
                let holds = !held.is_empty() && (0..all.goals.len()).any(|g| started.proves(g));
                if all.each(&mut started, holds, &attempts, seeds)? {
                    held.extend(pins.iter().filter(|p| !held.contains(p)).cloned().collect::<Vec<_>>());
                } else if started.missed == 0 {
                    held.clear();
                }
            }
            if started.missed > 0 {
                started.findings.push(Finding::info(job.module, "induction", None, format!("no proof found: {}", refusals.join("; "))));
            }
            best = Some((started, held));
        }
    }
    let bounds_proc = |param: &str| {
        program
            .procs
            .iter()
            .any(|p| p.index.as_ref().is_some_and(|(_, lo, hi)| lo.iter().chain(hi).any(|t| t.text == param)))
    };
    if let Some((ref mut tried, ref mut pinned)) = best {
        if tried.missed == 0 && !pinned.is_empty() {
            let base_facts = if !tried.facts.chosen.is_empty() { &tried.facts.chosen } else { &tried.helpers };
            let mut wide = sizes::every(base_facts, &tried.facts.held);
            if pinned.iter().any(|p| bounds_proc(p)) {
                wide.retain(|f| f.who.iter().all(|w| !matches!(w, facts::Who::Slot(_))));
            }
            let mut tries = Vec::new();
            if !base_facts.is_empty() {
                let share = if mailboxes && pinned.iter().any(|p| bounds_proc(p)) { UNHELD.min(job.budget / 2) } else { job.budget / 2 };
                tries.push((Source::Given(wide.clone()), share));
            }
            if let Some((share, beside)) = all.waiting.take() {
                tries.push((Source::Outline { helped: false }, share));
                // Mostly it is, and then the proof with sizes held is what counts.
                let is_hopeless = |all: &mut Attempts<'_, '_>| -> Result<bool, Halt> {
                    if let Some(beside) = beside {
                        // It failed beside all of these already.
                        if wide.iter().all(|fact| beside.contains(fact)) {
                            return Ok(true);
                        }
                        let taken = beside.into_iter().chain(wide.iter().cloned()).collect();
                        if all.doubt(taken, false, seeds, share)?.is_some() {
                            return Ok(true);
                        }
                    }
                    Ok(all.doubt(wide, true, seeds, share)?.is_some())
                };
                if unless(all, is_hopeless, |hopeless| matches!(hopeless, Ok(true)), |own| own.go_ahead(&tried.facts, &tried.findings, pinned))? {
                    tries.clear();
                }
            }
            for (source, share) in tries {
                let saved_helpers = all.helpers.clone();
                all.left = job.budget;
                match all.attempt(no_pins, &whole(source), seeds, share) {
                    Ok(wider) if wider.missed == 0 => {
                        *tried = wider;
                        pinned.clear();
                        break;
                    }
                    Err(Halt::Clock) => return Err(Halt::Clock),
                    _ => all.helpers = saved_helpers,
                }
            }
            // If all-at-once unpinning failed and multiple params remain pinned, greedily unpin one at a time,
            // trying ranges-only params (e.g. WORKERS) before structural params (e.g. WINDOW).
            if pinned.len() > 1 {
                let mut order: Vec<String> = pinned.iter().filter(|p| !structural.contains(p.as_str())).cloned().collect();
                order.extend(pinned.iter().filter(|p| structural.contains(p.as_str())).cloned());
                let mut changed = false;
                for drop_param in order {
                    let candidate: Vec<String> = pinned.iter().filter(|p| *p != &drop_param).cloned().collect();
                    if candidate.is_empty() && !changed || !all.is_readable(&candidate, seeds) {
                        continue;
                    }
                    let dropped_held: Vec<(String, u64)> = tried.facts.held.iter().filter(|(name, _)| name == &drop_param).cloned().collect();
                    let base_facts = if !tried.facts.chosen.is_empty() { &tried.facts.chosen } else { &tried.helpers };
                    let mut wide = sizes::every(base_facts, &dropped_held);
                    if bounds_proc(&drop_param) {
                        wide.retain(|f| f.who.iter().all(|w| !matches!(w, facts::Who::Slot(_))));
                    }
                    let mut tries: Vec<(Source, u64)> = vec![(Source::Given(wide), job.budget / 3)];
                    if !candidate.is_empty() && !structural.contains(drop_param.as_str()) {
                        tries.push((Source::Plain, GUESSING.min(job.budget / 4)));
                        if job.search == Effort::Full && !mailboxes {
                            tries.push((Source::Search, job.budget / 3));
                        }
                    }
                    for (source, share) in tries {
                        let saved_helpers = all.helpers.clone();
                        all.left = job.budget;
                        match all.attempt(&candidate, &whole(source), seeds, share) {
                            Ok(wider) if wider.missed == 0 => {
                                *tried = wider;
                                *pinned = candidate;
                                changed = true;
                                break;
                            }
                            Err(Halt::Clock) => return Err(Halt::Clock),
                            _ => all.helpers = saved_helpers,
                        }
                    }
                }
            }
        }
    }
    let mut offer = None;
    let declared_only = job.search == Effort::None && job.seeds.is_none() && job.reduce.is_none();
    if let Some((tried, pinned)) = best.as_mut().filter(|(tried, _)| !declared_only && tried.missed > 0 && !tried.over && job.search != Effort::Quick) {
        match all.advise(tried, pinned, seeds, job.reduce.is_some()) {
            Ok(Turn::Nothing) => {}
            Ok(Turn::Suggests(found)) => offer = Some(found),
            Ok(Turn::Proves(done)) => *tried = *done,
            Ok(Turn::Refutes(k, state, values)) => {
                if let Some((_, Fate::Failed { failure, .. })) = tried.fates.get_mut(k) {
                    failure.real = true;
                    failure.example = Some(state);
                    failure.movers.clear();
                    failure.values = values;
                }
            }
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(_) => {}
        }
    }
    let Some((mut tried, pinned)) = best else {
        return match fallback {
            Some((tried, held)) => Ok(Report { until: BTreeSet::new(), findings: tried.findings, proved: false, broken: false, facts: None, unsaved: None, held, holds: BTreeMap::new(), more: false, open: BTreeMap::new(), refused: Vec::new(), fates: tried.fates, offer: None, next: None }),
            // Whoever asks can then tell that more work may settle it.
            None if !refusals.is_empty() && refusals.iter().all(|why| why.ends_with(SPENT)) => Err(Halt::Work),
            None => Err(Halt::Failed(refusals.join("; "))),
        };
    };
    let suggested = tried.fates.iter().filter(|(f, fate)| f.tried && !matches!(fate, Fate::Refused(_) | Fate::Failed { run: Some(_), .. })).map(|(f, _)| f.text.as_str());
    let more = offer.as_ref().map_or("FACT", |o| o.fact.as_str());
    let line = command::try_line(job.path, job.selected, job.model, &suggested.chain([more]).collect::<Vec<_>>());
    let said = advice(offer.as_ref(), &line);
    let broken: Vec<&str> = tried.failed.iter().filter(|(g, f)| **g < all.goals.len() && f.real).map(|(g, _)| all.goals[*g].name).collect();
    for (g, failure) in tried.failed.iter().filter(|(g, f)| **g < all.goals.len() && !f.real && f.stuck.is_some()) {
        if let Some(finding) = tried.findings.get_mut(*g) {
            let caveat = caveat(job, failure, &broken);
            *finding = stuck_at(job.module, &all.goals[*g], failure, false, said.clone(), &caveat);
        }
    }
    let has_stuck = tried.failed.iter().any(|(g, f)| *g < all.goals.len() && !f.real && f.stuck.is_some());
    let mut report = Report {
        until: BTreeSet::new(),
        more: false, open: BTreeMap::new(), refused: Vec::new(),
        next: (tried.missed > 0 && (offer.is_some() || has_stuck)).then_some(line),
        offer,
        proved: tried.missed == 0,
        findings: tried.findings,
        broken: tried.broken,
        facts: None,
        unsaved: None,
        held: pinned.clone(),
        holds: BTreeMap::new(),
        fates: tried.fates,
    };
    if report.proved && job.reduce.is_some() {
        if job.shared.is_some() && solver::Tiring::is_kept_for_later() {
            Attempts { guard: all.guard.mute(), ..all.clone() }.go_ahead(&tried.facts, &report.findings, &pinned);
        }
        match all.kept(&tried.facts, &pinned)? {
            Ok((facts, findings)) => (report.findings, report.facts) = (findings, Some(facts)),
            Err(why) => report.unsaved = Some(why),
        }
    }
    if report.proved {
        report.findings.extend(outdated(job, &saved, " and a search found the rest"));
    }
    Ok(report)
}

/// What a stuck report says to do, in words and as the command `line`.
fn advice(offer: Option<&Offer>, line: &str) -> String {
    match offer {
        Some(Offer { fact, holds: true }) => format!("`{fact}` holds and rules a stuck step out, but does not complete the proof. Go on from it: {line}"),
        Some(Offer { fact, holds: false }) => format!("`{fact}` rules a stuck step out and no run tried contradicts it, but it is not proved. Try it: {line}"),
        None => format!("no simple fact rules the step out that the runs tried allow. If no run reaches that state, say why in a fact of your own: {line}"),
    }
}

/// For a counterexample to induction, that it is not a run, which lemmas it rests on that real runs
/// break, and the search that looks for a run.
fn caveat(job: &Job<'_>, f: &infer::Failure, broken: &[&str]) -> String {
    if f.real || !f.reason.starts_with("it is not inductive") {
        return String::new();
    }
    let rests = if broken.is_empty() {
        String::new()
    } else {
        let names: Vec<String> = broken.iter().map(|b| format!("`{b}`")).collect();
        let (last, rest) = names.split_last().expect("one at least");
        let listed = if rest.is_empty() { last.clone() } else { format!("{} and {last}", rest.join(", ")) };
        format!(" A run breaks {listed}, so the proof cannot assume {}: settle {} first.", if broken.len() == 1 { "it" } else { "them" }, if broken.len() == 1 { "it" } else { "them" })
    };
    if job.wide_spec {
        return format!("\n    not a run: the state before the step is one that the claims allow, and a run may never reach it.{rests}");
    }
    format!("\n    not a run: the state before the step is one that the claims allow, and a run may never reach it.{rests} To search the runs for one that breaks the claim: {}", command::check_line(job.path, job.selected, job.model))
}

fn stuck_at(module: &str, goal: &Goal<'_>, f: &infer::Failure, elsewhere: bool, next: String, caveat: &str) -> Finding {
    let (analysis, noun) = named(goal);
    let example = f.example.as_ref().map_or_else(String::new, |e| format!("\n{e}"));
    let contradicted = if f.contradicted_lemmas.is_empty() {
        String::new()
    } else {
        format!("\n    last counterexample contradicts lemmas: {}", f.contradicted_lemmas.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "))
    };
    let finding = Finding::error(module, analysis, Some(goal.line), format!("{noun} `{}` is not proved: {}{example}{contradicted}{caveat}\n    next: {next}", goal.name, f.reason));
    if goal.lemma {
        return finding;
    }
    finding.about(Subject {
        kind: if goal.step { claims::Kind::Transition } else { claims::Kind::Invariant },
        id: goal.name.to_owned(),
        reason: f.reason.clone(),
        stuck: f.example.clone(),
        elsewhere,
        run: f.real.then(|| f.values.clone()),
        movers: f.movers.clone(),
        taken: false,
        declined: false,
        cause: f.cause,
        trace: None,
        next,
    })
}

/// The analysis that decides `goal`, and what the source calls it.
fn named(goal: &Goal<'_>) -> (&'static str, &'static str) {
    if goal.step {
        ("transition", "transition")
    } else if goal.lemma {
        ("lemma", "lemma")
    } else {
        ("unbounded", "invariant")
    }
}

/// Runs `danger prove`.
pub(crate) fn prove_command(args: &[std::ffi::OsString]) -> Result<std::process::ExitCode, String> {
    if let Some(refused) = crate::component::refused_uses(args) {
        return Ok(refused);
    }
    command::run(args)
}

pub(super) fn has_multiply(expr: &[crate::lexer::Token]) -> bool {
    expr.iter().enumerate().any(|(idx, t)| {
        t.is("wrapping_mul")
            || (t.is("*")
                && idx > 0
                && {
                    let prev = expr[idx - 1].text.as_str();
                    matches!(prev, ")" | "]")
                        || (prev.chars().next().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
                            && !matches!(prev, "if" | "in" | "as" | "return" | "let" | "match" | "while" | "for" | "forall" | "exists" | "mut"))
                })
    })
}

/// Checks which declared claims prove using only the program's own declared lemmas
/// (no saved `.proof` file and no heuristic fact synthesis). Used by lemma ablation
/// in `danger audit`.
pub(crate) fn prove_declared_only(module: &str, program: &Program, selected: &[String]) -> Vec<Finding> {
    let job = Job {
        search: Effort::None,
        ..Job::new(module, program, selected, solver::scale(ABLATING))
    };
    prove(&job).map_or_else(|_| Vec::new(), |r| r.findings)
}

/// Whether the induction accepts a claim when no small run may refute it first.
#[cfg(test)]
pub(super) fn proves_blind(program: &Program, budget: u64) -> bool {
    let blind = blind(true);
    let job = Job { search: Effort::Quick, ..Job::new("test", program, &[], budget) };
    let proved = prove(&job).is_ok_and(|r| r.proved);
    drop(blind);
    proved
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
    /// For each given fact that was proved, whether that covers runs whose arithmetic wraps.
    pub facts: Vec<Option<bool>>,
    /// The facts that the proof would save.
    pub saved: Vec<String>,
}

/// What `facts` say, as `--try` reads them.
#[cfg(test)]
pub(super) fn read(facts: &[String]) -> Vec<crate::ast::Tokens> {
    facts.iter().map(|f| Fact::parse(f).unwrap().expr).collect()
}

/// Proves the claims of `program` from `facts`, and searches for more if `search` is set.
#[cfg(test)]
pub(super) fn helped(program: &Program, budget: u64, facts: &[String], search: bool) -> Option<Helped> {
    let mut seeds = Seeds::default();
    seeds.add(&facts.iter().map(|f| Fact::parse(f).unwrap()).collect::<Vec<_>>());
    let search = if search { Effort::Quick } else { Effort::None };
    let report = prove(&Job { seeds: Some(&seeds), search, reduce: Some(REDUCING), ..Job::new("test", program, &[], budget) }).ok()?;
    let wraps = report.findings.iter().find_map(|f| f.certificate.as_ref()).is_some_and(|c| c.arithmetic == Arithmetic::Wraps);
    let proved = |text: &String| report.fates.iter().filter(|(f, _)| f.text == *text).find_map(|(_, fate)| if let Fate::Proved { scope } = fate { Some(!scope.contains(UNTIL)) } else { None });
    Some(Helped {
        proved: report.proved,
        wraps,
        facts: facts.iter().map(|f| proved(&Fact::parse(f).unwrap().text)).collect(),
        saved: report.facts.iter().flat_map(|all| all.values().flatten()).map(|f| f.text.clone()).collect(),
    })
}

#[cfg(test)]
thread_local! {
    static BLIND: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The proofs that the weak accesses of `program` do not race, one for each two kinds of processes.
/// Empty if some two may race, and nothing if it has no weak access.
#[cfg(test)]
pub(super) fn calm(program: &Program) -> Option<Vec<Certificate>> {
    let copy = races::in_order(program, &[])?;
    let (_, findings) = races::alone(&copy, &[], Effort::Full)?;
    let calm = races::ruled_out(&copy, &findings);
    Some(findings.into_iter().filter_map(|f| f.certificate).filter(|_| calm).collect())
}

/// Whether the proofs of this thread go on with claims that a run breaks. [`infer::run`] asks on
/// the thread that called [`prove`].
#[cfg(test)]
fn is_blind() -> bool {
    BLIND.get()
}

/// Until it is dropped, the proofs of this thread go on with claims that a run breaks. Runs would
/// hide a wrong proof of one, so a test of the proofs alone holds it.
#[cfg(test)]
pub(super) struct Blind(bool);

#[cfg(test)]
pub(super) fn blind(on: bool) -> Blind {
    Blind(BLIND.replace(on))
}

#[cfg(test)]
impl Drop for Blind {
    fn drop(&mut self) {
        BLIND.set(self.0);
    }
}

/// The claims that are proved, with whether each proof covers runs whose arithmetic wraps, and
/// whether the engine refused some of the program because it says `what`.
#[cfg(test)]
pub(super) fn proofs(program: &Program, budget: u64, what: &str) -> (std::collections::BTreeMap<String, bool>, bool) {
    match prove(&Job::new("test", program, &[], budget)) {
        Ok(report) => {
            let refused = report.findings.iter().any(|f| f.message.contains(what));
            let proofs = report.findings.into_iter().filter_map(|f| f.certificate);
            (proofs.map(|c| (c.invariant, c.arithmetic == Arithmetic::Wraps)).collect(), refused)
        }
        Err(halt) => (std::collections::BTreeMap::new(), halt.to_string().contains(what)),
    }
}

/// What a proof of a claim leaves out.
#[cfg(test)]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Limits {
    /// Every size but the model's own.
    pub pinned: bool,
    /// What comes after the first panic, and after the first overflow.
    pub given: [bool; 2],
}

/// For each invariant of `program` that is proved, what the proof leaves out.
#[cfg(test)]
pub(super) fn answered(program: &Program, budget: u64) -> Result<Vec<Option<Limits>>, String> {
    let report = prove(&Job::new("test", program, &[], budget)).map_err(|halt| halt.to_string())?;
    let limits = |name: &str| {
        let proof = report.findings.iter().filter_map(|f| f.certificate.as_ref()).find(|c| c.invariant == name)?;
        let pinned = proof.params.iter().any(|(_, scope)| matches!(scope, ParamScope::Only(_)));
        Some(Limits { pinned, given: [!proof.outlives_panics, proof.arithmetic != Arithmetic::Wraps] })
    };
    Ok(program.invariants.iter().map(|i| limits(&i.name)).collect())
}

/// For each invariant of `program`, stated by one of `texts`, whether it is proved, and then
/// whether only with the params held at the model's values. With `given`, the same texts are also
/// facts to start from.
#[cfg(test)]
pub(super) fn covers(program: &Program, budget: u64, texts: &[String], given: bool) -> Option<Vec<Option<bool>>> {
    let mut seeds = Seeds::default();
    seeds.add(&texts.iter().map(|t| Fact::parse(t).unwrap()).collect::<Vec<_>>());
    let report = prove(&Job { seeds: given.then_some(&seeds), ..Job::new("test", program, &[], budget) }).ok()?;
    let proved = |(inv, text): (&crate::ast::Invariant, &String)| {
        let claim = report.findings.iter().filter_map(|f| f.certificate.as_ref()).find(|c| c.invariant == inv.name);
        let fact = || report.fates.iter().any(|(f, fate)| f.text == Fact::parse(text).unwrap().text && matches!(fate, Fate::Proved { .. }));
        match claim {
            Some(proof) => Some(proof.params.iter().any(|(_, scope)| matches!(scope, ParamScope::Only(_)))),
            None => fact().then_some(!report.held.is_empty()),
        }
    };
    Some(program.invariants.iter().zip(texts).map(proved).collect())
}

/// Every finding of this engine, with its built-in claims.
#[cfg(test)]
pub(super) fn findings(program: &Program, budget: u64) -> Vec<Finding> {
    let job = Job::new("test", program, &[], budget);
    let mut all = Attempts::new(&job).unwrap();
    let mut out = search(&mut all).map_or_else(|_| Vec::new(), |r| r.findings);
    join(program, &mut out, beside::settle(&mut all, None).0);
    let (told, _) = response::settle(&job, &out, &all.helpers, &all.outright);
    out.extend(told);
    out
}

/// Whether the finding says that some run breaks the claim.
#[cfg(test)]
pub(super) fn breaks(about: &Subject) -> bool {
    about.elsewhere || about.next.starts_with("fix ") || about.next.starts_with("a real run") || about.next.starts_with("if no run lasts")
}

fn listed(lines: &BTreeSet<u32>) -> String {
    let all: Vec<String> = lines.iter().map(u32::to_string).collect();
    format!("line{} {}", if all.len() == 1 { "" } else { "s" }, all.join(", "))
}

/// How every scope begins.
const PROVED: &str = "proved for runs of every length";
/// How one goes on if its runs stop at an overflow.
const UNTIL: &str = ", up to the first integer overflow";

/// For which values of the params a proof holds: of those that are `free`, all within `limits`.
fn params(program: &Program, free: &[&str], limits: &[&str]) -> String {
    let mut out = String::new();
    if !free.is_empty() {
        out.push_str(&format!(" and every {}", free.join(", ")));
    }
    if !limits.is_empty() {
        out.push_str(&format!(" where {}", limits.join(" and ")));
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
    out
}

fn scope(program: &Program, system: &steps::System<'_>, outcome: &infer::Outcome, overflow: Overflow) -> String {
    let free: Vec<&str> = system.params.iter().map(|(n, _, _)| n.as_str()).collect();
    let limits: Vec<&str> = system.assumed.iter().chain(&system.bounds).map(String::as_str).collect();
    let mut out = format!("{PROVED}{}", params(program, &free, &limits));
    let mut open: BTreeMap<Kind, BTreeSet<u32>> = BTreeMap::new();
    for (line, kind) in &outcome.open {
        open.entry(*kind).or_default().insert(*line);
    }
    if overflow == Overflow::Excluded {
        if let Some(lines) = open.get(&Kind::Overflow) {
            out.push_str(&format!("{UNTIL}, which it does not rule out at {}", listed(lines)));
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
        bounds: system.bounds.clone(),
        order: if ordered { MemoryOrder::SequentiallyConsistent } else { MemoryOrder::Weaker },
        arithmetic: if overflow == Overflow::Wraps || !open(Kind::Overflow) { Arithmetic::Wraps } else { Arithmetic::UntilOverflow },
        outlives_panics: !open(Kind::Panic),
        given: Vec::new(),
    }
}

/// Whether a run with these params is one that the model's own values do not cover. Reads of a weakly
/// ordered location return any value here, so such a run may not exist.
fn elsewhere(system: &steps::System<'_>, values: &[(String, u64)]) -> bool {
    let model = |name: &str| system.params.iter().find(|(n, _, _)| n == name).and_then(|(_, _, v)| *v);
    let other = if values.is_empty() { !system.params.is_empty() } else { values.iter().any(|(n, v)| model(n) != Some(*v)) };
    other && system.world.weak.is_empty()
}

/// How to see the run that [`elsewhere`] speaks of.
fn other_model(values: &[(String, u64)]) -> String {
    if values.is_empty() {
        return "add a `model other { .. }` with the values that the params have below, and check again with --model other".into();
    }
    let values: Vec<String> = values.iter().map(|(n, v)| format!("{n} = {v};")).collect();
    format!("add `model other {{ {} }}`, and check again with --model other for the run's trace", values.join(" "))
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
    let broken: Vec<&str> = outcome.failures.iter().filter(|(g, f)| f.real && *g < &goals.len()).map(|(g, _)| goals[*g].name).collect();
    for (g, goal) in goals.iter().enumerate() {
        let (analysis, noun) = named(goal);
        let line = Some(goal.line);
        out.push(match outcome.failures.get(&g) {
            None if goal.given => {
                let why = if saved::ONLY_GIVEN.get().is_some_and(|only| only.iter().any(|n| n == goal.name)) {
                    "assumed at both ends of every step: --only limits what is reported, not what is assumed"
                } else {
                    "assumed, since an earlier run of this file proved it"
                };
                Finding::info(module, analysis, line, format!("{noun} `{}`: {why}", goal.name))
            }
            None => {
                let finding = Finding::pass(module, analysis, line, format!("{noun} `{}`: {scope} (z3)", goal.name));
                if analysis != "lemma" || job.spec {
                    finding.certified(certificate(goal, program, selected, system, outcome, overflow))
                } else {
                    finding
                }
            }
            Some(f) => {
                let elsewhere = f.real && elsewhere(system, &f.values);
                let next = match &f.stuck {
                    _ if elsewhere => other_model(&f.values),
                    _ if f.real => "a real run breaks it: fix the program or the claim".to_owned(),
                    None if f.example.is_some() && system.world.weak.is_empty() => {
                        "claim only what holds whatever order the messages arrive in, or let the search settle it".to_owned()
                    }
                    None if f.example.is_some() => format!("use `seqcst` for {}, or claim only what holds whatever they read", system.world.weak.join(", ")),
                    _ => advice(None, &command::try_line(path, selected, job.model, &["FACT"])),
                };
                stuck_at(module, goal, f, elsewhere, next, &caveat(job, f, &broken))
            }
        });
    }
    let weak = &system.world.weak;
    let orders = if weak.is_empty() {
        "each access is read as seqcst or under a mutex, so the proof is in sequentially consistent order".to_owned()
    } else {
        format!(
            "sequential consistency covers the seqcst and mutex accesses; reads of {} may return any value, since some access to each is weaker than seqcst",
            weak.iter().map(|w| format!("`{w}`")).collect::<Vec<_>>().join(", ")
        )
    };
    out.push(Finding::info(module, "induction", None, format!("{orders}; {known}")));
    out
}

/// Returns `(claim_name, guard_text)` for each proved invariant or (state-only) transition whose
/// implication guard is unsatisfiable under the model's shape constraints and proved invariants.
pub(crate) fn unsatisfiable_guards(program: &Program, selected: &[String], findings: &[Finding]) -> Vec<(String, String)> {
    let proved: BTreeSet<&str> = findings
        .iter()
        .filter(|f| f.severity == super::Severity::Pass)
        .filter_map(|f| {
            f.certificate.as_ref().map(|c| c.invariant.as_str()).or_else(|| {
                let start = f.message.find('`')? + 1;
                let end = f.message[start..].find('`')? + start;
                Some(&f.message[start..end])
            })
        })
        .collect();
    let fixed = crate::vacuity::fixed_names(program);
    let mut candidates: Vec<(String, u32, Vec<Token>, String)> = Vec::new();
    for claim in program.invariants.iter().chain(&program.transitions) {
        if !proved.contains(claim.name.as_str()) {
            continue;
        }
        let Some((guard_toks, guard_text)) = crate::vacuity::antecedent(&claim.expr, &fixed) else {
            continue;
        };
        if guard_toks.iter().any(|t| t.is("old")) {
            continue;
        }
        let line = claim.expr.first().map_or(1, |t| t.line);
        candidates.push((claim.name.clone(), line, guard_toks, guard_text));
    }
    if candidates.is_empty() {
        return Vec::new();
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
    let Ok(system) = steps::still(&setup, &mut terms) else {
        return Vec::new();
    };
    let mut assumptions = system.shape.clone();
    for inv in &program.invariants {
        if !proved.contains(inv.name.as_str()) || inv.expr.iter().any(|t| t.is("old")) {
            continue;
        }
        let line = inv.expr.first().map_or(1, |t| t.line);
        let mut e = eval::Eval::new(&system.world, &mut terms, system.state.clone());
        let Ok(val) = e.predicate(&inv.expr, line) else { continue };
        if !e.sites.is_empty() || !e.risks.is_empty() || !e.facts.is_empty() || !e.skolems.is_empty() {
            continue;
        }
        if let Ok(t) = e.truth(val, line) {
            assumptions.push(t);
        }
    }
    let meter = Meter::new(solver::scale(2_000_000), Instant::now() + std::time::Duration::from_secs(10));
    let mut z3 = match solver::Solver::start(meter.guard()) {
        Ok(z3) => z3,
        Err(_) => return Vec::new(),
    };
    let mut declared = Default::default();
    let mut setup_smt = String::new();
    for t in &assumptions {
        terms.declare(*t, &mut declared, &mut setup_smt);
        setup_smt.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    if z3.send(&setup_smt).is_err() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (name, line, guard_toks, guard_text) in candidates {
        let mut e = eval::Eval::new(&system.world, &mut terms, system.state.clone());
        let Ok(val) = e.predicate(&guard_toks, line) else { continue };
        if !e.sites.is_empty() || !e.risks.is_empty() || !e.facts.is_empty() || !e.skolems.is_empty() {
            continue;
        }
        let Ok(guard_t) = e.truth(val, line) else { continue };
        if terms.as_bool(guard_t) == Some(false) {
            out.push((name, guard_text));
            continue;
        }
        let mut text = String::new();
        terms.declare(guard_t, &mut declared, &mut text);
        text.push_str(&format!("(push)\n(assert {})\n", terms.text(guard_t)));
        if z3.send(&text).is_err() {
            break;
        }
        let verdict = z3.check_aside(&meter);
        let _ = z3.send("(pop)\n");
        if matches!(verdict, Ok(solver::Verdict::Unsat)) {
            out.push((name, guard_text));
        }
    }
    out
}

/// Returns the names of `cover` goals that cannot hold in any state allowed by the model's shape
/// constraints and proved state-only invariants.
pub(crate) fn unreachable_covers(program: &Program, selected: &[String], findings: &[Finding]) -> Vec<String> {
    if program.covers.is_empty() {
        return Vec::new();
    }
    let proved: BTreeSet<&str> = findings
        .iter()
        .filter(|f| f.severity == super::Severity::Pass)
        .filter_map(|f| {
            f.certificate.as_ref().map(|c| c.invariant.as_str()).or_else(|| {
                let start = f.message.find('`')? + 1;
                let end = f.message[start..].find('`')? + start;
                Some(&f.message[start..end])
            })
        })
        .collect();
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
    let Ok(system) = steps::still(&setup, &mut terms) else {
        return Vec::new();
    };
    let mut assumptions = system.shape.clone();
    for inv in &program.invariants {
        if !proved.contains(inv.name.as_str()) || inv.expr.iter().any(|t| t.is("old")) {
            continue;
        }
        let line = inv.expr.first().map_or(1, |t| t.line);
        let mut e = eval::Eval::new(&system.world, &mut terms, system.state.clone());
        let Ok(val) = e.predicate(&inv.expr, line) else { continue };
        if !e.sites.is_empty() || !e.risks.is_empty() || !e.facts.is_empty() || !e.skolems.is_empty() {
            continue;
        }
        if let Ok(t) = e.truth(val, line) {
            assumptions.push(t);
        }
    }
    let meter = Meter::new(solver::scale(2_000_000), Instant::now() + std::time::Duration::from_secs(10));
    let mut z3 = match solver::Solver::start(meter.guard()) {
        Ok(z3) => z3,
        Err(_) => return Vec::new(),
    };
    let mut declared = Default::default();
    let mut setup_smt = String::new();
    for t in &assumptions {
        terms.declare(*t, &mut declared, &mut setup_smt);
        setup_smt.push_str(&format!("(assert {})\n", terms.text(*t)));
    }
    if z3.send(&setup_smt).is_err() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for goal in &program.covers {
        let line = goal.expr.first().map_or(1, |t| t.line);
        let mut e = eval::Eval::new(&system.world, &mut terms, system.state.clone());
        let Ok(val) = e.predicate(&goal.expr, line) else { continue };
        if !e.sites.is_empty() || !e.risks.is_empty() || !e.facts.is_empty() || !e.skolems.is_empty() {
            continue;
        }
        let Ok(goal_t) = e.truth(val, line) else { continue };
        if terms.as_bool(goal_t) == Some(false) {
            out.push(goal.name.clone());
            continue;
        }
        let mut text = String::new();
        terms.declare(goal_t, &mut declared, &mut text);
        text.push_str(&format!("(push)\n(assert {})\n", terms.text(goal_t)));
        if z3.send(&text).is_err() {
            break;
        }
        let verdict = z3.check_aside(&meter);
        let _ = z3.send("(pop)\n");
        if matches!(verdict, Ok(solver::Verdict::Unsat)) {
            out.push(goal.name.clone());
        }
    }
    out
}

/// For each proved lemma/invariant/transition that lacks an explicit `by` list, computes the
/// minimal set of other proved lemmas/invariants that Z3's unsat core used across all steps.
pub(crate) fn suggest_by(
    program: &Program,
    selected: &[String],
    findings: &[Finding],
) -> Vec<(String, String, Vec<String>)> {
    if program.lemmas.is_empty() {
        return Vec::new();
    }
    let needs_any = program
        .lemmas
        .iter()
        .chain(&program.invariants)
        .chain(&program.transitions)
        .any(|c| c.by.is_none());
    if !needs_any {
        return Vec::new();
    }
    let proved: BTreeSet<&str> = findings
        .iter()
        .filter(|f| f.severity == super::Severity::Pass)
        .filter_map(|f| {
            f.certificate.as_ref().map(|c| c.invariant.as_str()).or_else(|| {
                let start = f.message.find('`')? + 1;
                let end = f.message[start..].find('`')? + start;
                Some(&f.message[start..end])
            })
        })
        .collect();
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
    let Ok(system) = steps::build(&setup, &mut terms) else {
        return Vec::new();
    };
    let eval_state_pred = |terms: &mut Terms, state: &eval::State, expr: &[Token]| -> Option<term::T> {
        if expr.iter().any(|t| t.is("old")) {
            return None;
        }
        let line = expr.first().map_or(1, |t| t.line);
        let mut e = eval::Eval::new(&system.world, terms, state.clone());
        let val = e.predicate(expr, line).ok()?;
        if !e.sites.is_empty() || !e.risks.is_empty() || !e.facts.is_empty() || !e.skolems.is_empty() {
            return None;
        }
        e.truth(val, line).ok()
    };

    struct ByItem<'a> {
        kind: &'static str,
        name: &'a str,
        expr: &'a [Token],
        missing_by: bool,
        pre: Option<term::T>,
    }
    let mut items: Vec<ByItem<'_>> = Vec::new();
    for (kind, list) in [("lemma", &program.lemmas), ("invariant", &program.invariants)] {
        for claim in list {
            if proved.contains(claim.name.as_str()) {
                let pre = eval_state_pred(&mut terms, &system.state, &claim.expr);
                items.push(ByItem { kind, name: claim.name.as_str(), expr: &claim.expr, missing_by: claim.by.is_none(), pre });
            }
        }
    }
    if items.is_empty() {
        return Vec::new();
    }
    let meter = Meter::new(solver::scale(4_000_000), Instant::now() + std::time::Duration::from_secs(10));
    let Ok(mut z3) = solver::Solver::start(meter.guard()) else {
        return Vec::new();
    };
    let mut suggestions = Vec::new();
    for (idx, item) in items.iter().enumerate() {
        if !item.missing_by {
            continue;
        }
        let mut used: BTreeSet<String> = BTreeSet::new();
        let mut complete = true;
        for step in &system.transitions {
            let Some(post_t) = eval_state_pred(&mut terms, &step.next, item.expr) else {
                complete = false;
                break;
            };
            if terms.as_bool(post_t) == Some(true) {
                continue;
            }
            let mut declared = Default::default();
            let mut base_smt = String::new();
            for t in system.shape.iter().chain(&step.when).chain(item.pre.iter()) {
                terms.declare(*t, &mut declared, &mut base_smt);
                base_smt.push_str(&format!("(assert {})\n", terms.text(*t)));
            }
            terms.declare(post_t, &mut declared, &mut base_smt);
            if z3.reset().is_err()
                || z3.send(&format!("{base_smt}(assert (not {}))\n", terms.text(post_t))).is_err()
            {
                complete = false;
                break;
            }
            if matches!(z3.check_aside(&meter), Ok(solver::Verdict::Unsat)) {
                continue;
            }
            let mut declared = Default::default();
            let mut core_smt = String::from("(set-option :produce-unsat-cores true)\n");
            for t in system.shape.iter().chain(&step.when).chain(item.pre.iter()) {
                terms.declare(*t, &mut declared, &mut core_smt);
                core_smt.push_str(&format!("(assert {})\n", terms.text(*t)));
            }
            let mut named_items: Vec<&str> = Vec::new();
            for (h, other) in items.iter().enumerate() {
                if h == idx {
                    continue;
                }
                let Some(h_t) = other.pre else { continue };
                let n = named_items.len();
                named_items.push(other.name);
                terms.declare(h_t, &mut declared, &mut core_smt);
                core_smt.push_str(&format!("(assert (! {} :named h{n}))\n", terms.text(h_t)));
            }
            terms.declare(post_t, &mut declared, &mut core_smt);
            core_smt.push_str(&format!("(assert (not {}))\n", terms.text(post_t)));
            if z3.reset().is_err() || z3.send(&core_smt).is_err() {
                complete = false;
                break;
            }
            let verdict = z3.check_once(&meter);
            if !matches!(verdict, Ok(solver::Verdict::Unsat)) {
                complete = false;
                break;
            }
            match z3.core() {
                Ok(Some(indices)) => {
                    for k in indices {
                        if let Some(dep) = named_items.get(k) {
                            used.insert((*dep).to_owned());
                        }
                    }
                }
                _ => {
                    complete = false;
                    break;
                }
            }
        }
        if complete {
            suggestions.push((item.kind.to_owned(), item.name.to_owned(), used.into_iter().collect()));
        }
    }
    suggestions
}

/// Finds declared lemmas contradicted by a state that violates an unproved claim.
pub(crate) fn contradicted_lemmas(
    program: &Program,
    selected: &[String],
    findings: &[Finding],
) -> Vec<String> {
    if program.lemmas.is_empty() {
        return Vec::new();
    }
    let proved: BTreeSet<&str> = findings
        .iter()
        .filter(|f| f.severity == super::Severity::Pass)
        .filter_map(|f| {
            f.certificate.as_ref().map(|c| c.invariant.as_str()).or_else(|| {
                let start = f.message.find('`')? + 1;
                let end = f.message[start..].find('`')? + start;
                Some(&f.message[start..end])
            })
        })
        .collect();
    let open_invs: Vec<_> = program
        .invariants
        .iter()
        .filter(|inv| !proved.contains(inv.name.as_str()) && !inv.expr.iter().any(|t| t.is("old")))
        .collect();
    if open_invs.is_empty() {
        return Vec::new();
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
    let Ok(system) = steps::still(&setup, &mut terms) else {
        return Vec::new();
    };
    let eval_pred = |terms: &mut Terms, expr: &[Token]| -> Option<term::T> {
        if expr.iter().any(|t| t.is("old")) {
            return None;
        }
        let line = expr.first().map_or(1, |t| t.line);
        let mut e = eval::Eval::new(&system.world, terms, system.state.clone());
        let val = e.predicate(expr, line).ok()?;
        if !e.sites.is_empty() || !e.risks.is_empty() || !e.facts.is_empty() || !e.skolems.is_empty() {
            return None;
        }
        e.truth(val, line).ok()
    };
    let mut lemma_terms = Vec::new();
    for lem in &program.lemmas {
        if let Some(t) = eval_pred(&mut terms, &lem.expr) {
            lemma_terms.push((lem.name.as_str(), t));
        }
    }
    if lemma_terms.is_empty() {
        return Vec::new();
    }
    let meter = Meter::new(2_000_000, Instant::now() + std::time::Duration::from_secs(5));
    let Ok(mut z3) = solver::Solver::start(meter.guard()) else {
        return Vec::new();
    };
    for inv in open_invs {
        let Some(inv_t) = eval_pred(&mut terms, &inv.expr) else { continue };
        let mut declared = Default::default();
        let mut smt = String::new();
        for t in system.shape.iter().chain([inv_t].iter()).chain(lemma_terms.iter().map(|(_, t)| t)) {
            terms.declare(*t, &mut declared, &mut smt);
        }
        for t in &system.shape {
            smt.push_str(&format!("(assert {})\n", terms.text(*t)));
        }
        smt.push_str(&format!("(assert (not {}))\n", terms.text(inv_t)));
        let any_false: Vec<String> = lemma_terms.iter().map(|(_, t)| format!("(not {})", terms.text(*t))).collect();
        smt.push_str(&format!("(assert (or false {}))\n", any_false.join(" ")));
        if z3.reset().is_err() || z3.send(&smt).is_err() {
            break;
        }
        if !matches!(z3.check_budget(&meter), Ok(solver::Verdict::Sat)) {
            continue;
        }
        let query: Vec<String> = lemma_terms.iter().map(|(_, t)| terms.text(*t)).collect();
        if let Ok(vals) = z3.values(&query) {
            let hit: Vec<String> = lemma_terms
                .iter()
                .zip(vals)
                .filter(|(_, v)| v.trim() == "false")
                .map(|((name, _), _)| (*name).to_owned())
                .collect();
            if !hit.is_empty() {
                return hit;
            }
        }
    }
    Vec::new()
}
