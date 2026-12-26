//! Finds an inductive strengthening of the claims and certifies it.
//!
//! Every helper fact is a guess, from [`plain`], from [`directed`] or given. Small real runs refute
//! most wrong ones, and the solver then discards each that a step from a state satisfying the rest
//! can break. Only a round in which every remaining fact is `unsat` to break, from exactly those
//! facts, ends the search.

mod directed;
mod plain;
mod relevance;
mod walk;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

use super::cover::Cover;
use super::eval::{Eval, Kind, Reading, Site, State};
use super::facts::{cell_choices, choices, view, Atom, Cells, Fact, Order, Reader, Row, View, Word};
use super::saved::reduce::{self, Kept, Written};
use super::saved::run::{self, Run};
use super::saved::stuck::{self, Stuck};
use super::saved::written::{self, Names};
use super::saved;
use super::solver::{Halt, Meter, Solver, Verdict};
use super::steps::{System, Transition};
use super::syntax::{expression, Expr, ExprKind, Result as Parsed};
use super::term::{Env, Known, Memo, Scalar, Sort, Terms, Value, T};
use crate::ast::Tokens;

const WORKERS: usize = 4;
/// How many members that one assumption says exist a claim may try as what it asks for.
const WITNESSES: usize = 8;
/// The work of building one term, in the solver's units.
const BUILT: u64 = 10;
/// The array cells at which a quantified fact is read in a real run.
const CELLS: u64 = 4;
/// How far the walks go that a cheap first attempt and a search take.
const FEW: usize = 24_000;
const MANY: usize = 60_000;
/// The values of a word that tells cases apart. A word that takes more counts something.
const KINDS: usize = 6;
/// The cells that one fact may quantify over.
const QUANTIFIED: usize = 1;
/// The shared leaves worth relating to each other one by one.
const PAIRED: usize = 24;

fn words(row: &Row) -> Option<T> {
    if let Cells::Words { words, .. } = row.cells { Some(words) } else { None }
}

fn all_instances(terms: &mut Terms, system: &System<'_>, view: &View, fact: &Fact, at: &[T]) -> Option<Vec<T>> {
    let mut out = Vec::new();
    let each: Vec<T> = match fact.cells.first().map(|a| view.arrays.get(a).map(|row| &row.cells)) {
        Some(None) => return None,
        Some(Some(Cells::Parts(parts))) => (0..parts.len() as u64).map(|k| terms.bv(64, k)).collect(),
        _ => at.to_vec(),
    };
    for picked in choices(system, &fact.who) {
        for cells in cell_choices(fact.cells.len(), &each) {
            out.push(Reader { system, view, picked: &picked, cells: &cells }.fact(terms, fact)?);
        }
    }
    Some(out)
}

/// What `fact` must show after a step, or of the initial state if nothing is `before`.
fn shown(terms: &mut Terms, system: &System<'_>, before: Option<&View>, after: &View, fact: &Fact, fresh: &[T]) -> Option<Vec<T>> {
    match (Cover::of(fact), before) {
        (None, _) => all_instances(terms, system, after, fact, fresh),
        (Some(cover), None) => Some(vec![cover.at(terms, system, after, fresh[0])?]),
        (Some(cover), Some(before)) => Some(vec![cover.kept(terms, system, before, after, fresh[0])?]),
    }
}

#[derive(Clone, Copy)]
pub struct Goal<'a> {
    pub name: &'a str,
    pub line: u32,
    pub expr: &'a Tokens,
    /// A step obligation, which reads the previous state as `old`.
    pub step: bool,
    /// A saved or suggested fact. It must be proved like a claim, may assume nothing of its own
    /// arithmetic, and is dropped where it has no meaning.
    pub helper: bool,
}

#[derive(Clone)]
pub struct Failure {
    /// How many goals had already failed and could not be assumed when this one did, in rounds.
    pub round: usize,
    /// A run reaches it: no helper fact can help.
    pub real: bool,
    pub reason: String,
    pub example: Option<String>,
    /// The values of the params in `example`, for a run that a walk took.
    pub values: Vec<(String, u64)>,
    /// The step that the proof cannot rule out.
    pub stuck: Option<Stuck>,
}

pub struct Outcome {
    pub failures: BTreeMap<usize, Failure>,
    pub helpers: Vec<Fact>,
    /// Places the proof does not show to be free of an overflow or panic.
    pub open: BTreeSet<(u32, Kind)>,
    /// The facts that prove the claims, for a plan that reduces them.
    pub facts: Option<Written>,
}

#[derive(Clone)]
pub struct Case {
    pub given: Vec<T>,
    pub before: Vec<Option<Vec<T>>>,
    pub after: Vec<Option<Vec<T>>>,
    pub claims: Vec<Option<T>>,
    /// What a fact, or a goal, that counts says of the state after once it is shown.
    pub counts: Vec<Option<T>>,
    pub tallies: Vec<Option<T>>,
    /// For each goal that counts, what stands for a fact that says more than it does.
    pub implied: Vec<Option<T>>,
    /// The claims at the state before, as hypotheses.
    pub known: Vec<Option<T>>,
    /// The overflows inside the claims themselves that the case assumes away.
    pub spilled: Vec<Site>,
    /// The array cells at which quantified facts are assumed. The last are arbitrary.
    pub at: Vec<T>,
}

/// What a claim says of `state`, and where evaluating it overflows.
struct Claim {
    holds: T,
    /// Those that a proof must rule out or assume away.
    overflows: Vec<Site>,
    /// Those after which it already says nothing.
    spared: Vec<Site>,
    /// The arbitrary members it speaks of, and whether it says that something exists in a range.
    /// Those of an assumption are the ones that it says exist.
    members: Vec<T>,
    sought: bool,
}

/// `on` is a state, and for a step the one before it.
fn claim(system: &System<'_>, terms: &mut Terms, on: (&State, Option<&State>), goal: &Goal<'_>, reading: Reading, overflow: Overflow, again: Vec<T>) -> Parsed<Claim> {
    let mut e = Eval::new(&system.world, terms, on.0.clone());
    e.old = on.1.cloned();
    e.reading = reading;
    e.again = again.into();
    let assumed = matches!(e.reading, Reading::Assume(_));
    e.lenient = !assumed && !goal.helper && overflow == Overflow::Excluded && quantifiers(goal) > 0;
    let v = e.predicate(goal.expr, goal.line)?;
    let holds = e.truth(v, goal.line)?;
    let (mut overflows, mut panics): (Vec<Site>, Vec<Site>) =
        std::mem::take(&mut e.sites).into_iter().partition(|s| s.kind == Kind::Overflow);
    let mut spared = std::mem::take(&mut e.spared);
    let (over, fails): (Vec<Site>, Vec<Site>) = std::mem::take(&mut e.risks).into_iter().partition(|s| s.kind == Kind::Overflow);
    if e.lenient { spared.extend(over) } else { overflows.extend(over) }
    panics.extend(fails);
    let mut all = vec![holds];
    if !assumed || flat(goal) {
        for s in panics {
            all.push(e.terms.not(s.when));
        }
    }
    let (members, sought) = (std::mem::take(&mut e.members), e.sought);
    Ok(Claim { holds: e.terms.and(&all), overflows, spared, members, sought })
}

fn quantifiers(goal: &Goal<'_>) -> usize {
    goal.expr.iter().filter(|t| matches!(t.text.as_str(), "forall" | "exists" | "all" | "any")).count()
}

/// Whether every quantifier of `goal` is a `forall` that must be true for the goal to be. Then a true
/// goal evaluates each member of each range. Any other may stop before a member whose evaluation
/// panics, so that none does is no part of what the goal says.
fn flat(goal: &Goal<'_>) -> bool {
    fn needed(e: &Expr) -> usize {
        match &*e.kind {
            ExprKind::Binary(op, a, b) if op == "&&" => needed(a) + needed(b),
            ExprKind::Block(b) if b.stmts.is_empty() => b.value.as_ref().map_or(0, needed),
            ExprKind::Method(_, name, args) if name == "all" => match args.first().map(|a| &*a.kind) {
                Some(ExprKind::Closure(_, body)) => 1 + needed(body),
                _ => 0,
            },
            _ => 0,
        }
    }
    let all = quantifiers(goal);
    all == 0 || expression(goal.expr, goal.line).is_ok_and(|e| needed(&e) == all)
}

/// Why `goal` says nothing about the states of `system`.
pub fn meaning(system: &System<'_>, terms: &mut Terms, goal: &Goal<'_>) -> Result<(), String> {
    for state in [&system.state, &system.init] {
        claim(system, terms, (state, None), goal, Reading::Claim(Vec::new()), Overflow::Wraps, Vec::new()).map_err(|r| r.what)?;
    }
    claim(system, terms, (&system.state, None), goal, Reading::Assume(Vec::new()), Overflow::Wraps, Vec::new()).map(drop).map_err(|r| r.what)
}

/// A real run to a state that contradicts `goal`, if a small one does.
pub fn contradicted(system: &System<'_>, terms: &mut Terms, goal: &Goal<'_>) -> Option<Run> {
    let says = claim(system, terms, (&system.state, None), goal, Reading::Seen, Overflow::Wraps, Vec::new()).ok()?;
    let mut either: Vec<T> = says.overflows.iter().map(|s| s.when).collect();
    either.push(says.holds);
    let fine = terms.or(&either);
    let bad = terms.not(fine);
    run::reach(terms, system, &Names::new(system), bad)
}

impl Case {
    /// What fact `k` says of the state after, once it is shown.
    pub fn says(&self, k: usize) -> &[T] {
        match &self.counts[k] {
            Some(count) => std::slice::from_ref(count),
            None => self.after[k].as_deref().unwrap_or_default(),
        }
    }
}

pub struct Search<'s, 'a> {
    pub system: &'s System<'a>,
    pub terms: Terms,
    pub goals: &'s [Goal<'s>],
    pub meter: &'s Meter,
    names: Names,
    pub solvers: Mutex<Vec<Solver>>,
    /// The goals that say processes hold every number of a range.
    covers: Vec<Option<Cover>>,
    /// Whether a claim says that something exists in a range, so that the locals that name cells
    /// matter even where the program no longer reads them.
    seeks: bool,
    /// States of small real runs.
    reached: Vec<Env>,
}

/// Where an attempt gets its helper facts. The solver proves them in any case.
#[derive(Clone, Debug)]
pub enum Source {
    /// Every plain fact that small runs do not refute.
    Plain,
    /// From the states in which a step breaks a claim, one after the other.
    Search,
    /// These.
    Given(Vec<Fact>),
}

#[derive(Clone, Debug)]
pub struct Plan {
    pub source: Source,
    /// Look for the few facts that suffice, for at most this much work.
    pub reduce: Option<u64>,
    pub say: Say,
}

/// What an attempt says of the goals that fail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Say {
    /// At which step.
    Steps,
    /// Which. The attempt ends at the first claim that fails.
    First,
    /// Which.
    Names,
}

/// What an attempt does with integer overflow.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Overflow {
    Wraps,
    Excluded,
}

pub fn run(
    system: &System<'_>,
    terms: Terms,
    goals: &[Goal<'_>],
    overflow: Overflow,
    plan: &Plan,
    refuted: &BTreeMap<usize, Failure>,
    meter: &Meter,
) -> Result<(Outcome, Terms), Halt> {
    let mut search = Search::new(system, terms, goals, meter);
    let outcome = search.go(overflow, plan, refuted.clone())?;
    Ok((outcome, search.terms))
}

/// What is known of a goal that failed, beyond the step.
pub enum Offers {
    /// A run reaches this state, which contradicts the goal.
    Refuted(String),
    /// Facts that rule a failing step out, as the source writes them. No state of the runs tried
    /// contradicts one, and none is proved.
    Facts(Vec<String>),
}

/// Looks for facts that would help `target` through, which is among the `failed` goals. `given` are
/// known to hold.
pub fn offers(
    system: &System<'_>,
    terms: Terms,
    goals: &[Goal<'_>],
    given: &[Fact],
    failed: &BTreeMap<usize, Failure>,
    target: usize,
    meter: &Meter,
) -> Result<Offers, Halt> {
    let mut search = Search::new(system, terms, goals, meter);
    let mut refuted = BTreeMap::new();
    search.walk(FEW, &mut refuted)?;
    if let Some(Failure { real: true, example: Some(example), .. }) = refuted.remove(&target) {
        return Ok(Offers::Refuted(example));
    }
    let reached = search.reached.clone();
    let round = failed.get(&target).map_or(0, |f| f.round);
    let proving: Vec<bool> = (0..goals.len()).map(|g| !refuted.contains_key(&g) && failed.get(&g).is_none_or(|f| !f.real && f.round >= round)).collect();
    let mut steps = search.cases(given, Overflow::Excluded)?;
    let start = search.start(given, Overflow::Excluded)?;
    for case in &mut steps {
        let known: Vec<T> = case.before.iter().chain(&case.after).flatten().flatten().copied().collect();
        case.given.extend(known);
    }
    let mut found = Vec::new();
    for short in [true, false] {
        search.terms.short = short;
        search.reached.clone_from(&reached);
        found = directed::Directed::new(&mut search, start.clone(), steps.clone(), proving.clone())?.offers(target)?;
        if !found.is_empty() {
            break;
        }
    }
    search.terms.short = false;
    found.retain(|wide| !search.excludes_one(&wide[0], &reached));
    let mut out: Vec<String> = Vec::new();
    for wide in &found {
        for some in [&wide[..], &wide[..1]] {
            for general in [true, false] {
                let mut names = Names::new(system);
                names.general = general;
                let texts: Option<Vec<String>> = some.iter().map(|f| written::fact(&search.terms, system, &names, f)).collect();
                let Some(Ok([text])) = texts.map(|t| <[String; 1]>::try_from(saved::merged(t))) else { continue };
                if out.contains(&text) {
                    break;
                }
                if search.outlives(&text, &reached)? {
                    out.push(text);
                    break;
                }
            }
        }
    }
    Ok(Offers::Facts(out))
}

/// One instance of a guess, by the positions at which it speaks.
struct Check {
    guess: usize,
    also: Option<(usize, u64)>,
    holds: T,
}

impl<'s, 'a> Search<'s, 'a> {
    fn new(system: &'s System<'a>, mut terms: Terms, goals: &'s [Goal<'s>], meter: &'s Meter) -> Self {
        let now = view(&terms, &system.state);
        let covers = goals
            .iter()
            .map(|g| expression(g.expr, g.line).ok().filter(|_| !g.step).and_then(|e| Cover::stated(&mut terms, system, &now, &e)))
            .collect();
        Search { system, terms, goals, meter, names: Names::new(system), covers, seeks: false, solvers: Mutex::new(Vec::new()), reached: Vec::new() }
    }
}

impl Search<'_, '_> {
    fn go(&mut self, overflow: Overflow, plan: &Plan, mut failures: BTreeMap<usize, Failure>) -> Result<Outcome, Halt> {
        let system = self.system;
        let pool = match &plan.source {
            Source::Plain => {
                let mut pool = plain::guesses(&self.terms, system);
                self.walk(FEW, &mut failures)?;
                #[cfg(test)]
                if super::BLIND.load(std::sync::atomic::Ordering::Relaxed) {
                    failures.clear();
                }
                self.unrefuted(&mut pool)?;
                pool
            }
            Source::Given(facts) => facts.clone(),
            Source::Search => {
                self.walk(MANY, &mut failures)?;
                #[cfg(test)]
                if super::BLIND.load(std::sync::atomic::Ordering::Relaxed) {
                    failures.clear();
                }
                if (0..self.goals.len()).any(|g| !self.goals[g].helper && !failures.contains_key(&g)) { self.directed(overflow, &failures)? } else { Vec::new() }
            }
        };
        let cases = self.cases(&pool, overflow)?;
        let start = self.start(&pool, overflow)?;
        let mut alive: Vec<bool> = vec![true; pool.len()];
        let mut proving: Vec<bool> = (0..self.goals.len()).map(|g| !failures.contains_key(&g)).collect();
        self.possible(&start)?;
        let mut round = 0;
        loop {
            self.settle(&start, &cases, &mut alive, &proving)?;
            let names = std::mem::take(&mut self.names);
            let broken = self.broken(&start, &cases, &alive, &proving, (plan.say != Say::Names).then_some((&names, plan.say == Say::Steps)));
            self.names = names;
            let broken = broken?;
            if broken.is_empty() {
                break;
            }
            for (g, failure) in broken {
                proving[g] = false;
                failures.insert(g, Failure { round, ..failure });
            }
            if plan.say == Say::First && failures.keys().any(|g| !self.goals[*g].helper) {
                return Ok(Outcome { failures, helpers: Vec::new(), open: BTreeSet::new(), facts: None });
            }
            round += 1;
        }
        let open = self.open(&start, &cases, &alive, &proving)?;
        let complete = failures.keys().all(|g| self.goals[*g].helper);
        let facts = if let (Some(most), true) = (plan.reduce, complete) {
            let names = std::mem::take(&mut self.names);
            let meter = Meter::new(most, self.meter.guard());
            let kept = Kept { start: &start, cases: &cases, pool: &pool, alive: &alive, proving: &proving, open: &open, meter: &meter };
            let facts = reduce::facts(self, &names, &kept);
            self.names = names;
            Some(facts?)
        } else {
            None
        };
        let helpers = pool.into_iter().zip(alive).filter(|(_, alive)| *alive).map(|(fact, _)| fact).collect();
        Ok(Outcome { failures, helpers, open, facts })
    }

    /// Whether `fact` rules out a single value of a word that counts. The next value would only ask for
    /// the next such fact.
    fn excludes_one(&self, fact: &Fact, reached: &[Env]) -> bool {
        let now = view(&self.terms, &self.system.state);
        let counts = |w: &Word| {
            let leaf = match w {
                Word::Global(name) => now.globals.get(name),
                Word::Local(role, name) => choices(self.system, &fact.who).first().and_then(|picked| now.slots[picked[*role]].locals.get(name)),
                Word::Param(_) | Word::Cell(_) | Word::Number(_) => return false,
                _ => return true,
            };
            let values: BTreeSet<u64> = leaf.iter().flat_map(|l| reached.iter().filter_map(|env| Known::get(env, l.0).map(Value::word))).collect();
            values.len() > KINDS
        };
        fact.any.iter().any(|atom| match atom {
            Atom::Compare(Order::Ne, w, Word::Number(_)) | Atom::Compare(Order::Ne, Word::Number(_), w) => counts(w),
            _ => false,
        })
    }

    /// Whether the fact that `text` writes has a meaning and is true in every state of `reached`.
    fn outlives(&mut self, text: &str, reached: &[Env]) -> Result<bool, Halt> {
        let Ok(fact) = saved::Fact::parse(text) else { return Ok(false) };
        let goal = Goal { name: text, line: 1, expr: &fact.expr, step: false, helper: true };
        let system = self.system;
        let Ok(says) = claim(system, &mut self.terms, (&system.state, None), &goal, Reading::Seen, Overflow::Wraps, Vec::new()) else { return Ok(false) };
        let mut all = vec![says.holds];
        for site in &says.overflows {
            all.push(self.terms.not(site.when));
        }
        let holds = self.terms.and(&all);
        let mut memo = Memo::new(self.terms.len());
        for env in reached {
            memo.clear();
            env.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
            let mut pick = |sort: Sort| if matches!(sort, Sort::Array(_)) { Value::Words(BTreeMap::new(), 0) } else { Value::Word(0) };
            if self.terms.value(holds, &mut memo, &mut pick).word() == 0 {
                return Ok(false);
            }
            self.meter.charge(memo.work())?;
        }
        Ok(true)
    }

    fn directed(&mut self, overflow: Overflow, failures: &BTreeMap<usize, Failure>) -> Result<Vec<Fact>, Halt> {
        let (start, steps) = (self.start(&[], overflow)?, self.cases(&[], overflow)?);
        let proving = (0..self.goals.len()).map(|g| !failures.contains_key(&g)).collect();
        self.terms.short = true;
        let found = directed::Directed::new(self, start, steps, proving).and_then(directed::Directed::facts);
        self.terms.short = false;
        found
    }

    /// An empty set of instances would make every claim hold.
    fn possible(&self, start: &Case) -> Result<(), Halt> {
        let mut z3 = self.solver()?;
        z3.reset()?;
        self.assume(&mut z3, &start.given, &mut HashSet::new())?;
        let verdict = z3.check(self.meter)?;
        self.solvers.lock().unwrap().push(z3);
        if verdict == Verdict::Unsat { Err(Halt::Failed("no parameters satisfy the model's constraints".into())) } else { Ok(()) }
    }

    /// Cells about which nothing is known: a fact proved at them holds at every cell.
    fn cells(&mut self) -> Vec<T> {
        (0..QUANTIFIED).map(|k| self.terms.fresh(&format!("cell{k}"), Sort::Scalar(Scalar::Bv(64)))).collect()
    }

    fn cases(&mut self, pool: &[Fact], overflow: Overflow) -> Result<Vec<Case>, Halt> {
        let system = self.system;
        let mut out = Vec::new();
        for step in &system.transitions {
            let built = self.terms.len();
            let mut pre = system.state.clone();
            pre.slots[step.slot].pc = self.terms.bv(16, step.from as u64);
            let mut given = step.when.clone();
            given.extend(&system.shape);
            for site in &step.sites {
                if site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded) {
                    given.push(self.terms.not(site.when));
                }
            }
            let (before, after) = (view(&self.terms, &pre), view(&self.terms, &step.next));
            let fresh = self.cells();
            let implied = self.implied();
            let mut stated = Vec::new();
            for (g, goal) in self.goals.iter().enumerate() {
                let old = (!goal.helper).then_some(&pre);
                let mut c = self.stated_by(&step.next, old, goal, Reading::Claim(Vec::new()), overflow, Vec::new())?;
                if let Some(kept) = self.covers[g].as_ref().and_then(|c| c.kept(&mut self.terms, system, &before, &after, fresh[0])) {
                    let any: Vec<T> = [kept].into_iter().chain(implied[g]).chain(c.spared.iter().map(|s| s.when)).collect();
                    c.holds = self.terms.or(&any);
                }
                stated.push(c);
            }
            let mut roots: Vec<T> = stated.iter().map(|c| c.holds).collect();
            roots.extend(stated.iter().flat_map(|c| &c.members));
            roots.extend(&given);
            for v in view(&self.terms, &step.next).arrays.values() {
                roots.extend(words(v));
            }
            roots.push(after.slots[step.slot].pc);
            roots.extend(after.slots[step.slot].locals.values().map(|l| l.0));
            let mut at: Vec<T> = self.terms.indexes(&roots).into_iter().filter(|t| self.terms.width(*t) == 64).collect();
            at.extend(system.state.slots.iter().map(|s| s.index));
            if stated.iter().any(|c| c.sought) {
                at.extend(before.slots[step.slot].locals.values().filter(|(_, shape)| *shape == super::cover::LONG).map(|l| l.0));
            }
            at.sort_unstable();
            at.dedup();
            at.truncate(40);
            at.extend(&fresh);
            let (mut known, mut members) = (Vec::new(), Vec::new());
            for (g, goal) in self.goals.iter().enumerate() {
                let count = self.covers[g].as_ref().and_then(|c| c.bound(&mut self.terms, system, &before));
                known.push(if goal.step {
                    None
                } else {
                    match claim(system, &mut self.terms, (&pre, None), goal, Reading::Assume(at.clone()), overflow, Vec::new()) {
                        Ok(c) => {
                            members.extend(c.members.into_iter().take(WITNESSES));
                            Some(count.map_or(c.holds, |count| self.terms.and(&[c.holds, count])))
                        }
                        Err(_) if goal.helper => None,
                        Err(refusal) => return Err(refusal.into()),
                    }
                });
            }
            if stated.iter().any(|c| c.sought) {
                self.seeks = true;
                let mut among: Vec<T> = self.terms.indexes(&known.iter().flatten().copied().collect::<Vec<T>>());
                among.extend(&at);
                among.extend(members);
                among.sort_unstable();
                among.dedup();
                for (c, goal) in stated.iter_mut().zip(self.goals).filter(|(c, _)| c.sought) {
                    let old = (!goal.helper).then_some(&pre);
                    *c = self.stated_by(&step.next, old, goal, Reading::Claim(among.clone()), overflow, std::mem::take(&mut c.members))?;
                }
            }
            let (mut claims, mut spilled) = (Vec::new(), Vec::new());
            for (c, goal) in stated.into_iter().zip(self.goals) {
                claims.push(Some(self.exact(c, overflow, goal, &mut given, &mut spilled)));
            }
            let (counts, tallies) = self.counted(pool, &after, &implied);
            let terms = &mut self.terms;
            out.push(Case {
                given,
                before: pool.iter().map(|g| all_instances(terms, system, &before, g, &at)).collect(),
                after: pool.iter().map(|g| shown(terms, system, Some(&before), &after, g, &fresh)).collect(),
                counts,
                tallies,
                implied,
                claims,
                known,
                spilled,
                at,
            });
            self.meter.charge((self.terms.len() - built) as u64 * BUILT)?;
        }
        Ok(out)
    }

    fn implied(&mut self) -> Vec<Option<T>> {
        let terms = &mut self.terms;
        self.covers.iter().map(|c| c.as_ref().map(|_| terms.fresh("implied", super::term::BOOL))).collect()
    }

    /// What `cover` says after a step once it is shown: its count, and each goal that follows.
    fn count(&mut self, cover: &Cover, after: &View, implied: &[Option<T>]) -> Option<T> {
        let mut all = vec![cover.bound(&mut self.terms, self.system, after)?];
        all.extend(self.covers.iter().zip(implied).filter(|(c, _)| c.as_ref().is_some_and(|c| cover.implies(c))).filter_map(|(_, t)| *t));
        Some(self.terms.and(&all))
    }

    fn counted(&mut self, pool: &[Fact], after: &View, implied: &[Option<T>]) -> (Vec<Option<T>>, Vec<Option<T>>) {
        let counts = pool.iter().map(|f| Cover::of(f).and_then(|c| self.count(c, after, implied))).collect();
        let (terms, system) = (&mut self.terms, self.system);
        (counts, self.covers.iter().map(|c| c.as_ref().and_then(|c| c.bound(terms, system, after))).collect())
    }

    /// What `goal` says of `state`. A helper fact without a meaning there does not hold.
    fn stated_by(&mut self, state: &State, old: Option<&State>, goal: &Goal<'_>, reading: Reading, overflow: Overflow, again: Vec<T>) -> Result<Claim, Halt> {
        match claim(self.system, &mut self.terms, (state, old), goal, reading, overflow, again) {
            Ok(c) => Ok(c),
            Err(_) if goal.helper => Ok(Claim { holds: self.terms.bool(false), overflows: Vec::new(), spared: Vec::new(), members: Vec::new(), sought: false }),
            Err(refusal) => Err(refusal.into()),
        }
    }

    /// Only a claim without quantifiers is evaluated just as a run would, so only that may lend the
    /// others that no state overflows in it. Of one with quantifiers each part already says nothing
    /// once it overflows.
    fn exact(&mut self, claim: Claim, overflow: Overflow, goal: &Goal<'_>, given: &mut Vec<T>, spilled: &mut Vec<Site>) -> T {
        let over: Vec<T> = claim.overflows.iter().map(|s| s.when).collect();
        let over = self.terms.or(&over);
        let fine = self.terms.not(over);
        spilled.extend(claim.spared);
        if overflow == Overflow::Excluded && !goal.helper && quantifiers(goal) == 0 {
            spilled.extend(claim.overflows);
            given.push(fine);
            return claim.holds;
        }
        self.terms.and(&[claim.holds, fine])
    }

    fn start(&mut self, pool: &[Fact], overflow: Overflow) -> Result<Case, Halt> {
        let system = self.system;
        let mut given = system.shape.clone();
        given.extend(&system.starts);
        for site in &system.start_sites {
            given.push(self.terms.not(site.when));
        }
        let (mut claims, mut spilled) = (Vec::new(), Vec::new());
        for goal in self.goals {
            claims.push(if goal.step {
                None
            } else {
                let mut c = self.stated_by(&system.init, None, goal, Reading::Claim(Vec::new()), overflow, Vec::new())?;
                if c.sought {
                    let mut among = self.terms.indexes(&[c.holds]);
                    among.extend(&c.members);
                    among.extend([self.terms.bv(64, 0), self.terms.bv(64, 1)]);
                    c = self.stated_by(&system.init, None, goal, Reading::Claim(among), overflow, c.members)?;
                }
                Some(self.exact(c, overflow, goal, &mut given, &mut spilled))
            });
        }
        let after = view(&self.terms, &system.init);
        let fresh = self.cells();
        let implied = vec![None; self.goals.len()];
        let (counts, tallies) = self.counted(pool, &after, &implied);
        let terms = &mut self.terms;
        Ok(Case {
            given,
            before: vec![None; pool.len()],
            after: pool.iter().map(|g| shown(terms, system, None, &after, g, &fresh)).collect(),
            counts,
            tallies,
            implied,
            claims,
            known: vec![None; self.goals.len()],
            spilled,
            at: fresh,
        })
    }

    pub fn solver(&self) -> Result<Solver, Halt> {
        let spare = self.solvers.lock().unwrap().pop();
        spare.map_or_else(|| Solver::start(self.meter.guard()), Ok)
    }

    fn hypotheses(&self, case: &Case, given: Vec<T>, alive: &[bool], proving: &[bool]) -> Vec<T> {
        let mut out = given;
        for (k, before) in case.before.iter().enumerate() {
            if let (true, Some(before)) = (alive[k], before) {
                out.extend(before);
            }
        }
        for (g, known) in case.known.iter().enumerate() {
            if let (true, Some(known)) = (proving[g], known) {
                out.push(*known);
            }
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|t| self.terms.as_bool(*t) != Some(true));
        out
    }

    /// What the facts that stand say of the state after, and with `all` the goals that count too.
    /// No goal that counts may rest on those.
    fn after(&self, case: &Case, alive: &[bool], proving: &[bool], all: bool) -> Vec<T> {
        let facts = (0..alive.len()).filter(|k| alive[*k]).flat_map(|k| case.says(k).iter().copied());
        let goals = case.tallies.iter().zip(proving).filter(|(_, proving)| all && **proving).filter_map(|(t, _)| *t);
        facts.chain(goals).filter(|t| self.terms.as_bool(*t) != Some(true)).collect()
    }

    fn assume(&self, z3: &mut Solver, all: &[T], declared: &mut HashSet<T>) -> Result<(), Halt> {
        let mut text = String::new();
        for t in all {
            self.terms.declare(*t, declared, &mut text);
            text.push_str(&format!("(assert {})\n", self.terms.text(*t)));
        }
        z3.send(&text)
    }

    fn refute(&self, z3: &mut Solver, any: &[T], declared: &mut HashSet<T>) -> Result<Verdict, Halt> {
        let mut text = String::new();
        for t in any {
            self.terms.declare(*t, declared, &mut text);
        }
        z3.send(&text)?;
        let parts: Vec<String> = any.iter().map(|t| format!("(not {})", self.terms.text(*t))).collect();
        z3.send(&format!("(push)\n(assert (or false {}))\n", parts.join(" ")))?;
        z3.check(self.meter)
    }

    /// The facts among `wanted` that `hypotheses` do not imply.
    fn unproved(&self, z3: &mut Solver, hypotheses: &[T], wanted: &[(usize, T)]) -> Result<BTreeSet<usize>, Halt> {
        let mut lost = BTreeSet::new();
        z3.reset()?;
        let mut declared = HashSet::new();
        self.assume(z3, hypotheses, &mut declared)?;
        let mut pending: VecDeque<Vec<(usize, T)>> = wanted.chunks(400).map(<[_]>::to_vec).collect();
        while let Some(mut batch) = pending.pop_front() {
            batch.retain(|(k, _)| !lost.contains(k));
            if batch.is_empty() {
                continue;
            }
            let terms: Vec<T> = batch.iter().map(|(_, t)| *t).collect();
            let verdict = self.refute(z3, &terms, &mut declared)?;
            match verdict {
                Verdict::Unsat => {}
                Verdict::Sat => {
                    let names: Vec<String> = terms.iter().map(|t| self.terms.text(*t)).collect();
                    let values = z3.values(&names)?;
                    let before = lost.len();
                    lost.extend(batch.iter().zip(&values).filter(|(_, v)| *v == "false").map(|((k, _), _)| *k));
                    if lost.len() == before {
                        lost.extend(batch.iter().map(|(k, _)| *k));
                    }
                    pending.push_front(batch);
                }
                Verdict::Unknown if batch.len() == 1 => {
                    lost.insert(batch[0].0);
                }
                Verdict::Unknown => {
                    let half = batch.split_off(batch.len() / 2);
                    pending.push_back(batch);
                    pending.push_back(half);
                }
            }
            z3.send("(pop)\n")?;
        }
        Ok(lost)
    }

    fn wanted(&self, case: &Case, alive: &[bool]) -> Vec<(usize, T)> {
        let mut out = Vec::new();
        for (k, after) in case.after.iter().enumerate() {
            if !alive[k] {
                continue;
            }
            for t in after.as_deref().unwrap_or_default() {
                let same = case.before[k].as_ref().is_some_and(|b| b.contains(t));
                if !same && self.terms.as_bool(*t) != Some(true) {
                    out.push((k, *t));
                }
            }
        }
        out
    }

    /// Drops guesses until those left hold at the start and across every step.
    pub fn settle(&mut self, start: &Case, cases: &[Case], alive: &mut [bool], proving: &[bool]) -> Result<(), Halt> {
        for case in cases.iter().chain([start]) {
            for (k, after) in case.after.iter().enumerate() {
                alive[k] &= after.is_some();
            }
        }
        for (k, before) in cases.iter().flat_map(|c| c.before.iter().enumerate()) {
            alive[k] &= before.is_some();
        }
        let mut all: Vec<&Case> = [start].into_iter().chain(cases).collect();
        loop {
            let next = AtomicUsize::new(0);
            let shared: &[bool] = alive;
            let this: &Self = self;
            let found: Vec<Result<BTreeSet<usize>, Halt>> = std::thread::scope(|scope| {
                let (all, next) = (&all, &next);
                let workers: Vec<_> = (0..WORKERS.min(all.len()))
                    .map(|_| {
                        scope.spawn(|| {
                            let mut z3 = this.solver()?;
                            let mut lost = BTreeSet::new();
                            while let Some(case) = all.get(next.fetch_add(1, Relaxed)) {
                                let wanted = this.wanted(case, shared);
                                if !wanted.is_empty() {
                                    let hypotheses = this.hypotheses(case, case.given.clone(), shared, proving);
                                    lost.extend(this.unproved(&mut z3, &hypotheses, &wanted)?);
                                }
                            }
                            this.solvers.lock().unwrap().push(z3);
                            Ok(lost)
                        })
                    })
                    .collect();
                workers.into_iter().map(|w| w.join().unwrap_or_else(|_| Err(Halt::Failed("a proof worker panicked".into())))).collect()
            });
            let mut lost = BTreeSet::new();
            for part in found {
                lost.extend(part?);
            }
            if lost.is_empty() {
                return Ok(());
            }
            for &k in &lost {
                alive[k] = false;
            }
            all = cases.iter().filter(|case| lost.iter().any(|k| self.matters(case, *k))).collect();
        }
    }

    /// Whether the steps of `case` were checked with the help of guess `k`.
    fn matters(&self, case: &Case, k: usize) -> bool {
        case.before[k].iter().flatten().any(|t| self.terms.as_bool(*t) != Some(true))
    }

    /// The goals that do not follow. With `names`, each says at which
    /// step, unless a claim is among them and the flag beside the names is unset.
    pub fn broken(
        &mut self,
        start: &Case,
        cases: &[Case],
        alive: &[bool],
        proving: &[bool],
        names: Option<(&Names, bool)>,
    ) -> Result<Vec<(usize, Failure)>, Halt> {
        let mut out: BTreeMap<usize, Failure> = BTreeMap::new();
        let mut at: BTreeMap<usize, usize> = BTreeMap::new();
        let mut z3 = self.solver()?;
        for (n, case) in [start].into_iter().chain(cases).enumerate() {
            let step = n.checked_sub(1).map(|k| &self.system.transitions[k]);
            let mut hypotheses = self.hypotheses(case, case.given.clone(), alive, proving);
            hypotheses.extend(self.after(case, alive, proving, false));
            let settled = self.after(case, alive, proving, true);
            z3.reset()?;
            let mut declared = HashSet::new();
            self.assume(&mut z3, &hypotheses, &mut declared)?;
            let mut order: Vec<usize> = (0..self.goals.len()).collect();
            order.sort_by_key(|g| self.covers[*g].is_none());
            let mut told = false;
            for g in order {
                let goal = &self.goals[g];
                let Some(t) = case.claims[g] else { continue };
                if !told && self.covers[g].is_none() {
                    self.assume(&mut z3, &settled, &mut declared)?;
                    told = true;
                }
                if !proving[g] || out.contains_key(&g) || self.terms.as_bool(t) == Some(true) {
                    continue;
                }
                let failure = match self.refute(&mut z3, &[t], &mut declared)? {
                    Verdict::Unsat => None,
                    Verdict::Unknown => {
                        Some(Failure { round: 0, real: false, reason: format!("z3 gave up on it{}", self.during(step)), example: None, stuck: None, values: Vec::new() })
                    }
                    Verdict::Sat => {
                        let reason = match step {
                            None => "it does not hold in every initial state".to_owned(),
                            Some(_) if goal.step => format!("a step breaks it{}", self.during(step)),
                            Some(_) => format!("it is not inductive{}", self.during(step)),
                        };
                        Some(Failure { round: 0, real: step.is_none(), reason, example: None, stuck: None, values: Vec::new() })
                    }
                };
                z3.send("(pop)\n")?;
                if let Some(failure) = failure {
                    if !failure.reason.starts_with("z3 gave up") {
                        at.insert(g, n);
                    }
                    out.insert(g, failure);
                }
            }
        }
        let abandoned = |claims: bool| !claims && out.keys().any(|g| !self.goals[*g].helper);
        if let Some((names, _)) = names.filter(|(_, claims)| !abandoned(*claims)) {
            for (g, failure) in &mut out {
                let Some((case, claim)) = at.get(g).and_then(|n: &usize| {
                    let case = if *n == 0 { start } else { &cases[*n - 1] };
                    Some((case, case.claims[*g]?))
                }) else {
                    continue;
                };
                let step = at[g].checked_sub(1).map(|k| &self.system.transitions[k]);
                let mut hypotheses = self.hypotheses(case, case.given.clone(), alive, proving);
                hypotheses.extend(self.after(case, alive, proving, self.covers[*g].is_none()));
                let system = self.system;
                failure.stuck = stuck::explain(&mut z3, &mut self.terms, system, names, self.meter, &hypotheses, &case.given, claim, step)?;
                failure.example = failure.stuck.as_ref().map(Stuck::text);
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(out.into_iter().collect())
    }

    fn during(&self, step: Option<&Transition>) -> String {
        let Some(step) = step else { return String::new() };
        let set = self.system.state.slots[step.slot].set;
        let at = &self.system.locations[set][step.from];
        format!(" across the step of `{}` at line {} (`{}`)", self.system.world.procs[set].name, at.line, at.text)
    }

    pub fn open(&mut self, start: &Case, cases: &[Case], alive: &[bool], proving: &[bool]) -> Result<BTreeSet<(u32, Kind)>, Halt> {
        let mut open: BTreeSet<(u32, Kind)> = BTreeSet::new();
        for site in &self.system.start_sites {
            open.insert((site.line, site.kind));
        }
        let mut z3 = self.solver()?;
        let system = self.system;
        let steps = system.transitions.iter().map(|s| (s.when.as_slice(), s.sites.as_slice()));
        for (case, (when, sites)) in [start].into_iter().chain(cases).zip([(system.starts.as_slice(), &[][..])].into_iter().chain(steps)) {
            if sites.is_empty() && case.spilled.is_empty() {
                continue;
            }
            let hypotheses = self.hypotheses(case, when.iter().chain(&system.shape).copied().collect(), alive, proving);
            z3.reset()?;
            let mut declared = HashSet::new();
            self.assume(&mut z3, &hypotheses, &mut declared)?;
            for site in sites.iter().chain(&case.spilled) {
                if open.contains(&(site.line, site.kind)) {
                    continue;
                }
                let safe = self.terms.not(site.when);
                match self.refute(&mut z3, &[safe], &mut declared) {
                    Ok(Verdict::Unsat) => {}
                    Ok(_) | Err(Halt::Work) => drop(open.insert((site.line, site.kind))),
                    Err(halt) => return Err(halt),
                }
                z3.send("(pop)\n")?;
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(open)
    }

    /// Runs small instances and discards every guess that a reached state contradicts.
    fn unrefuted(&mut self, pool: &mut Vec<Fact>) -> Result<(), Halt> {
        let system = self.system;
        let now = view(&self.terms, &system.state);
        let mut facts: HashMap<Option<(usize, u64)>, Vec<Check>> = HashMap::new();
        let mut kept = 0;
        let cells: Vec<T> = (0..CELLS).map(|k| self.terms.bv(64, k)).collect();
        pool.retain(|g| {
            let (places, rest): (Vec<Atom>, Vec<Atom>) = g.any.iter().cloned().partition(|a| matches!(a, Atom::Here(_, _, false)));
            let bare = Fact { any: rest, ..g.clone() };
            let Some(all) = all_instances(&mut self.terms, system, &now, &bare, &cells) else { return false };
            if all.iter().all(|t| self.terms.as_bool(*t) == Some(true)) {
                return false;
            }
            let picks = choices(system, &g.who);
            let each = all.len() / picks.len().max(1);
            for (n, holds) in all.into_iter().enumerate() {
                let mut at = places.iter().filter_map(|a| if let Atom::Here(role, at, _) = a { Some((picks[n / each][*role], *at)) } else { None });
                let first = at.next();
                facts.entry(first).or_default().push(Check { guess: kept, also: at.next(), holds });
            }
            kept += 1;
            true
        });
        let mut keep = vec![true; kept];
        let mut memo = Memo::new(self.terms.len());
        let mut pick = |sort: Sort| match sort {
            Sort::Array(_) => Value::Words(BTreeMap::new(), 0),
            Sort::Scalar(_) => Value::Word(0),
        };
        for env in &self.reached {
            memo.clear();
            env.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
            let places: Vec<u64> = system.state.slots.iter().map(|s| Known::get(env, s.pc).map_or(0, Value::word)).collect();
            let mut apply = |checks: Option<&Vec<Check>>| {
                for fact in checks.into_iter().flatten() {
                    let here = fact.also.is_none_or(|(slot, at)| places[slot] == at);
                    if keep[fact.guess] && here && self.terms.value(fact.holds, &mut memo, &mut pick).word() == 0 {
                        keep[fact.guess] = false;
                    }
                }
            };
            apply(facts.get(&None));
            for (slot, at) in places.iter().enumerate() {
                apply(facts.get(&Some((slot, *at))));
            }
            self.meter.charge(memo.work())?;
        }
        let mut k = 0;
        pool.retain(|_| {
            k += 1;
            keep[k - 1]
        });
        Ok(())
    }

    fn reached(&self, env: &Env) -> String {
        let mut known = env.clone();
        let lines = stuck::state(&self.terms, self.system, &self.names, &mut |t| self.terms.value(t, &mut known, &mut |_| Value::Word(0)).word());
        format!("    the state\n        {}", lines.join("\n        "))
    }
}
