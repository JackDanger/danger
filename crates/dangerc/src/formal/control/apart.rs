//! Claims whose state never meets are proved apart, several at a time: none spends the work of another,
//! and none carries the facts of another. Each group is proved in full, so a wrong split costs time or a
//! proof, and never makes one.

use std::collections::{BTreeMap, BTreeSet};

use super::eval::{Reading, Val};
use super::facts::Keys;
use super::infer::{self, val_terms, Goal};
use super::saved::{Fact, Seeds};
use super::steps::{self, System};
use super::term::{Terms, T};
use super::{Attempts, ByClaim, Effort, Halt, Job, Outright, Overflow, Report, SPENT};
use crate::formal::Finding;

/// The most groups that are proved at a time.
const ABREAST: usize = 4;

type Prove = for<'a, 'b> fn(&mut Attempts<'a, 'b>) -> Result<Report, Halt>;

/// A part of the state, the same for each process of a set.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    Shared(String),
    Local(usize, String),
    /// Where the processes of a set are, which every claim about them may use.
    Place(usize),
}

struct Parts {
    of: BTreeMap<T, Part>,
    /// What decides the next value of each part.
    from: BTreeMap<Part, BTreeSet<Part>>,
}

impl Parts {
    fn new(terms: &Terms, system: &System<'_>) -> Self {
        let mut of = BTreeMap::new();
        let mut leaves = |v: &Val, part: Part| {
            let mut all = Vec::new();
            val_terms(v, &mut all);
            of.extend(all.into_iter().flat_map(|t| terms.free(t)).map(|t| (t, part.clone())));
        };
        for (name, v) in &system.state.globals {
            leaves(v, Part::Shared(name.clone()));
        }
        for slot in &system.state.slots {
            for (name, v) in &slot.locals {
                leaves(v, Part::Local(slot.set, name.clone()));
            }
        }
        for slot in &system.state.slots {
            of.extend(terms.free(slot.pc).into_iter().map(|t| (t, Part::Place(slot.set))));
        }
        let mut parts = Parts { of, from: BTreeMap::new() };
        for step in system.transitions.iter().chain(&system.mirrored) {
            let set = system.state.slots[step.slot].set;
            let mut guard = parts.read(terms, &step.when);
            guard.insert(Part::Place(set));
            let mut changes = Vec::new();
            for (name, v) in &step.next.globals {
                if system.state.globals.get(name) != Some(v) {
                    changes.push((Part::Shared(name.clone()), v));
                }
            }
            for (was, now) in system.state.slots.iter().zip(&step.next.slots) {
                changes.extend(now.locals.iter().filter(|(name, v)| was.locals.get(*name) != Some(v)).map(|(name, v)| (Part::Local(now.set, name.clone()), v)));
            }
            for (part, v) in changes {
                let mut all = Vec::new();
                val_terms(v, &mut all);
                let mut from = parts.read(terms, &all);
                from.extend(guard.iter().cloned());
                parts.from.entry(part).or_default().extend(from);
            }
            guard.extend(parts.read(terms, &[step.next.slots[step.slot].pc]));
            parts.from.entry(Part::Place(set)).or_default().extend(guard);
        }
        parts
    }

    fn read(&self, terms: &Terms, all: &[T]) -> BTreeSet<Part> {
        all.iter().flat_map(|t| terms.free(*t)).filter_map(|t| self.of.get(&t).cloned()).collect()
    }

    /// All that the parts of `from` may ever depend on, but for where processes are.
    fn cone(&self, from: BTreeSet<Part>) -> BTreeSet<Part> {
        let (mut out, mut left) = (from.clone(), from.into_iter().collect::<Vec<_>>());
        while let Some(part) = left.pop() {
            for more in self.from.get(&part).into_iter().flatten() {
                if out.insert(more.clone()) {
                    left.push(more.clone());
                }
            }
        }
        out.retain(|p| !matches!(p, Part::Place(_)));
        out
    }

    /// The state that `goal` reads itself, or nothing if that cannot be read off.
    fn read_by(&self, system: &System<'_>, terms: &mut Terms, goal: &Goal<'_>) -> Option<BTreeSet<Part>> {
        let old = goal.step.then_some(&system.state);
        let c = infer::claim(system, terms, (&system.state, old), goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])).ok()?;
        let all: Vec<T> = [c.holds].into_iter().chain(c.overflows.iter().chain(&c.panics).chain(&c.spared).map(|s| s.when)).collect();
        Some(self.read(terms, &all))
    }

    /// The state that `goal` rests on, or nothing if that cannot be read off.
    fn about(&self, system: &System<'_>, terms: &mut Terms, goal: &Goal<'_>) -> Option<BTreeSet<Part>> {
        Some(self.cone(self.read_by(system, terms, goal)?)).filter(|cone| !cone.is_empty())
    }
}

/// The claims of a group, by place, and the saved facts about its state.
struct Group {
    goals: Vec<usize>,
    facts: Vec<Fact>,
}

/// The claims that share no state, apart, or nothing if some claim cannot be told from the others.
fn groups(all: &Attempts<'_, '_>) -> Option<Vec<Group>> {
    // Claims that share state in a program of one size share it in all, and one size is quick to look at.
    let held: Vec<String> = all.job.seeds.iter().flat_map(|s| s.held.iter().cloned()).collect();
    if is_one(all, &held)? {
        return None;
    }
    if !held.is_empty() {
        grouped(all, &held)?;
    }
    grouped(all, &[])
}

/// Whether the claims belong together by what they read themselves, which takes no step to see.
fn is_one(all: &Attempts<'_, '_>, pinned: &[String]) -> Option<bool> {
    let Job { program, selected, seeds, .. } = *all.job;
    let mut terms = Terms::default();
    let asked = all.asked(seeds);
    let system = steps::still(&steps::Setup { program, selected, unlimited: false, pinned, offsets: &all.offsets, witnesses: false, promise: None, asked: &asked, facts: super::worded(program, seeds), most: None, ordered: false }, &mut terms).ok()?;
    let parts = Parts::new(&terms, &system);
    let mut groups: Vec<(BTreeSet<Part>, BTreeSet<&str>)> = Vec::new();
    for goal in &all.goals {
        let mut mine = parts.read_by(&system, &mut terms, goal)?;
        // Where processes are is no part that ties claims together.
        mine.retain(|p| !matches!(p, Part::Place(_)));
        let mut names: BTreeSet<&str> = goal.by.into_iter().flatten().map(String::as_str).chain([goal.name]).collect();
        let (met, rest): (Vec<_>, Vec<_>) = groups.into_iter().partition(|(theirs, named)| !theirs.is_disjoint(&mine) || !named.is_disjoint(&names));
        groups = rest;
        for (theirs, named) in met {
            mine.extend(theirs);
            names.extend(named);
        }
        groups.push((mine, names));
    }
    Some(groups.len() < 2)
}

/// These, with the model's values for the params in `pinned`.
fn grouped(all: &Attempts<'_, '_>, pinned: &[String]) -> Option<Vec<Group>> {
    let Job { program, selected, seeds, .. } = *all.job;
    let mut terms = Terms::default();
    let asked = all.asked(seeds);
    let system = steps::build(&steps::Setup { program, selected, unlimited: false, pinned, offsets: &all.offsets, witnesses: false, promise: None, asked: &asked, facts: super::worded(program, seeds), most: None, ordered: false }, &mut terms).ok()?;
    let parts = Parts::new(&terms, &system);
    let mut groups: Vec<(BTreeSet<Part>, BTreeSet<&str>, Group)> = Vec::new();
    for (g, goal) in all.goals.iter().enumerate() {
        let mut cone = parts.about(&system, &mut terms, goal)?;
        let mut names: BTreeSet<&str> = goal.by.into_iter().flatten().map(String::as_str).chain([goal.name]).collect();
        let mut goals = vec![g];
        let (met, rest): (Vec<_>, Vec<_>) = groups.into_iter().partition(|(theirs, named, _)| !theirs.is_disjoint(&cone) || !named.is_disjoint(&names));
        groups = rest;
        for (theirs, named, group) in met {
            cone.extend(theirs);
            names.extend(named);
            goals.extend(group.goals);
        }
        goals.sort_unstable();
        groups.push((cone, names, Group { goals, facts: Vec::new() }));
    }
    if groups.len() < 2 {
        return None;
    }
    groups.sort_by_key(|(.., group)| group.goals[0]);
    for fact in seeds.iter().flat_map(|s| &s.facts) {
        let goal = Goal { name: &fact.text, line: fact.line, expr: &fact.expr, step: false, lemma: false, helper: true, given: false, by: None, pre_all: false };
        let about = parts.about(&system, &mut terms, &goal);
        let met: Vec<usize> = (0..groups.len()).filter(|k| about.as_ref().is_none_or(|a| !a.is_disjoint(&groups[*k].0))).collect();
        for k in if met.is_empty() { vec![0] } else { met } {
            groups[k].2.facts.push(fact.clone());
        }
    }
    Some(groups.into_iter().map(|(.., group)| group).collect())
}

/// The claims that are proved apart, by name.
#[cfg(test)]
pub(super) fn names(job: &Job<'_>) -> Vec<Vec<String>> {
    let all = Attempts::new(job).ok().unwrap();
    let names = |g: Group| g.goals.iter().map(|g| all.goals[*g].name.to_owned()).collect();
    groups(&all).into_iter().flatten().map(names).collect()
}

/// Whether no step is needed to see that all claims belong together.
#[cfg(test)]
pub(super) fn at_a_glance(job: &Job<'_>) -> bool {
    is_one(&Attempts::new(job).ok().unwrap(), &[]) != Some(false)
}

/// What `prove` says of each group of claims, put together, or nothing if all of them belong together.
pub(super) fn search(all: &mut Attempts<'_, '_>, prove: Prove) -> Option<Result<Report, Halt>> {
    let suggested = all.job.seeds.is_some_and(|s| s.facts.iter().any(|f| f.tried));
    if all.goals.len() < 2 || all.ordered || suggested || all.job.search == Effort::Quick {
        return None;
    }
    let groups = groups(all)?;
    if super::solver::tracing() {
        let names = |g: &Group| g.goals.iter().map(|g| all.goals[*g].name).collect::<Vec<_>>().join(" and ");
        eprintln!("danger prove: proved apart: {}", groups.iter().map(names).collect::<Vec<_>>().join("; "));
    }
    let mut said = Vec::new();
    for some in groups.chunks(ABREAST) {
        let of: &Attempts<'_, '_> = all;
        said.extend(super::side_by_side(some, |group| one(of, group, prove)));
    }
    Some(joined(all, &groups, said))
}

/// What came of one group: the report, and what later attempts may use of it.
struct Said {
    report: Result<Report, Halt>,
    refuted: BTreeMap<usize, infer::Failure>,
    helpers: Vec<super::facts::Fact>,
    outright: Vec<Outright>,
    ordered: bool,
    tired: bool,
}

fn one(all: &Attempts<'_, '_>, group: &Group, prove: Prove) -> Said {
    let goals: Vec<Goal<'_>> = group.goals.iter().map(|g| all.goals[*g]).collect();
    let seeds = all.job.seeds.map(|s| {
        let held = if s.apart.is_empty() { s.held.clone() } else { goals.iter().filter_map(|g| s.apart.get(g.name)).flatten().cloned().collect() };
        Seeds { facts: group.facts.clone(), held, ..s.clone() }
    });
    let job = Job { seeds: seeds.as_ref(), ..*all.job };
    let mut own = Attempts::with(&job, goals, all);
    let report = prove(&mut own);
    Said { report, refuted: own.refuted, helpers: own.helpers, outright: own.outright, ordered: own.ordered, tired: own.tired }
}

fn joined(all: &mut Attempts<'_, '_>, groups: &[Group], said: Vec<Said>) -> Result<Report, Halt> {
    let mut out = Report { proved: true, facts: all.job.reduce.map(|_| ByClaim::new()), ..Report::default() };
    let mut findings: BTreeMap<usize, Finding> = BTreeMap::new();
    let mut others: Vec<Finding> = Vec::new();
    let mut fates = BTreeMap::new();
    let ordered = said.iter().any(|s| s.ordered);
    let covered = said.iter().all(|s| s.ordered == ordered);
    let mut outright: Option<Outright> = covered.then(|| Outright { until: false, held: Vec::new(), ordered, facts: BTreeSet::new() });
    all.ordered = ordered;
    for (group, said) in groups.iter().zip(said) {
        let report = match said.report {
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(halt) => {
                let cause = matches!(halt, Halt::Work).then_some(danger_rt::claims::Cause::WorkLimit);
                let reason = if let Halt::Failed(reason) = halt { reason } else { SPENT.into() };
                let goals = group.goals.iter().map(|g| super::unsettled(all.job, &all.goals[*g], &reason, cause)).collect();
                Report { findings: goals, ..Report::default() }
            }
            Ok(report) => report,
        };
        let mut rest = report.findings.into_iter();
        findings.extend(group.goals.iter().copied().zip(rest.by_ref()));
        others.extend(rest);
        all.refuted.extend(said.refuted.into_iter().filter_map(|(g, f)| Some((*group.goals.get(g)?, f))));
        all.helpers.extend(said.helpers);
        all.tired |= said.tired;
        outright = outright.zip(said.outright.into_iter().next()).map(|(mut sum, one)| {
            sum.until |= one.until;
            sum.held.extend(one.held);
            sum.facts.extend(one.facts);
            sum
        });
        out.proved &= report.proved;
        out.broken |= report.broken;
        out.more |= report.more;
        match (out.facts.as_mut(), report.facts) {
            (Some(sum), Some(facts)) => sum.extend(facts),
            _ => out.facts = None,
        }
        out.unsaved = out.unsaved.or(report.unsaved);
        out.offer = out.offer.or(report.offer);
        out.next = out.next.or(report.next);
        out.refused.extend(report.refused);
        for g in &group.goals {
            out.holds.insert(all.goals[*g].name.to_owned(), report.held.clone());
        }
        out.held.extend(report.held);
        for (fact, fate) in report.fates {
            fates.entry(fact.text.clone()).or_insert((fact, fate));
        }
    }
    let mut known: Vec<String> = Vec::new();
    others.retain(|f| {
        let new = !known.contains(&f.message);
        known.push(f.message.clone());
        new
    });
    out.held.sort_unstable();
    out.held.dedup();
    out.findings = findings.into_values().chain(others).collect();
    out.fates = all.job.seeds.iter().flat_map(|s| &s.facts).filter_map(|f| fates.remove(&f.text)).collect();
    out.fates.extend(fates.into_values());
    out.facts = out.facts.filter(|_| out.proved);
    all.outright.extend(outright.filter(|_| out.proved));
    Ok(out)
}
