//! Proves that `P leads_to Q`, and `P leads_to Q within K`, hold in runs of every length.
//!
//! Without a bound the proof is a measure of what is left to do, see [`super::infer::eventual`].
//!
//! With one, the steps count how long the oldest `P` waits for its `Q`. That the count stays at `K` or below is
//! an invariant like any other. With it, some process has to be able to step whenever one waits, or a
//! run could end there. No fairness is assumed, as `within` counts the steps of every process.

use super::super::{claims, Arithmetic, Finding, Severity};
use super::eval::{Eval, State, Ty, Val, World};
use super::facts::Fact;
use super::infer::{Goal, Source};
use super::saved::Seeds;
use super::solver::{Halt, Meter};
use super::steps::LATE;
use super::syntax::{refuse, Result as Parsed};
use super::term::{Terms, T};
use super::{Attempts, Job, Outright, Overflow, Plan, Say, TRYING};
use crate::ast::{Proc, Program, Property, Temporal, Tokens};
use crate::lexer::{lex, render, Token};
use danger_rt::claims::Kind;

/// The process that a promise to each of a set speaks of.
pub const ME: &str = "__me";

/// A range this short is proved for one after the other of its members.
const FEW: u64 = 6;

/// The work on a promise without a bound. The examples need at most half of it.
const MOST: u64 = 10 * TRYING;
/// The part of it that an attempt has after one that spent all of it.
const TIRED: u64 = 8;
/// An attempt that holds fewer sizes has this many times the work of the one that holds the most, if that succeeds, and
/// at least [`ENOUGH`]. Of the examples, those that succeed take 1.2 times at most.
const MORE: u64 = 2;
const ENOUGH: u64 = 2 * TRYING;
/// How long an attempt that is known already may take to say so.
const KNOWN: std::time::Duration = std::time::Duration::from_millis(50);

/// What the steps count.
#[derive(Clone, Debug)]
pub struct Promise {
    /// What asks for an answer. Without it, every state does.
    pub asks: Option<Tokens>,
    pub answers: Tokens,
    /// Only the first answer counts.
    pub once: bool,
    /// Without one, the steps only keep whether an answer is due.
    pub limit: Option<Tokens>,
    pub line: u32,
    /// The sets of which [`ME`] is a member.
    pub mine: Vec<String>,
    /// `within K ticks`: only the steps of an `idle` process, the clock's ticks, count.
    pub ticks: bool,
    /// `decreases E1, E2, ..`: the measure the claim gives, tried before any that the prover looks for.
    pub measure: Vec<Tokens>,
}

impl Promise {
    /// The count after a step, given that of the state before it, or the first count.
    /// `tick` says whether the step is one of an `idle` process.
    pub fn late(&self, world: &World, terms: &mut Terms, state: &State, before: Option<T>, tick: bool) -> Parsed<T> {
        let answered = self.holds(world, terms, state, &self.answers)?;
        let asked = match &self.asks {
            _ if self.once && before.is_some() => terms.bool(false),
            Some(asks) => self.holds(world, terms, state, asks)?,
            None => terms.bool(true),
        };
        let (zero, one) = (terms.bv(64, 0), terms.bv(64, 1));
        let fresh = terms.ite(asked, one, zero);
        let waiting = match before {
            None => fresh,
            Some(before) => {
                let idle = terms.eq(before, zero);
                let more = match self.limit {
                    Some(_) if self.ticks && !tick => before,
                    Some(_) => terms.bin("bvadd", before, one),
                    None => one,
                };
                terms.ite(idle, fresh, more)
            }
        };
        let clear = match (self.ticks && tick, before, &self.limit) {
            (true, Some(before), Some(_)) => {
                let cap = self.limit_term(world, terms, state)?;
                let is_idle = terms.eq(before, zero);
                let not_idle = terms.not(is_idle);
                let exceeded = terms.cmp("bvugt", before, cap);
                let over_tick = terms.and(&[not_idle, exceeded]);
                let not_over = terms.not(over_tick);
                terms.and(&[answered, not_over])
            }
            _ => answered,
        };
        Ok(terms.ite(clear, zero, waiting))
    }

    fn limit_term(&self, world: &World, terms: &mut Terms, state: &State) -> Parsed<T> {
        let Some(limit) = &self.limit else {
            return refuse(self.line, "a missing tick bound");
        };
        let mut e = Eval::new(world, terms, state.clone());
        let v = e.typed_tokens(limit, &Ty::Int(64, false), self.line)?;
        let fails: Vec<T> = e.sites.iter().chain(&e.risks).map(|s| s.when).collect();
        if e.drawn
            || e.partial
            || e.sought
            || !e.facts.is_empty()
            || !e.skolems.is_empty()
            || e.terms.as_bool(e.assumed) != Some(true)
            || fails.iter().any(|t| e.terms.as_bool(*t) != Some(false))
        {
            return refuse(self.line, "a bound on ticks whose evaluation may fail");
        }
        match v {
            Val::Int { signed: false, t } => Ok(t),
            _ => refuse(self.line, format!("the bound `{}`, which is not an unsigned integer", render(limit))),
        }
    }

    /// Whether `state` satisfies a predicate, exactly: both answers count here.
    pub(super) fn holds(&self, world: &World, terms: &mut Terms, state: &State, tokens: &Tokens) -> Parsed<T> {
        let mut e = Eval::new(world, terms, state.clone());
        let v = e.tokens(tokens, self.line)?;
        let holds = e.truth(v, self.line)?;
        let fails: Vec<T> = e.sites.iter().chain(&e.risks).map(|s| s.when).collect();
        if e.drawn
            || e.partial
            || e.sought
            || !e.facts.is_empty()
            || !e.skolems.is_empty()
            || e.terms.as_bool(e.assumed) != Some(true)
            || fails.iter().any(|t| e.terms.as_bool(*t) != Some(false))
        {
            return refuse(self.line, "a bound on steps between predicates whose evaluation may fail");
        }
        Ok(holds)
    }

    /// The value of one entry of the given measure in `state`: an unsigned integer whose evaluation cannot fail.
    pub(super) fn counts(&self, world: &World, terms: &mut Terms, state: &State, tokens: &Tokens) -> Parsed<T> {
        let line = tokens.first().map_or(self.line, |t| t.line);
        let mut e = Eval::new(world, terms, state.clone());
        let v = e.tokens(tokens, line)?;
        // A measure that wraps is still a number of the state's: that no step raises it while the answer is
        // due, and some helper lowers it, is all that the proof asks of it. Whatever else may fail has no value.
        let wraps = |s: &&super::eval::Site| s.kind == super::eval::Kind::Overflow;
        let fails: Vec<T> = e.sites.iter().chain(&e.risks).filter(|s| !wraps(s)).map(|s| s.when).collect();
        if e.drawn
            || e.partial
            || e.sought
            || !e.facts.is_empty()
            || !e.skolems.is_empty()
            || e.terms.as_bool(e.assumed) != Some(true)
            || fails.iter().any(|t| e.terms.as_bool(*t) != Some(false))
        {
            return refuse(line, "a measure whose evaluation may fail other than by wrapping");
        }
        match v {
            Val::Int { signed: false, t } => Ok(t),
            _ => refuse(line, format!("the measure `{}`, which is not an unsigned integer", render(tokens))),
        }
    }

    pub fn limit(&self, world: &World, terms: &mut Terms, state: &State) -> Parsed<Option<u64>> {
        let Some(limit) = &self.limit else { return Ok(None) };
        let mut e = Eval::new(world, terms, state.clone());
        let v = e.typed_tokens(limit, &Ty::Int(64, false), self.line);
        Ok(v.ok().and_then(|v| if let Val::Int { t, .. } = v { e.terms.as_bv(t) } else { None }))
    }
}

fn promise(formula: &Temporal, limit: Option<Tokens>, line: u32) -> Option<Promise> {
    let (asks, answers, once) = match formula {
        Temporal::LeadsTo { p, q } => (Some(p.clone()), q.clone(), false),
        Temporal::AlwaysEventually { p } => (None, p.clone(), false),
        Temporal::Eventually { p } => (None, p.clone(), true),
        _ => return None,
    };
    Some(Promise { asks, answers, once, limit, line, mine: Vec::new(), ticks: false, measure: Vec::new() })
}

/// What `property` counts, and the claim that the count stays within its limit and never wraps.
fn counted(property: &Property) -> Option<(Promise, Tokens)> {
    let (formula, steps, ticks) = match &property.formula {
        Temporal::Within { formula, steps } => (formula, steps, false),
        Temporal::WithinTicks { formula, ticks } => (formula, ticks, true),
        _ => return None,
    };
    if property.forall.is_some() {
        return None;
    }
    let line = property.formula.parts().first().and_then(|p| p.first()).map_or(1, |t| t.line);
    let mut promise = promise(formula, Some(steps.clone()), line)?;
    promise.ticks = ticks;
    // The count is 1 in the state that asks, and each tick adds one: K ticks may pass unanswered.
    let most = if ticks { format!("({}) as u64 + 1", render(steps)) } else { format!("({}) as u64", render(steps)) };
    let mut claim = lex(&format!("{LATE} <= {most} && {LATE} < {}", u64::MAX)).ok()?;
    claim.iter_mut().for_each(|t| t.line = line);
    Some((promise, claim))
}

/// What to say of each `property` with a bound on its steps, given what became of the other claims.
/// The count is of the steps of `--fine`, whichever ones those claims were proved with. Those for which
/// the search ran out of work come beside.
pub(super) fn settle(job: &Job<'_>, findings: &[Finding], facts: &[Fact], outright: &[Outright]) -> (Vec<Finding>, super::saved::Open) {
    let outer_seeds = job.seeds;
    let (mut out, mut open) = eventually(job, findings, facts, outright);
    let bounded = |p: &&Property| matches!(p.formula, Temporal::Within { .. } | Temporal::WithinTicks { .. });
    let (promises, uncounted): (Vec<_>, Vec<_>) = job.program.properties.iter().filter(bounded).map(|p| (p, counted(p))).partition(|(_, c)| c.is_some());
    let said = |out: &[Finding], p: &Property| out.iter().any(|f| f.subject.as_ref().is_some_and(|s| s.id == p.name) && f.certificate.is_none());
    for (p, _) in uncounted {
        if !said(&out, p) {
            out.extend(declined(job, [p], "the prover counts the steps to an answer only for a promise that is not to each of a set", None));
        }
    }
    let promises: Vec<_> = promises.into_iter().filter_map(|(p, c)| Some((p, c?))).collect();
    if promises.is_empty() {
        return (out, open);
    }
    let mut fine = job.program.clone();
    crate::moments::defer(&mut fine);
    let job = Job { program: &fine, seeds: None, reduce: None, ..*job };
    let all = match Attempts::new(&job) {
        Ok(all) => all,
        Err(halt) => {
            for (p, _) in &promises {
                if !said(&out, p) {
                    out.extend(declined(&job, [*p], &reason(&halt), cause(&halt)));
                }
            }
            return (out, open);
        }
    };
    let proved = |name: &str| findings.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.invariant == name);
    for (property, (promise, claim)) in &promises {
        if said(&out, property) {
            // It does not come at last: no count of the steps to it makes it a proof.
            continue;
        }
        let bound = one(&all, property, promise, claim, &proved);
        let unbound = || {
            let what = if promise.ticks { "ticks" } else { "steps" };
            let why = format!("no invariant found shows that the count of {what} while the answer is due stays within the bound");
            declined(&job, [*property], &why, None)
        };
        if !promise.ticks {
            match bound {
                Some(bound) => out.push(bound),
                None => out.extend(unbound()),
            }
            continue;
        }
        // A bound on ticks says nothing of the steps between them: the answer must come at last as
        // well, which `eventually` proved or did not.
        let inner = out.iter().position(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == property.name));
        match (inner, bound) {
            (Some(k), Some(bound)) => {
                let ticks = match &property.formula {
                    Temporal::WithinTicks { ticks, .. } => render(ticks),
                    _ => String::new(),
                };
                if let (Some(whole), Some(other)) = (out[k].certificate.as_mut(), bound.certificate) {
                    whole.outlives_panics &= other.outlives_panics;
                    if whole.arithmetic == Arithmetic::Wraps {
                        whole.arithmetic = other.arithmetic;
                    }
                    for (name, scope) in other.params {
                        if matches!(scope, super::super::ParamScope::Only(_)) {
                            if let Some((_, existing)) = whole.params.iter_mut().find(|(n, _)| n == &name) {
                                *existing = scope;
                            } else {
                                whole.params.push((name, scope));
                            }
                        }
                    }
                    for g in other.given {
                        if !whole.given.contains(&g) {
                            whole.given.push(g);
                        }
                    }
                    for a in other.assumptions {
                        if !whole.assumptions.contains(&a) {
                            whole.assumptions.push(a);
                        }
                    }
                    for b in other.bounds {
                        if !whole.bounds.contains(&b) {
                            whole.bounds.push(b);
                        }
                    }
                    let held: Vec<String> = whole
                        .params
                        .iter()
                        .filter(|(_, scope)| matches!(scope, super::super::ParamScope::Only(_)))
                        .map(|(name, _)| name.clone())
                        .collect();
                    if !held.is_empty() && held.iter().any(|p| !outer_seeds.is_some_and(|s| s.held.contains(p))) {
                        open.insert(property.name.clone(), held);
                    }
                }
                let at_last = out[k].message.split_once(": ").map_or(String::new(), |(_, m)| m.to_owned());
                let within = bound.message.split_once(": ").map_or(String::new(), |(_, m)| m.to_owned());
                out[k].message = format!("`{}`: it comes at last, {at_last}; and within {ticks} ticks, {within}", property.name);
            }
            (Some(k), None) => {
                drop(out.remove(k));
                open.remove(&property.name);
                out.extend(unbound());
            }
            _ => {}
        }
    }
    (out, open)
}

/// What to say of each `property` with no bound, if weak fairness is enough for it. A check does not look
/// again for what a file says is open.
fn eventually(job: &Job<'_>, findings: &[Finding], facts: &[Fact], outright: &[Outright]) -> (Vec<Finding>, super::saved::Open) {
    let check = job.reduce.is_none();
    let seeds = job.seeds;
    let open = |p: &&Property| check && seeds.is_some_and(|s| s.open.get(&p.name).is_some_and(Vec::is_empty));
    let unless_of = |p: &Property| check.then(|| seeds.and_then(|s| s.open.get(&p.name)).map(Vec::as_slice).filter(|u| !u.is_empty())).flatten();
    let line = |p: &Property| p.formula.parts().first().and_then(|p| p.first()).map_or(1, |t| t.line);
    let inner = |p: &Property| {
        let promise = match &p.formula {
            Temporal::WithinTicks { formula, .. } => promise(formula, None, line(p)),
            other => promise(other, None, line(p)),
        };
        promise.map(|promise| Promise { measure: p.decreases.clone(), ..promise })
    };
    let promises: Vec<_> = job.program.properties.iter().filter(|p| !open(p)).filter_map(|p| Some((p, inner(p)?))).collect();
    if promises.is_empty() {
        return (Vec::new(), super::saved::Open::new());
    }
    // A liveness claim that the prover does not attempt is said to be open, with the reason: it is never left out.
    if let Some(p) = job.program.procs.iter().find(|p| p.may_panic) {
        let why = format!("the prover does not follow `#[may_panic]` on `{}`, whose panic ends the process and not the run", p.name);
        return (declined(job, promises.iter().map(|(p, _)| *p), &why, None), super::saved::Open::new());
    }
    let orig = job.program;
    let mut fair = job.program.clone();
    crate::moments::part(&mut fair);
    let job = Job { program: &fair, seeds: None, reduce: None, ..*job };
    let mut all = match Attempts::new(&job) {
        Ok(all) => all,
        Err(halt) => return (declined(&job, promises.iter().map(|(p, _)| *p), &reason(&halt), cause(&halt)), super::saved::Open::new()),
    };
    all.helpers = facts.to_vec();
    if !fair.fair && crate::moments::alike(orig, &fair) {
        all.outright = outright.to_vec();
    }
    let proved = |name: &str| findings.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.invariant == name);
    let unwrapped = findings.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.arithmetic != Arithmetic::Wraps);
    let record_open = |open: &mut super::saved::Open, property: &Property, found: &Finding| {
        let held: Vec<String> = found
            .certificate
            .as_ref()
            .into_iter()
            .flat_map(|c| &c.params)
            .filter(|(_, scope)| matches!(scope, super::super::ParamScope::Only(_)))
            .map(|(name, _)| name.clone())
            .collect();
        if !held.is_empty() && held.iter().any(|p| !seeds.is_some_and(|s| s.held.contains(p))) {
            open.insert(property.name.clone(), held);
        } else {
            open.remove(&property.name);
        }
    };
    let (mut out, mut open) = (Vec::new(), super::saved::Open::new());
    let mut retry_ordered = Vec::new();
    let proved_goal = |g: &Goal<'_>| {
        findings.iter().any(|f| {
            f.severity == Severity::Pass
                && (f.certificate.as_ref().is_some_and(|c| c.invariant == g.name)
                    || (g.lemma && f.analysis == "lemma" && f.message.starts_with(&format!("lemma `{}`:", g.name))))
        })
    };
    let already_given = |g: &Goal<'_>| {
        g.given
            || findings.iter().any(|f| {
                f.severity == Severity::Info
                    && (f.message.starts_with(&format!("lemma `{}`:", g.name))
                        || f.message.starts_with(&format!("invariant `{}`:", g.name))
                        || f.message.starts_with(&format!("transition `{}`:", g.name)))
            })
    };
    let unproved = |g: &Goal<'_>| !proved_goal(g) && !already_given(g);
    let assumed = assumed(&all, job.spare, &unproved);
    let conditional = |mut found: Finding| -> Finding {
        if let Some(c) = found.certificate.as_mut().filter(|_| !assumed.is_empty() && !found.message.ends_with(HELD)) {
            let extra: Vec<String> = assumed.iter().filter(|a| !c.given.contains(a)).cloned().collect();
            c.given.extend(extra);
            found.message = format!("{}, given {}, which {} not proved", found.message, assumed.iter().map(|a| format!("`{a}`")).collect::<Vec<_>>().join(", "), if assumed.len() == 1 { "is" } else { "are" });
        }
        found
    };
    for (property, promise) in promises {
        match at_last(&all, property, &promise, seeds, unless_of(property), (unwrapped, !check), &proved, &unproved) {
            Ok(Some(found)) => {
                let found = conditional(found);
                record_open(&mut open, property, &found);
                out.push(found);
            }
            Ok(None) => retry_ordered.push((property, promise, Halt::Failed(UNSHOWN.to_owned()))),
            Err(Halt::Work) => {
                open.insert(property.name.clone(), Vec::new());
                retry_ordered.push((property, promise, Halt::Work));
            }
            Err(Halt::Failed(why)) => retry_ordered.push((property, promise, Halt::Failed(why))),
            Err(halt) => out.extend(declined(&job, [property], &reason(&halt), cause(&halt))),
        }
    }
    let again = !retry_ordered.is_empty() && !job.spare && super::mail::in_order(&fair);
    if again {
        all.ordered = true;
    }
    for (property, promise, first) in retry_ordered {
        let halt = if !again {
            first
        } else {
            match at_last(&all, property, &promise, seeds, unless_of(property), (unwrapped, !check), &proved, &unproved) {
                Ok(Some(found)) => {
                    let found = conditional(found);
                    record_open(&mut open, property, &found);
                    out.push(found);
                    continue;
                }
                Err(Halt::Work) => {
                    open.insert(property.name.clone(), Vec::new());
                    Halt::Work
                }
                // What the first attempt says is as good a reason as this one's.
                Ok(None) => first,
                Err(Halt::Failed(why)) if matches!(first, Halt::Failed(_)) => Halt::Failed(why),
                Err(Halt::Failed(_)) => first,
                Err(halt) => halt,
            }
        };
        let mut why = reason(&halt);
        if !assumed.is_empty() {
            why.push_str(&format!(", even given {}, which {} not proved", assumed.iter().map(|a| format!("`{a}`")).collect::<Vec<_>>().join(", "), if assumed.len() == 1 { "is" } else { "are" }));
        }
        out.extend(declined(&job, [property], &why, cause(&halt)));
    }
    (out, open)
}

/// The declared claims that a promise assumes while `spare` and that are not proved.
fn assumed(all: &Attempts<'_, '_>, spare: bool, unproved: &dyn Fn(&Goal<'_>) -> bool) -> Vec<String> {
    if !spare {
        return Vec::new();
    }
    all.goals.iter().filter(|g| !g.helper && !g.step && unproved(g)).map(|g| g.name.to_owned()).collect()
}

/// What no attempt at a promise said more of.
const UNSHOWN: &str = "no measure shows that the answer comes";

fn reason(halt: &Halt) -> String {
    match halt {
        Halt::Failed(why) => why.clone(),
        Halt::Work => "the search for a measure spent its work limit".to_owned(),
        Halt::Clock => halt.to_string(),
    }
}

fn cause(halt: &Halt) -> Option<danger_rt::claims::Cause> {
    matches!(halt, Halt::Work).then_some(danger_rt::claims::Cause::WorkLimit)
}

/// That each of `properties` is not proved, and why: a claim that is not attempted, or not proved, is never
/// left out of what the prover says.
fn declined<'p>(job: &Job<'_>, properties: impl IntoIterator<Item = &'p Property>, why: &str, cause: Option<danger_rt::claims::Cause>) -> Vec<Finding> {
    let line = |p: &Property| p.formula.parts().first().and_then(|p| p.first()).map(|t| t.line);
    properties
        .into_iter()
        .map(|p| {
            let next = match p.formula {
                Temporal::Within { .. } => "an invariant that bounds the steps while the answer is due; `danger check` counts them over the model's values",
                _ => "a measure: `decreases E1, E2, ..` after the claim, or a lemma that the measure's steps need; `danger check` explores it over the model's values",
            }
            .to_owned();
            let about = crate::formal::claims::Subject {
                kind: Kind::LeadsTo,
                id: p.name.clone(),
                reason: why.to_owned(),
                stuck: None,
                elsewhere: false,
                run: None,
                movers: Vec::new(),
                taken: false,
                declined: false,
                cause,
                trace: None,
                next: next.clone(),
            };
            Finding::warn(job.module, "liveness", line(p), format!("property `{}` is not proved: {why}\n    next: {next}", p.name)).about(about)
        })
        .collect()
}

/// The promises that together are `property`, each to one process: to an arbitrary one, or to every
/// one of a range of few.
fn each(program: &Program, property: &Property, promise: &Promise, pinned: &[String], arbitrary: bool) -> Option<Vec<Promise>> {
    let Some((var, range)) = &property.forall else { return (!arbitrary).then(|| vec![promise.clone()]) };
    let to = |who: &str| {
        let who = lex(who).unwrap_or_default();
        let named = |all: &Tokens| -> Tokens { all.iter().flat_map(|t| if t.is(var) { who.iter().map(|w| Token { line: t.line, ..w.clone() }).collect() } else { vec![t.clone()] }).collect() };
        Promise { asks: promise.asks.as_ref().map(named), answers: named(&promise.answers), measure: promise.measure.iter().map(named).collect(), ..promise.clone() }
    };
    if !arbitrary {
        let mut terms = Terms::default();
        let mut world = World::default();
        for p in program.params.iter().filter(|p| pinned.contains(&p.name)) {
            let v = Eval::new(&world, &mut terms, State::default()).tokens(&p.value, promise.line).ok()?;
            world.constants.insert(p.name.clone(), v);
        }
        let mut e = Eval::new(&world, &mut terms, State::default());
        let ends = range.iter().position(|t| t.is("..") || t.is("..="))?;
        let mut end = |tokens: &[Token]| {
            let v = e.typed_tokens(tokens, &Ty::Int(64, false), promise.line).ok()?;
            if let Val::Int { t, .. } = v { e.terms.as_bv(t) } else { None }
        };
        let (lo, hi) = (end(&range[..ends])?, end(&range[ends + 1..])?.checked_add(u64::from(range[ends].is("..=")))?);
        return (hi > lo && hi - lo <= FEW).then(|| (lo..hi).map(|k| to(&k.to_string())).collect());
    }
    let mut one = to(ME);
    let within = lex(&format!("({}).contains(&{ME})", render(range))).ok()?;
    let asks = match one.asks {
        Some(asks) => lex(&format!("({}) && ({})", render(&within), render(&asks))).ok()?,
        None => within,
    };
    let said: Vec<&Token> = asks.iter().chain(&one.answers).collect();
    let mine = program.procs.iter().filter(|p| said.windows(4).any(|w| w[0].is(&p.name) && w[1].is("[") && w[2].is(ME) && w[3].is("]")));
    let same = |p: &Proc| p.index.as_ref().is_some_and(|(_, lo, hi)| render(range) == render(&[&lo[..], &lex("..").unwrap_or_default()[..], &hi[..]].concat()));
    let mine: Vec<&Proc> = mine.collect();
    if !mine.iter().all(|p| same(p)) {
        return None;
    }
    one.mine = mine.into_iter().map(|p| p.name.clone()).collect();
    one.asks = Some(asks.into_iter().map(|t| Token { line: promise.line, ..t }).collect());
    Some(vec![one])
}

#[allow(clippy::too_many_arguments)]
fn at_last(all: &Attempts<'_, '_>, property: &Property, promise: &Promise, seeds: Option<&Seeds>, unless: Option<&[String]>, (unwrapped, searched): (bool, bool), holds: &dyn Fn(&str) -> bool, unproved: &dyn Fn(&Goal<'_>) -> bool) -> Result<Option<Finding>, Halt> {
    let (program, sure) = (all.job.program, lex("true").unwrap_or_default());
    if let Some(found) = held_answer(all.job, property, promise) {
        return Ok(Some(found));
    }
    let mine = Goal { name: &property.name, line: promise.line, expr: &sure, step: false, lemma: false, helper: false, given: false, by: None, pre_all: false };
    // While some declared claim is not proved (`Job::spare`), each of those is assumed (`given`): the promise is then
    // proved only as far as they hold, and says so ([`assumed`]).
    let spare = all.job.spare;
    let open = |g: &Goal<'_>| spare && !g.helper && !g.step && unproved(g);
    let goals: Vec<Goal<'_>> = all
        .goals
        .iter()
        .filter(|g| (g.lemma || holds(g.name) || open(g)) && !g.step)
        .map(|g| Goal { given: g.given || open(g), ..*g })
        .chain([mine])
        .collect();
    let pins = all.pins.params.clone();
    let every: Vec<String> = program.params.iter().map(|p| p.name.clone()).collect();
    let proc_pins: Vec<String> = program
        .params
        .iter()
        .filter(|p| program.procs.iter().any(|proc| proc.index.as_ref().is_some_and(|(_, lo, hi)| lo.iter().chain(hi).any(|t| t.is(&p.name)))))
        .map(|p| p.name.clone())
        .collect();
    let mail = program.procs.iter().any(|p| p.mailbox.is_some());
    // A promise that reads a param the model holds is first asked with it held, with little work: one that a
    // scenario's guard makes true in every state (`SCEN != 3 || ..` in another scenario) is answered at once.
    let said: Vec<&Token> = promise.asks.iter().flatten().chain(&promise.answers).collect();
    let quick: Vec<Vec<String>> = match pins.is_empty() {
        false if said.iter().any(|t| pins.iter().any(|p| t.is(p))) => vec![pins.clone()],
        _ => Vec::new(),
    };
    for pinned in &quick {
        if let Some(promises) = each(program, property, promise, pinned, false) {
            let meter = Meter::new(super::solver::scale(TRYING), all.guard);
            let found: Result<Vec<Finding>, Halt> = promises.iter().map(|promise| shown(all, &goals, promise, pinned, (Overflow::Wraps, false), seeds, &meter)).collect();
            match found {
                Ok(found) => return Ok(together(found, property, program)),
                Err(Halt::Failed(_) | Halt::Work) => {}
                Err(halt) => return Err(halt),
            }
        }
    }
    let mut turns: Vec<(Vec<String>, bool)> = Vec::new();
    if let Some(u) = unless.filter(|u| !u.is_empty() && u.iter().all(|h| program.params.iter().any(|p| p.name == *h))) {
        turns.extend([(u.to_vec(), true), (u.to_vec(), false)]);
    } else {
        if !mail || pins.is_empty() {
            turns.extend([(Vec::new(), true), (Vec::new(), false)]);
        }
        if !pins.is_empty() {
            turns.extend([(pins.clone(), true), (pins.clone(), false)]);
        }
        if !proc_pins.is_empty() && proc_pins != pins && proc_pins != every {
            turns.push((proc_pins.clone(), false));
        }
        let mut union_pins = pins.clone();
        for p in &proc_pins {
            if !union_pins.contains(p) {
                union_pins.push(p.clone());
            }
        }
        if !union_pins.is_empty() && union_pins != pins && union_pins != proc_pins && union_pins != every {
            turns.push((union_pins, false));
        }
        if every.len() > pins.len() {
            turns.push((every, false));
        }
    }
    let overflows = if unwrapped { [Overflow::Excluded, Overflow::Wraps] } else { [Overflow::Wraps, Overflow::Excluded] };
    let mut turns: Vec<_> = turns.into_iter().filter_map(|(pinned, arbitrary)| Some((each(program, property, promise, &pinned, arbitrary)?, pinned))).collect();
    // The turn that holds the most sizes asks the least. It goes second, and what fails there fails in the others too.
    let most = turns.iter().map(|(_, pinned)| pinned.len()).max();
    if let Some(easiest) = turns.iter().rposition(|(_, pinned)| Some(pinned.len()) == most).filter(|k| *k > 0) {
        turns[1..=easiest].rotate_right(1);
    }
    let more = turns.len() > 2;
    let modes: &[bool] = if !all.helpers.is_empty() || seeds.is_some() || goals.len() > 1 { &[true, false] } else { &[false] };
    let now = |all: &mut Attempts<'_, '_>| {
        let (mut kept, mut tired, mut why) = (None, false, None);
        'turns: for (n, (promises, pinned)) in turns.iter().enumerate() {
            for (k, overflow) in overflows.into_iter().enumerate() {
                // It rests on less than the one before, which failed.
                if k == 1 && overflow == Overflow::Wraps {
                    continue;
                }
                for &lean in modes {
                    // One that spent all of it seldom leaves anything to those after it.
                    let turn_meter = Meter::new(super::solver::scale(if tired && !lean { MOST / TIRED } else { MOST }), all.guard);
                    let found: Result<Vec<Finding>, Halt> = promises.iter().map(|promise| shown(all, &goals, promise, pinned, (overflow, lean), seeds, &turn_meter)).collect();
                    match found {
                        Ok(found) if n == 1 && more => {
                            kept = Some(found);
                            continue 'turns;
                        }
                        Ok(found) => return Ok(together(found, property, program)),
                        Err(Halt::Failed(reason)) => why = why.or(Some(reason)),
                        Err(Halt::Work) if kept.is_some() => break 'turns,
                        Err(Halt::Work) => tired = true,
                        Err(halt) => return Err(halt),
                    }
                }
            }
            if n == 1 {
                break;
            }
        }
        if let Some(found) = kept {
            return Ok(together(found, property, program));
        }
        match (tired, why) {
            (true, _) => Err(Halt::Work),
            (false, Some(why)) => Err(Halt::Failed(why)),
            (false, None) => Ok(None),
        }
    };
    // The first turn mostly takes long to fail, and what the others come to does not depend on it. The one that holds the
    // most goes before any that holds less.
    let ahead = |own: Attempts<'_, '_>| {
        for (promises, pinned) in turns.iter().skip(1) {
            let proved = overflows.into_iter().take(if unwrapped { 1 } else { 2 }).any(|overflow| {
                let meter = Meter::new(super::solver::scale(MOST), own.guard);
                promises.iter().all(|promise| shown(&own, &goals, promise, pinned, (overflow, modes[0]), seeds, &meter).is_ok())
            });
            if !proved {
                return;
            }
        }
    };
    if turns.len() < 2 || all.job.shared.is_none() {
        return now(&mut all.clone());
    }
    if searched {
        let asked = overflows.into_iter().enumerate().filter(|(k, overflow)| *k == 0 || *overflow != Overflow::Wraps);
        let ways: Vec<(Overflow, bool)> = asked.flat_map(|(_, overflow)| modes.iter().map(move |&lean| (overflow, lean))).collect();
        let once = |own: &Attempts<'_, '_>, n: usize, k: usize, meter: &Meter| -> Result<Vec<Finding>, Halt> {
            let (promises, pinned) = &turns[n];
            promises.iter().map(|promise| shown(own, &goals, promise, pinned, ways[k], seeds, meter)).collect()
        };
        let rest: Vec<bool> = ways.iter().map(|(_, lean)| !lean).collect();
        return step_by_step(all, turns.len(), &rest, &once).map(|found| found.and_then(|found| together(found, property, program)));
    }
    super::meanwhile(&mut all.clone(), now, ahead)
}

/// What the attempt at one turn in one way finds, by their numbers.
type Once<'f, 't, 'j, O> = &'f (dyn Fn(&Attempts<'t, 'j>, usize, usize, &Meter) -> Result<O, Halt> + Sync);

/// The first way that succeeds at turn `n`, with a meter for each. `rest` says of each way whether it seldom finds
/// anything after one that spent all of its work. What the ways before those of `ways` came to is `tired`.
fn any_way<'t, 'j, O>(all: &Attempts<'t, 'j>, n: usize, rest: &[bool], (ways, mut tired): (std::ops::Range<usize>, bool), meters: &[Meter], once: Once<'_, 't, 'j, O>) -> Result<Option<usize>, Halt> {
    for k in ways {
        if tired && rest[k] {
            meters[k].lower(super::solver::scale(MOST / TIRED));
        }
        match once(all, n, k, &meters[k]) {
            Ok(_) => return Ok(Some(k)),
            Err(Halt::Failed(_)) => {}
            Err(Halt::Work) => tired = true,
            Err(halt) => return Err(halt),
        }
    }
    if tired { Err(Halt::Work) } else { Ok(None) }
}

/// Tries each of `turns` for a proof that is to be saved, and says what the best of them found. The first asks the most
/// and mostly fails. The second asks the least, and if its first way succeeds, that tells how much work is enough for the
/// others. So both begin at once, and the limit of the first comes down as soon as that is known. Which of them is done
/// sooner changes nothing: what goes beyond that limit does not count even if it found a proof.
fn step_by_step<'t, 'j, O: Send>(all: &Attempts<'t, 'j>, turns: usize, rest: &[bool], once: Once<'_, 't, 'j, O>) -> Result<Option<O>, Halt> {
    let scale = super::solver::scale;
    let aside = all.guard.mute();
    let (guard, unwanted) = aside.unless();
    let ways = 0..rest.len();
    let first: Vec<Meter> = rest.iter().map(|_| Meter::new(scale(MOST), aside)).collect();
    let (tell, told) = std::sync::mpsc::channel::<()>();
    let (broad, (best, spent)) = super::both(
        || {
            // Where the second turn is known already, this one begins with the limit that it gives, and so is known too.
            let _ = told.recv_timeout(KNOWN);
            let found = any_way(&Attempts { guard: aside, ..all.clone() }, 0, rest, (ways.clone(), false), &first, once)?;
            let Some(k) = found else { return Ok(None) };
            if first[..=k].iter().any(|m| m.spent() > scale(ENOUGH)) {
                // It ends with an error once the limit is known, whatever that came to.
                let _ = told.recv();
            }
            if !first[..=k].iter().all(Meter::is_within) {
                return Err(Halt::Work);
            }
            unwanted.raise();
            Ok(Some(k))
        },
        || {
            let own = Attempts { guard, ..all.clone() };
            let meters = |most: u64| -> Vec<Meter> { rest.iter().map(|_| Meter::new(most, guard)).collect() };
            let second = meters(scale(MOST));
            let easiest = any_way(&own, 1, rest, (0..1, false), &second, once);
            let quick = matches!(easiest, Ok(Some(_)));
            let most = if quick { (second[0].spent() * MORE).clamp(scale(ENOUGH), scale(MOST)) } else { scale(MOST) };
            first.iter().for_each(|m| m.lower(most));
            drop(tell);
            let least = if quick {
                0
            } else {
                match any_way(&own, 1, rest, (1..rest.len(), matches!(easiest, Err(Halt::Work))), &second, once) {
                    Ok(Some(k)) => k,
                    later => return (None, matches!(later, Err(Halt::Work))),
                }
            };
            for n in 2..turns {
                for k in ways.clone() {
                    match once(&own, n, k, &Meter::new(most, guard)) {
                        Ok(_) => return (Some((n, k, most)), false),
                        Err(Halt::Failed(_)) => {}
                        Err(_) => return (Some((1, least, scale(MOST))), false),
                    }
                }
            }
            (Some((1, least, scale(MOST))), false)
        },
    );
    // What is found aside leaves no notes. Asked again it is known, and does.
    let again = |n: usize, k: usize, most: u64| once(all, n, k, &Meter::new(most, all.guard)).map(Some);
    match (broad, best) {
        (Ok(Some(k)), _) => again(0, k, scale(MOST)),
        (Ok(None) | Err(Halt::Work), Some((n, k, most))) => again(n, k, most),
        (Ok(None), None) if !spent => Ok(None),
        (Ok(None) | Err(Halt::Work), None) => Err(Halt::Work),
        (Err(halt), _) => Err(halt),
    }
}

/// What proves the last of `goals`, a promise. A claim that does not hold on its own steps says
/// nothing, and is left out.
fn shown(all: &Attempts<'_, '_>, goals: &[Goal<'_>], promise: &Promise, pinned: &[String], (overflow, lean): (Overflow, bool), seeds: Option<&Seeds>, meter: &Meter) -> Result<Finding, Halt> {
    let mut goals = goals.to_vec();
    let (known_claims, sure) = all.known(pinned, overflow);
    let last = goals.len() - 1;
    for g in &mut goals[..last] {
        if known_claims.iter().any(|k| k.name == g.name && k.given) {
            g.given = true;
        }
    }
    loop {
        let mut own = all.promised(goals.clone(), promise);
        own.sure = sure.clone();
        let plan = Plan { source: Source::Eventual { facts: own.helpers.clone(), lean }, reduce: None, say: Say::Names };
        let mut tried = own.once(pinned, &plan, overflow, seeds, meter)?;
        let last = goals.len() - 1;
        if tried.missed == 0 {
            return Ok(tried.findings.swap_remove(last));
        }
        if let Some(failure) = tried.failed.get(&last) {
            return Err(Halt::Failed(failure.reason.clone()));
        }
        let mut k = 0..;
        goals.retain(|_| k.next().is_some_and(|k| !tried.failed.contains_key(&k)));
    }
}

/// How a promise that [`held_answer`] settles ends, which rests on no other claim.
const HELD: &str = ", since the scenario's params answer it in every state";

/// A promise whose answer the params that the scenario holds make true, or whose ask they make false
/// (`SCEN != 3 || ..` in a model of another scenario): it holds in every state, with no search, for those values.
fn held_answer(job: &Job<'_>, property: &Property, promise: &Promise) -> Option<Finding> {
    let program = job.program;
    let held = crate::formal::dormant::held_values(program);
    if held.is_empty() || property.forall.is_some() || !promise.mine.is_empty() {
        return None;
    }
    // Some disjunct at the top of `tokens` that the held params decide to be `want`, with no other read.
    let decides = |tokens: &Tokens, want: bool| -> bool {
        let mut depth = 0i32;
        let mut parts: Vec<Tokens> = vec![Vec::new()];
        for t in tokens {
            depth += i32::from(t.is("(") || t.is("[") || t.is("{")) - i32::from(t.is(")") || t.is("]") || t.is("}"));
            if depth == 0 && t.is(if want { "||" } else { "&&" }) {
                parts.push(Vec::new());
            } else if let Some(last) = parts.last_mut() {
                last.push(t.clone());
            }
        }
        parts.iter().any(|p| !p.is_empty() && crate::formal::dormant::decide(p, &held) == Some(want))
    };
    let answered = decides(&promise.answers, true) || promise.asks.as_ref().is_some_and(|a| decides(a, false));
    if !answered {
        return None;
    }
    let params = program.params.iter().map(|p| {
        let scope = match held.get(&p.name) {
            Some(v) => super::super::ParamScope::Only(v.to_string()),
            None => super::super::ParamScope::Every,
        };
        (p.name.clone(), scope)
    });
    let certificate = super::super::Certificate {
        kind: Kind::LeadsTo,
        invariant: property.name.clone(),
        engine: super::super::Engine::Control,
        variants: job.selected.to_vec(),
        params: params.collect(),
        assumptions: Vec::new(),
        bounds: Vec::new(),
        order: super::super::memory_order(program),
        arithmetic: Arithmetic::Wraps,
        outlives_panics: true,
        given: Vec::new(),
    };
    let message = format!("`{}`: {}{HELD}", property.name, claims::covers(&certificate, program));
    Some(Finding::pass(job.module, "liveness", Some(promise.line), message).certified(certificate))
}

/// One finding for the promises to each process, which holds as far as all of theirs do.
fn together(found: Vec<Finding>, property: &Property, program: &Program) -> Option<Finding> {
    let mut found = found.into_iter();
    let mut out = found.next()?;
    let whole = out.certificate.as_mut()?;
    for other in found {
        let other = other.certificate?;
        whole.outlives_panics &= other.outlives_panics;
        if whole.arithmetic == Arithmetic::Wraps {
            whole.arithmetic = other.arithmetic;
        }
        let more: Vec<String> = other.given.into_iter().filter(|g| !whole.given.contains(g)).collect();
        whole.given.extend(more);
    }
    whole.kind = Kind::LeadsTo;
    whole.params.retain(|(name, _)| name != ME);
    out.message = format!("`{}`: {}", property.name, claims::covers(whole, program));
    Some(out)
}

fn one(all: &Attempts<'_, '_>, property: &Property, promise: &Promise, claim: &Tokens, holds: &dyn Fn(&str) -> bool) -> Option<Finding> {
    if let Some(found) = held_answer(all.job, property, promise) {
        return Some(found);
    }
    let mine = Goal { name: &property.name, line: promise.line, expr: claim, step: false, lemma: false, helper: false, given: false, by: None, pre_all: false };
    let beside: Vec<Goal<'_>> = all.goals.iter().filter(|g| holds(g.name) && !g.step).copied().chain([mine]).collect();
    let pins = all.pins.params.clone();
    let mut turns: Vec<(&[String], &[Goal<'_>])> = vec![(&[], &beside)];
    if !pins.is_empty() {
        turns.push((&pins, &beside));
    }
    if beside.len() > 1 {
        turns.push((&pins, std::slice::from_ref(beside.last()?)));
    }
    for (pinned, goals) in turns {
        let own = all.promised(goals.to_vec(), promise);
        for overflow in [Overflow::Wraps, Overflow::Excluded] {
            let meter = Meter::new(5 * TRYING, own.guard);
            let plan = Plan { source: Source::Timed(own.helpers.clone()), reduce: None, say: Say::Names };
            match own.once(pinned, &plan, overflow, None, &meter) {
                Ok(mut tried) if tried.missed == 0 => {
                    let mut finding = tried.findings.swap_remove(goals.len() - 1);
                    let certificate = finding.certificate.as_mut()?;
                    certificate.kind = Kind::LeadsTo;
                    finding.message = format!("`{}`: {}", property.name, claims::covers(certificate, all.job.program));
                    return Some(finding);
                }
                Err(Halt::Clock) => return None,
                _ => {}
            }
        }
    }
    None
}
