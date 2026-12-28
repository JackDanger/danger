//! Proves that `P leads_to Q within K` holds in runs of every length.
//!
//! The steps count how long the oldest `P` waits for its `Q`. That the count stays at `K` or below is
//! an invariant like any other. With it, some process has to be able to step whenever one waits, or a
//! run could end there. No fairness is assumed, as `within` counts the steps of every process.

use super::super::Finding;
use super::eval::{Eval, State, Ty, Val, World};
use super::infer::{Goal, Source};
use super::solver::{Halt, Meter};
use super::steps::LATE;
use super::syntax::{refuse, Result as Parsed};
use super::term::{Terms, T};
use super::{Attempts, Job, Overflow, Plan, Say, TRYING};
use crate::ast::{Property, Temporal, Tokens};
use super::super::claims;
use crate::lexer::{lex, render};
use danger_rt::claims::Kind;

/// What the steps count.
#[derive(Clone, Debug)]
pub struct Promise {
    /// What asks for an answer. Without it, every state does.
    pub asks: Option<Tokens>,
    pub answers: Tokens,
    /// Only the first answer counts.
    pub once: bool,
    pub limit: Tokens,
    pub line: u32,
}

impl Promise {
    /// The count after a step, given that of the state before it, or the first count.
    pub fn late(&self, world: &World, terms: &mut Terms, state: &State, before: Option<T>) -> Parsed<T> {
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
                let more = terms.bin("bvadd", before, one);
                terms.ite(idle, fresh, more)
            }
        };
        Ok(terms.ite(answered, zero, waiting))
    }

    /// Whether `state` satisfies a predicate, exactly: both answers count here.
    fn holds(&self, world: &World, terms: &mut Terms, state: &State, tokens: &Tokens) -> Parsed<T> {
        let mut e = Eval::new(world, terms, state.clone());
        let v = e.tokens(tokens, self.line)?;
        let holds = e.truth(v, self.line)?;
        let fails: Vec<T> = e.sites.iter().chain(&e.risks).map(|s| s.when).collect();
        if e.drawn || fails.iter().any(|t| e.terms.as_bool(*t) != Some(false)) {
            return refuse(self.line, "a bound on steps between predicates whose evaluation may fail");
        }
        Ok(holds)
    }

    pub fn limit(&self, world: &World, terms: &mut Terms, state: &State) -> Parsed<Option<u64>> {
        let mut e = Eval::new(world, terms, state.clone());
        let v = e.typed_tokens(&self.limit, &Ty::Int(64, false), self.line);
        Ok(v.ok().and_then(|v| if let Val::Int { t, .. } = v { e.terms.as_bv(t) } else { None }))
    }
}

/// What `property` counts, and the claim that the count stays within its limit and never wraps.
fn counted(property: &Property) -> Option<(Promise, Tokens)> {
    let Temporal::Within { formula, steps } = &property.formula else { return None };
    if property.forall.is_some() {
        return None;
    }
    let line = property.formula.parts().first().and_then(|p| p.first()).map_or(1, |t| t.line);
    let limit = steps.clone();
    let promise = match &**formula {
        Temporal::LeadsTo { p, q } => Promise { asks: Some(p.clone()), answers: q.clone(), once: false, limit, line },
        Temporal::AlwaysEventually { p } => Promise { asks: None, answers: p.clone(), once: false, limit, line },
        Temporal::Eventually { p } => Promise { asks: None, answers: p.clone(), once: true, limit, line },
        _ => return None,
    };
    let mut claim = lex(&format!("{LATE} <= ({}) as u64 && {LATE} < {}", render(steps), u64::MAX)).ok()?;
    claim.iter_mut().for_each(|t| t.line = line);
    Some((promise, claim))
}

/// What to say of each `property` with a bound on its steps, given what became of the other claims.
/// The count is of the steps of `--fine`, whichever ones those claims were proved with.
pub(super) fn settle(job: &Job<'_>, findings: &[Finding]) -> Vec<Finding> {
    let promises: Vec<_> = job.program.properties.iter().filter_map(|p| Some((p, counted(p)?))).collect();
    if promises.is_empty() {
        return Vec::new();
    }
    let mut fine = job.program.clone();
    crate::moments::defer(&mut fine);
    let job = Job { program: &fine, seeds: None, reduce: None, ..*job };
    let Ok(all) = Attempts::new(&job) else { return Vec::new() };
    let proved = |name: &str| findings.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.invariant == name);
    promises.iter().filter_map(|(property, (promise, claim))| one(&all, property, promise, claim, &proved)).collect()
}

fn one(all: &Attempts<'_, '_>, property: &Property, promise: &Promise, claim: &Tokens, holds: &dyn Fn(&str) -> bool) -> Option<Finding> {
    let mine = Goal { name: &property.name, line: promise.line, expr: claim, step: false, lemma: false, helper: false, given: false };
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
