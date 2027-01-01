//! A question about a step with its words read as integers. Order and sums need no bits then, so z3 tells
//! from all of the hypotheses at once whether they prove the claim and which few do, in less work than it
//! takes to find a few by trial.

use std::collections::BTreeSet;

use super::super::saved::trail;
use super::super::solver::{second, Halt, Solver, Verdict};
use super::super::term::{Set, Value, T};
use super::ask::parts;
use super::Search;

/// The most work for a question about hypotheses that proved something alike, and for one about all. The few questions
/// that take more are told in less time from the words.
const LIKELY: u64 = 100_000;
const ALL: u64 = 1_000_000;
/// The most work for a question about many guesses at once. What it does not tell is asked about fewer.
const GUESSES: u64 = 100_000;

/// A verdict, and with `Unsat` what it rests on.
pub(super) type Shown = (Verdict, Option<Vec<T>>);

impl Search<'_, '_> {
    /// Whether the claim follows, asked about each of its parts. Nothing if the integers do not tell.
    #[allow(clippy::type_complexity)]
    pub(super) fn numbered(&self, z3: &mut Solver, known: &[T], lesson: &Set, (name, all, first, each): (trail::Name, &[T], &[Set; 2], &[T])) -> Result<Option<Shown>, Halt> {
        let mut likely: Set = parts(&self.terms, known).into_iter().chain(lesson.iter().copied()).collect();
        // A core keeps the first ones where it can.
        let rank = |t: &T| if first.iter().any(|some| some.contains(t)) { (0, 0) } else { (1, self.terms.size(*t)) };
        let mut order = all.to_vec();
        order.sort_by_cached_key(rank);
        let (work, mut rested, mut needed) = (z3.work, Vec::new(), Vec::new());
        for &part in each {
            let (some, rest): (Vec<T>, Vec<T>) = order.iter().partition(|t| likely.contains(t));
            let (mut verdict, mut few) = self.counted_on(z3, &some, part, LIKELY)?;
            if verdict != Verdict::Unsat && !rest.is_empty() {
                (verdict, few) = self.counted_on(z3, &[some, rest].concat(), part, ALL)?;
            }
            match verdict {
                Verdict::Unsat => {}
                Verdict::Sat => return Ok(Some((Verdict::Sat, None))),
                Verdict::Unknown => return Ok(None),
            }
            likely.extend(&few);
            let few: Set = few.into_iter().collect();
            needed.push(trail::Part { way: z3.way(), places: (0..).zip(all).filter(|(_, t)| few.contains(*t)).map(|(k, _)| k).collect() });
            rested.extend(few);
        }
        let work = z3.work - work;
        if trail::is_costly(work) {
            self.meter.note((name, trail::Needed { parts: needed }, work));
        }
        rested.sort_unstable();
        rested.dedup();
        Ok(Some((Verdict::Unsat, Some(rested))))
    }

    /// Whether `claim` follows from all `hypotheses`, and those from which it does. `Sat` comes with a state
    /// of words that agrees with each of them.
    fn counted_on(&self, z3: &mut Solver, hypotheses: &[T], claim: T, most: u64) -> Result<(Verdict, Vec<T>), Halt> {
        let (declared, text) = self.stated_as_words(hypotheses, claim);
        z3.reset()?;
        z3.send(&format!("(set-option :produce-unsat-cores true)\n(set-option :smt.core.minimize true)\n{text}"))?;
        match z3.check_integers(most, self.meter)? {
            Verdict::Unsat => {
                let core: Option<BTreeSet<usize>> = z3.core()?.map(|core| core.into_iter().collect());
                let few: Vec<T> = core.map_or_else(|| hypotheses.to_vec(), |core| core.into_iter().filter_map(|n| hypotheses.get(n)).copied().collect());
                // Another solver, which has to read words, is spared the rest.
                if second::is_recording() {
                    second::note(&self.stated_as_words(&few, claim).1);
                }
                Ok((Verdict::Unsat, few))
            }
            Verdict::Sat => {
                let broken = self.broken_in_words(z3, &declared, hypotheses, &[claim])?;
                Ok((if broken.is_empty() { Verdict::Unknown } else { Verdict::Sat }, Vec::new()))
            }
            Verdict::Unknown => Ok((Verdict::Unknown, Vec::new())),
        }
    }

    /// The places of some of `claims` that do not follow from `hypotheses`, or none if all follow. Nothing if the
    /// integers do not tell.
    pub(super) fn refuted_by_numbers(&self, z3: &mut Solver, hypotheses: &[T], claims: &[T]) -> Result<Option<Vec<usize>>, Halt> {
        let (mut declared, mut text) = (Set::default(), String::new());
        for t in hypotheses.iter().chain(claims) {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        for t in hypotheses {
            text.push_str(&format!("(assert {})\n", self.terms.text(*t)));
        }
        let doubts: Vec<String> = claims.iter().map(|t| format!("(not {})", self.terms.text(*t))).collect();
        z3.reset()?;
        z3.send(&format!("{text}(assert (or false {}))\n", doubts.join(" ")))?;
        Ok(match z3.check_integers(GUESSES, self.meter)? {
            Verdict::Unsat => {
                second::note(&format!("{text}(assert (or false {}))\n", doubts.join(" ")));
                Some(Vec::new())
            }
            Verdict::Sat => Some(self.broken_in_words(z3, &declared, hypotheses, claims)?).filter(|broken| !broken.is_empty()),
            Verdict::Unknown => None,
        })
    }

    /// The places of the `claims` that are false in the last model over integers, if its words agree with every
    /// hypothesis.
    fn broken_in_words(&self, z3: &mut Solver, declared: &Set, hypotheses: &[T], claims: &[T]) -> Result<Vec<usize>, Halt> {
        let leaves = self.terms.leaves(declared);
        let values = z3.numbers(&leaves.iter().map(|t| self.terms.text(*t)).collect::<Vec<_>>())?;
        let known: Vec<(T, u64)> = leaves.into_iter().zip(values).filter_map(|(t, v)| Some((t, v?))).collect();
        let mut env = self.terms.environment(&known);
        let mut holds = |t: &T| self.terms.word(*t, &mut env, &mut Value::zero) != 0;
        let agrees = hypotheses.iter().all(&mut holds);
        let broken = claims.iter().enumerate().filter(|(_, t)| agrees && !holds(t)).map(|(k, _)| k).collect();
        self.meter.charge(env.len() as u64)?;
        Ok(broken)
    }

    /// The question, with a name for each hypothesis, and the terms that it declares.
    fn stated_as_words(&self, hypotheses: &[T], claim: T) -> (Set, String) {
        let (mut declared, mut text) = (Set::default(), String::new());
        for t in hypotheses.iter().chain([&claim]) {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        for (n, t) in hypotheses.iter().enumerate() {
            text.push_str(&format!("(assert (! {} :named h{n}))\n", self.terms.text(*t)));
        }
        text.push_str(&format!("(assert (or false (not {})))\n", self.terms.text(claim)));
        (declared, text)
    }
}
