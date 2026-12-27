//! Asks the questions that a check of the claims is about to ask, several at a time.
//!
//! What comes of them is only that their answers are kept. The check itself then goes through the
//! same questions in its own order, charges the same work and decides alone, so no outcome depends
//! on what was asked here or on whether it was asked in time.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

use super::super::term::Set;
use super::super::solver::{Halt, Meter, Solver, Verdict};
use super::ask::Question;
use super::{Case, Search};

/// The most questions at a time.
const MOST: usize = 8;

/// The claims to check in one case: those that share hypotheses together, any other by itself.
struct Errand {
    place: usize,
    goals: Vec<usize>,
}

/// What the check works with, the initial states first.
pub(super) struct Checked<'c> {
    pub all: &'c [&'c Case],
    pub alive: &'c [bool],
    pub proving: &'c [bool],
}

impl Search<'_, '_> {
    /// In which order the claims of `case` are asked: first those that share hypotheses.
    pub(super) fn order(&self, case: &Case) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.goals.len()).collect();
        order.sort_by_key(|g| (case.lens(*g).is_some(), self.covers[*g].is_none()));
        order
    }

    /// Asks about every case from `from` on.
    pub(super) fn ask_ahead(&self, checked: &Checked<'_>, from: usize) {
        let mut errands: Vec<Errand> = Vec::new();
        for (place, case) in checked.all.iter().enumerate().skip(from) {
            let open = |g: &usize| checked.proving[*g] && case.claims[*g].is_some_and(|t| self.terms.as_bool(t) != Some(true));
            let (apart, together): (Vec<usize>, Vec<usize>) = self.order(case).into_iter().filter(open).partition(|g| case.lens(*g).is_some());
            errands.extend((!together.is_empty()).then_some(Errand { place, goals: together }));
            errands.extend(apart.into_iter().map(|g| Errand { place, goals: vec![g] }));
        }
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(errands.len());
        if workers < 2 {
            return;
        }
        let meter = Meter::new(self.meter.left(), self.meter.guard());
        // Where each claim first failed. The check does not ask about it again after that.
        let failed: Vec<AtomicUsize> = self.goals.iter().map(|_| AtomicUsize::new(usize::MAX)).collect();
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| -> Result<(), Halt> {
                    let mut own = self.apart(&meter);
                    let mut z3 = own.solver()?;
                    while let Some(errand) = errands.get(next.fetch_add(1, Relaxed)) {
                        own.run(&mut z3, checked, errand, &failed)?;
                    }
                    Ok(())
                });
            }
        });
    }

    /// A search for the same claims that shares nothing that changes.
    fn apart<'m>(&'m self, meter: &'m Meter) -> Search<'m, 'm> {
        Search {
            system: self.system,
            terms: self.terms.clone(),
            goals: self.goals,
            meter,
            names: Default::default(),
            solvers: Mutex::default(),
            covers: self.covers.clone(),
            seeks: self.seeks,
            reached: Vec::new(),
            generic: Default::default(),
            unknown: Set::default(),
            rested: Default::default(),
        }
    }

    fn run(&mut self, z3: &mut Solver, checked: &Checked<'_>, errand: &Errand, failed: &[AtomicUsize]) -> Result<(), Halt> {
        let Checked { all, alive, proving } = *checked;
        let case = all[errand.place];
        let mut declared = Set::default();
        let (mut ready, mut told) = (false, false);
        for &g in &errand.goals {
            let Some(claim) = case.claims[g].filter(|_| failed[g].load(Relaxed) >= errand.place) else { continue };
            let verdict = if case.lens(g).is_some() {
                let others = self.against(case, g, alive, proving, &BTreeSet::new());
                self.focused(z3, case, g, &others)?.0
            } else {
                if !std::mem::replace(&mut ready, true) {
                    let hypotheses = self.against(case, g, alive, proving, &BTreeSet::new());
                    z3.reset()?;
                    self.assume(z3, &hypotheses, &mut declared)?;
                }
                if self.covers[g].is_none() && !std::mem::replace(&mut told, true) {
                    self.assume(z3, &self.after(case, alive, proving, true), &mut declared)?;
                }
                let verdict = self.refute(z3, &[claim], &mut declared)?;
                z3.send("(pop)\n")?;
                verdict
            };
            if verdict != Verdict::Unsat {
                failed[g].fetch_min(errand.place, Relaxed);
            }
        }
        Ok(())
    }

    /// Asks about a claim that has a view of its own of the step.
    pub(super) fn focused(&mut self, z3: &mut Solver, case: &Case, g: usize, others: &[super::T]) -> Result<(Verdict, Option<Vec<super::T>>), Halt> {
        let (Some(l), Some(t)) = (case.lens(g), case.claims[g]) else { return Ok((Verdict::Unknown, None)) };
        let known: Vec<super::T> = case.given.iter().chain(&l.known[g]).copied().collect();
        let [stated, lemmas] = [&l.stated, &l.known].map(|all| all.iter().flatten().copied().collect::<Vec<super::T>>());
        self.judged(z3, &Question { known: &known, others, stated: &stated, lemmas: &lemmas, claim: l.claim.unwrap_or(t), skolems: &case.chosen[g].skolems })
    }
}
