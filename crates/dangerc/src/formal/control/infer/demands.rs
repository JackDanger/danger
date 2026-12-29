//! What must hold for the claims that every program makes, as questions for the directed search: at
//! each site that no panic or overflow happens there, and that somebody can step where somebody waits.
//!
//! Each is asked of the state before a step, so a state in which it fails is one to rule out by a
//! helper fact, like the state before a step that breaks a declared claim.

use std::collections::BTreeSet;

use super::super::solver::Halt;
use super::super::steps::Stop;
use super::super::eval::{Kind, State};
use super::super::term::T;
use super::builtin::{breaks, Id};
use super::{Assumed, Case, Keys, Overflow, Search};

/// A question about any state in which `case.given` holds.
pub struct Demand {
    pub pre: State,
    pub case: Case,
    pub shown: T,
}

impl Search<'_, '_> {
    /// A question for each place at which one of `ids` may fail, but for those that a real run breaks.
    pub(super) fn demands(&mut self, ids: &BTreeSet<Id>, overflow: Overflow) -> Result<Vec<Demand>, Halt> {
        let system = self.system;
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for stop in &system.stops {
            let set = system.state.slots[stop.slot].set;
            if system.world.procs[set].symbolic && !seen.insert((set, stop.from)) {
                continue;
            }
            let mut pre = system.state.clone();
            pre.slots[stop.slot].pc = self.terms.bv(16, stop.from as u64);
            let mut given: Vec<T> = stop.here.iter().chain(&stop.facts).copied().collect();
            for site in &stop.sites {
                let safe = self.terms.not(site.when);
                if ids.iter().any(|id| breaks(site.kind, *id)) && self.terms.as_bool(safe) != Some(true) {
                    out.push(self.demand(pre.clone(), given.clone(), safe, overflow)?);
                }
                if site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded) {
                    given.push(safe);
                }
            }
        }
        if ids.contains(&Id::Deadlock) {
            let steps: Vec<T> = system.stops.iter().map(|s| self.steps(s)).collect();
            let given: Vec<T> = steps.into_iter().map(|t| self.terms.not(t)).collect();
            for set in 0..system.world.procs.len() {
                let mut waits = Vec::new();
                for stop in system.stops.iter().filter(|s| system.state.slots[s.slot].set == set) {
                    let mut here = stop.here.clone();
                    here.extend(system.daemons[set].then_some(stop.locked));
                    waits.push(self.terms.and(&here));
                }
                let waits = self.terms.or(&waits);
                let nobody = self.terms.not(waits);
                if self.terms.as_bool(nobody) != Some(true) {
                    out.push(self.demand(system.state.clone(), given.clone(), nobody, overflow)?);
                }
            }
        }
        Ok(out)
    }

    fn steps(&mut self, stop: &Stop) -> T {
        let mut all = stop.here.clone();
        all.push(stop.enabled);
        self.terms.and(&all)
    }

    fn demand(&mut self, pre: State, mut given: Vec<T>, shown: T, overflow: Overflow) -> Result<Demand, Halt> {
        given.extend(&self.system.shape);
        let roots: Vec<T> = given.iter().copied().chain([shown]).collect();
        let mut at = self.places(&roots, &[]);
        at.extend(self.cells());
        let mut keys = Keys::new();
        let Assumed { known, .. } = self.assumed(&pre, &roots, &mut keys, &at, overflow)?;
        Ok(Demand { pre, case: Case::asking(self.goals.len(), given, known, at), shown })
    }
}
