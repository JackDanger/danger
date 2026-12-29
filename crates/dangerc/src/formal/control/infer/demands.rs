//! What must hold for the claims that every program makes, as questions for the directed search: at
//! each site that no panic or overflow happens there, and that somebody can step where somebody waits.
//!
//! Each is asked of the state before a step, so a state in which it fails is one to rule out by a
//! helper fact, like the state before a step that breaks a declared claim.

use std::collections::BTreeSet;

use super::super::eval::{Kind, State};
use super::super::facts::{watched, Fact};
use super::super::mail::group;
use super::super::solver::Halt;
use super::super::steps::Stop;
use super::super::term::T;
use super::builtin::{breaks, Id};
use super::{instances, named, Assumed, Case, Keys, Overflow, Search};

/// A question about any state in which `case.given` holds.
pub struct Demand {
    pub pre: State,
    pub case: Case,
    pub shown: T,
}

impl Search<'_, '_> {
    /// A question for each place at which one of `ids` may fail, but for those that a real run breaks.
    pub(super) fn demands(&mut self, ids: &BTreeSet<Id>, overflow: Overflow, facts: &[Fact]) -> Result<Vec<Demand>, Halt> {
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
                    out.push(self.demand(pre.clone(), Some(stop), given.clone(), safe, overflow, facts)?);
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
                    out.push(self.demand(system.state.clone(), None, given.clone(), nobody, overflow, facts)?);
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

    fn demand(&mut self, pre: State, mover: Option<&Stop>, mut given: Vec<T>, shown: T, overflow: Overflow, facts: &[Fact]) -> Result<Demand, Halt> {
        let system = self.system;
        given.extend(&system.shape);
        let groups = system.world.mail.groups(&system.state);
        let mut keys = Keys::new();
        if system.partial() {
            if mover.is_none() {
                for (group, more) in &self.generic {
                    keys.entry(group.clone()).or_default().extend(more.iter().cloned());
                }
            }
            let step = mover.and_then(|m| system.transitions.iter().find(|t| (t.slot, t.from) == (m.slot, m.from)));
            for choice in step.iter().filter_map(|s| s.arrival.as_ref()).flat_map(|a| &a.choices) {
                keys.entry(group(choice.family)).or_default().push(choice.key.clone());
            }
            for slot in (0..pre.slots.len()).filter(|k| mover.is_none_or(|m| m.slot == *k)) {
                given.extend(self.working_on(&pre, slot, &mut keys)?);
            }
        }
        let roots: Vec<T> = given.iter().copied().chain([shown]).collect();
        named(&self.terms, &groups, &roots, &mut keys);
        let mut at = self.places(&roots, &[]);
        at.extend(self.cells());
        let Assumed { known, network, .. } = self.assumed(&pre, &roots, &mut keys, &at, overflow)?;
        given.extend(network);
        if !facts.is_empty() {
            let before = watched(&mut self.terms, system, &pre);
            for fact in facts {
                if let Some(all) = instances(&mut self.terms, system, (&before, &pre), fact, &at, &keys) {
                    given.extend(all);
                }
            }
        }
        Ok(Demand { pre, case: Case::asking(self.goals.len(), given, known, at), shown })
    }
}
