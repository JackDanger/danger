//! That processes which wait for locks do not all wait for each other, however many there are.
//!
//! Of the processes that wait for a lock, one waits for the last of these in the order in which the
//! program takes its locks. Whoever has that lock waits for none, or for one that comes later still.
//! There is none, so it can step. The question to the solver names these two processes alone, so
//! it does not grow with the set or with the array.

use super::builtin::shown;
use super::{Search, T};
use crate::formal::control::steps::{element, held, Locks};
use std::collections::{BTreeMap, BTreeSet};

/// Whether an array of locks is taken from its first lock on, or from its last.
#[derive(Clone, Copy, PartialEq)]
enum Way {
    Up,
    Down,
}

/// For each lock how many can be held by whoever waits for it, or nothing if some wait in a circle.
fn ranks(held_at: &BTreeMap<&str, BTreeSet<&str>>) -> Option<BTreeMap<String, usize>> {
    let mut out: BTreeMap<String, usize> = BTreeMap::new();
    while out.len() < held_at.len() {
        let free = |(lock, before): &(&&str, &BTreeSet<&str>)| !out.contains_key(**lock) && before.iter().all(|b| b == *lock || out.contains_key(*b));
        let next = held_at.iter().find(free)?.0.to_string();
        out.insert(next, out.len());
    }
    Some(out)
}

impl Search<'_, '_> {
    /// Questions that together cover every state in which some process waits for a lock and none can
    /// step, if each is asked of a state in which none can. For each way to go through an array of
    /// locks there is one list. The last part of each says that none of the processes shown waits for a lock.
    pub(super) fn topmost(&mut self) -> Vec<Vec<Vec<T>>> {
        let system = self.system;
        let state = &system.state;
        let waits = |slot: usize, from: usize| system.locations[state.slots[slot].set][from].awaits();
        let mut before: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for stop in &system.stops {
            let Some(lock) = waits(stop.slot, stop.from) else { continue };
            if Locks::of(state, &lock.lock).is_none() {
                return Vec::new();
            }
            let has = system.locations[state.slots[stop.slot].set][stop.from].holds();
            before.entry(&lock.lock).or_default().extend(has.iter().map(|g| g.lock.as_str()));
            for lock in has {
                before.entry(&lock.lock).or_default();
            }
        }
        let alone = |set: usize| system.world.procs[set].symbolic && state.slots.iter().filter(|s| s.set == set).count() < 2;
        if before.is_empty() || (0..system.world.procs.len()).any(alone) {
            return Vec::new();
        }
        let Some(ranks) = ranks(&before) else { return Vec::new() };
        let key = |slot: usize, from: usize| {
            let at = waits(slot, from)?.at.as_ref()?;
            match state.slots[slot].locals.get(at) {
                Some(super::Val::Int { t, .. }) => Some(*t),
                _ => None,
            }
        };
        let arrays = before.keys().any(|lock| !matches!(Locks::of(state, lock), Some(Locks::One(_))));
        let ways = if arrays { &[Way::Up, Way::Down][..] } else { &[Way::Up] };
        let mut out = Vec::new();
        for way in ways {
            let mut all = Vec::new();
            for lock in before.keys() {
                for stop in system.stops.iter().filter(|s| waits(s.slot, s.from).is_some_and(|g| g.lock == *lock)) {
                    let set = state.slots[stop.slot].set;
                    if system.world.procs[set].symbolic && state.slots.iter().position(|s| s.set == set) != Some(stop.slot) {
                        continue;
                    }
                    let mine = key(stop.slot, stop.from);
                    let mut asked = stop.here.clone();
                    for other in &system.stops {
                        let Some(theirs) = waits(other.slot, other.from) else { continue };
                        let no_later = match ranks[&theirs.lock].cmp(&ranks[*lock]) {
                            std::cmp::Ordering::Less => continue,
                            std::cmp::Ordering::Greater => self.terms.bool(false),
                            std::cmp::Ordering::Equal => match (key(other.slot, other.from), mine, way) {
                                (Some(theirs), Some(mine), Way::Up) => self.terms.cmp("bvule", theirs, mine),
                                (Some(theirs), Some(mine), Way::Down) => self.terms.cmp("bvule", mine, theirs),
                                _ => continue,
                            },
                        };
                        let here = self.terms.and(&other.here);
                        asked.push(self.terms.implies(here, no_later));
                    }
                    for pointer in system.witnesses.pointers.iter().filter(|p| !p.took) {
                        let this = if pointer.array.as_deref() == Some(*lock) {
                            let (Some(super::Val::Int { t: pick, .. }), Some(mine)) = (state.globals.get(&pointer.pick()), mine) else { continue };
                            asked.push(self.terms.eq(*pick, mine));
                            self.terms.bool(true)
                        } else if pointer.word == held(lock) {
                            self.terms.bool(true)
                        } else if let (Some(Locks::Each(each)), Some(mine)) = (Locks::of(state, lock), mine) {
                            let Some(at) = (0..each.len()).find(|n| held(&element(lock, *n)) == pointer.word) else { continue };
                            let at = self.terms.bv(64, at as u64);
                            self.terms.eq(mine, at)
                        } else {
                            continue;
                        };
                        for member in shown(&mut self.terms, system, state, pointer) {
                            asked.push(self.terms.implies(this, member));
                        }
                    }
                    all.push(asked);
                }
            }
            let mut none = Vec::new();
            for stop in system.stops.iter().filter(|s| waits(s.slot, s.from).is_some()) {
                let here = self.terms.and(&stop.here);
                none.push(self.terms.not(here));
            }
            all.push(none);
            out.push(all);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::ranks;
    use std::collections::{BTreeMap, BTreeSet};

    #[test]
    fn locks_are_in_the_order_in_which_they_are_taken() {
        let of = |all: &[(&'static str, &[&'static str])]| {
            let all: BTreeMap<&str, BTreeSet<&str>> = all.iter().map(|(l, b)| (*l, b.iter().copied().collect())).collect();
            ranks(&all).map(|r| r.into_iter().collect::<Vec<_>>())
        };
        let named = |all: &[(&str, usize)]| Some(all.iter().map(|(l, n)| ((*l).to_owned(), *n)).collect::<Vec<_>>());
        assert_eq!(of(&[("a", &["b", "a"]), ("b", &[])]), named(&[("a", 1), ("b", 0)]));
        assert_eq!(of(&[("a", &["b"]), ("b", &["a"])]), None);
    }
}
