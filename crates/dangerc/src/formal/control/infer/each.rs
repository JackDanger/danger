//! Builds what a proof looks at in each step, several steps at a time.
//!
//! Each run of steps from one place of a process is worked on with a copy of the terms that there are when the work
//! starts, so what comes of it depends on neither the other steps nor the machine. The terms that it
//! made then join the others in the order of the steps.

use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;

use super::super::eval::Site;
use super::super::facts::Keys;
use super::super::solver::Halt;
use super::super::steps::witness::Side;
use super::super::term::{Renamed, Terms, T};
use super::{Case, Chosen, Focused, Implied, Lens, Search, BUILT};

/// The most runs of steps at a time.
const MOST: usize = 8;

/// What holds terms.
pub(super) trait Holds {
    /// Calls each of them what it is called now.
    fn rename(&mut self, now: &Renamed);
}

impl Holds for T {
    fn rename(&mut self, now: &Renamed) {
        *self = now.of(*self);
    }
}

impl<V: Holds> Holds for Vec<V> {
    fn rename(&mut self, now: &Renamed) {
        self.iter_mut().for_each(|v| v.rename(now));
    }
}

impl<V: Holds> Holds for Option<V> {
    fn rename(&mut self, now: &Renamed) {
        self.iter_mut().for_each(|v| v.rename(now));
    }
}

impl<V: Holds> Holds for (usize, V) {
    fn rename(&mut self, now: &Renamed) {
        self.1.rename(now);
    }
}

impl Holds for Keys {
    fn rename(&mut self, now: &Renamed) {
        self.values_mut().for_each(|v| v.rename(now));
    }
}

impl Holds for Site {
    fn rename(&mut self, now: &Renamed) {
        self.when.rename(now);
    }
}

impl Holds for Side {
    fn rename(&mut self, now: &Renamed) {
        let Side { unless, gives } = self;
        unless.rename(now);
        gives.rename(now);
    }
}

impl Holds for Implied {
    fn rename(&mut self, now: &Renamed) {
        let Implied { flag, each } = self;
        flag.rename(now);
        each.rename(now);
    }
}

impl Holds for Chosen {
    fn rename(&mut self, now: &Renamed) {
        let Chosen { skolems, partial: _, sought: _ } = self;
        skolems.rename(now);
    }
}

impl Holds for Lens {
    fn rename(&mut self, now: &Renamed) {
        let Lens { keys, claim, known, stated, said, network } = self;
        keys.rename(now);
        claim.rename(now);
        for some in [known, stated] {
            some.rename(now);
        }
        said.rename(now);
        network.rename(now);
    }
}

impl Holds for Focused {
    fn rename(&mut self, now: &Renamed) {
        let Focused { lenses, given, spilled, presumed } = self;
        lenses.rename(now);
        given.rename(now);
        for some in [spilled, presumed] {
            some.rename(now);
        }
    }
}

impl Holds for Case {
    fn rename(&mut self, now: &Renamed) {
        let Case { given, own: _, before, after, claims, counts, tallies, implied, known, focus, chosen, network, keys, spilled, presumed, at, risky, sides, denied, settled, aside } = self;
        for some in [given, network, at] {
            some.rename(now);
        }
        for some in [before, after] {
            some.rename(now);
        }
        for some in [claims, counts, tallies, known] {
            some.rename(now);
        }
        implied.rename(now);
        focus.rename(now);
        chosen.rename(now);
        keys.rename(now);
        for some in [spilled, presumed] {
            some.rename(now);
        }
        risky.rename(now);
        sides.rename(now);
        *denied = std::mem::take(denied).into_iter().map(|mut side| { side.rename(now); side }).collect();
        settled.rename(now);
        aside.rename(now);
    }
}

/// What came of one run of steps, and the terms with those that it made.
type Done<V> = Result<(Vec<V>, Terms, bool), Halt>;

impl Search<'_, '_> {
    /// What `work` makes of each step, by its place, in order. It may change nothing but the terms.
    pub(super) fn each_step<V: Holds + Send>(&mut self, work: impl Fn(&mut Search<'_, '_>, usize) -> Result<V, Halt> + Sync) -> Result<Vec<V>, Halt> {
        let steps = &self.system.transitions;
        self.terms.settle();
        let places: Vec<usize> = (0..steps.len()).collect();
        let runs: Vec<&[usize]> = places.chunk_by(|a, b| (steps[*a].slot, steps[*a].from) == (steps[*b].slot, steps[*b].from)).collect();
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(MOST).min(runs.len());
        let (next, done) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
        let one = || {
            while let Some((k, run)) = { let k = next.fetch_add(1, Relaxed); runs.get(k).map(|run| (k, run)) } {
                let mut own = self.apart(self.meter);
                own.generic.clone_from(&self.generic);
                let made: Result<Vec<V>, Halt> = run.iter().map(|place| work(&mut own, *place)).collect();
                let made: Done<V> = made.map(|made| (made, own.terms, own.seeks));
                done.lock().unwrap().push((k, made));
            }
        };
        if workers < 2 {
            one();
        } else {
            std::thread::scope(|scope| (0..workers).for_each(|_| drop(scope.spawn(one))));
        }
        let mut done: Vec<(usize, Done<V>)> = done.into_inner().unwrap();
        done.sort_by_key(|(k, _)| *k);
        let from = self.terms.len();
        let mut out = Vec::with_capacity(steps.len());
        let mut rest = Vec::with_capacity(done.len());
        for (_, made) in done {
            let (mut made, terms, seeks) = made?;
            let built = self.terms.len();
            let now = self.terms.absorb(&terms, from);
            made.rename(&now);
            rest.push(terms);
            out.extend(made);
            self.seeks |= seeks;
            self.meter.charge((self.terms.len() - built) as u64 * BUILT)?;
        }
        Terms::discard(rest);
        Ok(out)
    }
}
