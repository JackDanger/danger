//! What each attempt of a search came to, for whoever makes the same one again. Attempts that run ahead of the search
//! are mostly the ones that it makes next. The answers of the solver alone would leave the work of building the steps
//! and reading each claim at each of them.

use super::Tried;
use super::saved::trail;
use super::solver::{Halt, Meter};
use std::collections::HashMap;
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::Duration;

pub(super) struct Ended {
    pub tried: Tried,
    pub spent: u64,
    pub notes: Vec<trail::Note>,
    /// It ran ahead and so left out what a question needs that rests on all facts at once.
    pub partly_noted: bool,
}

/// Each attempt by its name. One without an outcome is on its way. It lives as long as the command that searches.
#[derive(Default)]
pub(super) struct Shared {
    all: Mutex<HashMap<String, Option<Arc<Ended>>>>,
    changed: Condvar,
}

/// The duty to make an attempt that nobody else makes. Whoever waits for it goes on once this is gone.
pub(super) struct Duty<'s> {
    shared: &'s Shared,
    name: String,
}

pub(super) enum Turn<'s> {
    Known(Arc<Ended>),
    Ours(Duty<'s>),
}

impl Shared {
    /// What the attempt `name` came to, once whoever is at it is done. `meter` says how long to wait.
    pub fn take(&self, name: &str, meter: &Meter) -> Result<Turn<'_>, Halt> {
        let mut all = self.all.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            match all.get(name) {
                Some(Some(ended)) => return Ok(Turn::Known(ended.clone())),
                Some(None) => {
                    meter.charge(0)?;
                    all = self.changed.wait_timeout(all, Duration::from_millis(20)).unwrap_or_else(PoisonError::into_inner).0;
                }
                None => {
                    all.insert(name.to_owned(), None);
                    return Ok(Turn::Ours(Duty { shared: self, name: name.to_owned() }));
                }
            }
        }
    }
}

impl Duty<'_> {
    pub fn done(self, ended: Ended) {
        self.shared.all.lock().unwrap_or_else(PoisonError::into_inner).insert(self.name.clone(), Some(Arc::new(ended)));
    }
}

impl Drop for Duty<'_> {
    fn drop(&mut self) {
        let mut all = self.shared.all.lock().unwrap_or_else(PoisonError::into_inner);
        if matches!(all.get(&self.name), Some(None)) {
            all.remove(&self.name);
        }
        self.shared.changed.notify_all();
    }
}

#[cfg(test)]
mod tests {
    use super::super::solver::Guard;
    use super::*;
    use std::time::Instant;

    fn meter() -> Meter {
        Meter::new(1_000, Instant::now() + Duration::from_secs(60))
    }

    fn ended(missed: usize) -> Ended {
        Ended { tried: Tried { missed, ..Tried::default() }, spent: 7, notes: Vec::new(), partly_noted: false }
    }

    fn ours<'s>(shared: &'s Shared, name: &str) -> Duty<'s> {
        match shared.take(name, &meter()) {
            Ok(Turn::Ours(duty)) => duty,
            _ => panic!("nobody else is at `{name}`"),
        }
    }

    fn missed(shared: &Shared, name: &str) -> Option<usize> {
        match shared.take(name, &meter()) {
            Ok(Turn::Known(ended)) => Some(ended.tried.missed),
            _ => None,
        }
    }

    #[test]
    fn an_attempt_is_made_once_and_whoever_makes_the_same_one_waits_for_it() {
        let shared = Shared::default();
        let duty = ours(&shared, "a");
        std::thread::scope(|s| {
            let waits = s.spawn(|| missed(&shared, "a"));
            drop(ours(&shared, "b"));
            duty.done(ended(3));
            assert_eq!(waits.join().unwrap(), Some(3));
        });
        assert_eq!(missed(&shared, "a"), Some(3));
    }

    #[test]
    fn an_attempt_that_did_not_end_is_made_again() {
        let shared = Shared::default();
        drop(ours(&shared, "a"));
        ours(&shared, "a").done(ended(1));
        assert_eq!(missed(&shared, "a"), Some(1));
    }

    #[test]
    fn who_waits_for_an_attempt_stops_once_nobody_wants_it() {
        let shared = Shared::default();
        let _duty = ours(&shared, "a");
        let (outer, unwanted) = Guard::from(Instant::now() + Duration::from_secs(60)).unless();
        let (inner, _) = outer.unless();
        unwanted.raise();
        assert!(matches!(shared.take("a", &Meter::new(1_000, inner)), Err(Halt::Clock)));
    }
}
