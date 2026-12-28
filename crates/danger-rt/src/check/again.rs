//! Takes some steps again once the search is over, to notice state that a model's `State` lacks.
//!
//! The search holds only if a step depends on the state it starts from and nothing else. A file, a
//! clock or a leaked pointer that a step reads breaks that, and shows where the same step from the
//! same state ends otherwise later on. Steps are chosen for each place in the program at states ever
//! further apart, so a search of any length takes about as many again.

use std::collections::HashMap;

use super::*;

/// The first states, of which each is looked at. Of the later ones only every [`STRIDE`]th is.
const EVERY: usize = 1024;
const STRIDE: usize = 64;
/// How many steps are taken again.
const MOST: usize = 512;

struct Taken<S> {
    state: Rc<S>,
    pid: usize,
    ends: u64,
}

pub(super) struct Again<S> {
    taken: Vec<Taken<S>>,
    /// For each place of each process, the state from which on its next step is taken.
    due: HashMap<(usize, u64), usize>,
}

/// All that one step can end in. It reads the claims too, which are code of the same model.
fn ends<M: Model>(state: &M::State, pid: usize, claims: &[Invariant<M::State>]) -> u64 {
    let mut all = StateHash(1);
    for step in successors::<M>(state, pid).take(64) {
        crate::hb::take();
        match step {
            Ok(Step::Ran(next)) => (0u8, next.state, next.sender, next.spurious).hash(&mut all),
            Ok(Step::Stopped(status)) => (1u8, status as u8).hash(&mut all),
            Err(StepError::Panic { message, .. }) => (2u8, message).hash(&mut all),
            Err(StepError::StepLimit) => 3u8.hash(&mut all),
        }
    }
    for claim in claims {
        ask("", "", || (claim.holds)(state)).ok().hash(&mut all);
    }
    all.finish()
}

impl<S: Clone> Again<S> {
    pub(super) fn new() -> Self {
        Again { taken: Vec::new(), due: HashMap::new() }
    }

    /// Whether `note` looks at the state numbered `at`.
    pub(super) fn wants(&self, at: usize) -> bool {
        self.taken.len() < MOST && (at < EVERY || at.is_multiple_of(STRIDE))
    }

    /// Takes the steps from the state numbered `at` that will be taken again.
    pub(super) fn note<M: Model<State = S>>(&mut self, state: &S, at: usize, processes: usize, claims: &[Invariant<S>]) {
        if at >= EVERY && !at.is_multiple_of(STRIDE) {
            return;
        }
        for pid in 0..processes {
            if self.taken.len() >= MOST {
                return;
            }
            let due = self.due.entry((pid, fingerprint(&M::location(state, pid)))).or_insert(at);
            if at >= *due {
                *due = 2 * at + 1;
                self.taken.push(Taken { state: Rc::new(state.clone()), pid, ends: ends::<M>(state, pid, claims) });
            }
        }
    }

    /// Who takes a step that now ends otherwise, and where. The second round takes the steps in
    /// another order, so a value that merely alternates shows too.
    pub(super) fn differs<M: Model<State = S>>(&self, claims: &[Invariant<S>]) -> Option<(String, String)> {
        let changed = |t: &&Taken<S>| ends::<M>(&t.state, t.pid, claims) != t.ends;
        let taken = self.taken.iter().find(changed).or_else(|| self.taken.iter().rev().find(changed))?;
        Some((M::process_name(taken.pid), M::location(&taken.state, taken.pid)))
    }
}
