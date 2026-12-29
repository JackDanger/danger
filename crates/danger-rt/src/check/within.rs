//! Bounds a `spec` that never ends by the program that refines it.
//!
//! A `spec` needs no limit of its own, as `Next` may always be enabled. The states that the program
//! maps to are the ones it was written for, so they serve as its `constraint`: a state outside of
//! them is checked and not left. Any set would do, since the answer names its bound.
use std::collections::{HashSet, VecDeque};
use std::hash::Hash;

use super::{fingerprint_pair, first_broken, successors, Model, Step};

/// How many states a search visits before it asks for a bound.
pub(super) const FREE: usize = 1_000_000;

pub struct Reached<A> {
    pub states: HashSet<A>,
    /// Whether the program has no other states.
    pub all: bool,
}

/// What the program's states map to. A step that panics leads nowhere.
pub fn reached<M: Model, A: Eq + Hash>(map: fn(&M::State) -> A) -> Reached<A> {
    let constraints = M::constraints();
    let first = M::init();
    let processes = M::processes(&first);
    let mut seen = HashSet::from([fingerprint_pair(&first)]);
    let mut out = Reached { states: HashSet::from([map(&first)]), all: true };
    let mut next = VecDeque::from([first]);
    while let Some(state) = next.pop_front() {
        if seen.len() > 1 && !matches!(first_broken("constraint", &constraints, &state), Ok(None)) {
            continue;
        }
        for pid in 0..processes {
            for step in successors::<M>(&state, pid) {
                crate::hb::take();
                let Ok(Step::Ran(step)) = step else { continue };
                if !seen.contains(&fingerprint_pair(&step.state)) {
                    if seen.len() == FREE {
                        out.all = false;
                        return out;
                    }
                    seen.insert(fingerprint_pair(&step.state));
                    out.states.insert(map(&step.state));
                    next.push_back(*step.state);
                }
            }
        }
    }
    out
}

pub(super) fn say(name: &str, states: usize, all: bool) {
    let program = if all { "the program's states map to".to_owned() } else { format!("the first {FREE} of the program's states map to") };
    super::tell(format_args!("{name} goes on past {FREE} states, so it is searched again up to the {states} states that {program}"));
    super::tell(format_args!("  To search it without this bound, pass --max-states N."));
}
