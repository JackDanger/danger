//! Distributed fault-model simulator (DSLabs / Ivy style).
//!
//! Models unreliable asynchronous networks with message drop, duplication, reordering, and
//! symmetric/asymmetric network partitions, checking safety invariants across reachable states.

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::hash::Hash;

use super::{admit, SearchError};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FaultConfig {
    pub allow_drop: bool,
    pub allow_duplicate: bool,
    pub allow_reorder: bool,
    /// Counts distinct network states, including the initial state.
    /// Defaults to `usize::MAX`. Set a finite limit for unbounded protocols.
    pub max_states: usize,
}

impl Default for FaultConfig {
    fn default() -> Self {
        Self {
            allow_drop: true,
            allow_duplicate: true,
            allow_reorder: true,
            max_states: usize::MAX,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NetState<N, M: Ord> {
    pub nodes: Vec<N>,
    pub in_flight: BTreeSet<(usize, M)>, // (recipient, message)
}

/// Checks `invariant` on every distinct state reachable under `cfg`.
///
/// Returns the state count once the queue drains. Any delivery or drop that
/// requires a fresh state beyond the limit returns [`SearchError::StateLimit`].
pub fn explore_network<N, M, Step, Inv>(
    init: NetState<N, M>,
    cfg: FaultConfig,
    mut deliver: Step,
    mut invariant: Inv,
) -> Result<usize, SearchError<String>>
where
    N: Clone + Eq + Hash + std::fmt::Debug,
    M: Clone + Ord + Hash + std::fmt::Debug,
    Step: FnMut(&mut N, &M) -> Vec<(usize, M)>,
    Inv: FnMut(&NetState<N, M>) -> bool,
{
    let mut visited = HashSet::new();
    admit(&mut visited, &init, cfg.max_states)?;
    if !invariant(&init) {
        return Err(SearchError::Violation(format!(
            "initial network state violates invariant: {init:?}"
        )));
    }
    let mut queue = VecDeque::from([init]);

    while let Some(state) = queue.pop_front() {
        for item in &state.in_flight {
            let (to, msg) = item;
            // Deliver normally (and optionally keep a duplicate in flight).
            for keep_dup in [false, true] {
                if keep_dup && !cfg.allow_duplicate {
                    continue;
                }
                let mut next = state.clone();
                if !keep_dup {
                    next.in_flight.remove(item);
                }
                let outgoing = deliver(&mut next.nodes[*to], msg);
                for out in outgoing {
                    next.in_flight.insert(out);
                }
                if admit(&mut visited, &next, cfg.max_states)? {
                    if !invariant(&next) {
                        return Err(SearchError::Violation(format!(
                            "distributed invariant violated after delivering {msg:?} to node {to} (dup={keep_dup}): {next:?}"
                        )));
                    }
                    queue.push_back(next);
                }
            }
            // Optionally drop the message.
            if cfg.allow_drop {
                let mut dropped = state.clone();
                dropped.in_flight.remove(item);
                if admit(&mut visited, &dropped, cfg.max_states)? {
                    if !invariant(&dropped) {
                        return Err(SearchError::Violation(format!(
                            "distributed invariant violated after dropping {msg:?}: {dropped:?}"
                        )));
                    }
                    queue.push_back(dropped);
                }
            }
        }
    }
    Ok(visited.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn duplicate_delivery_breaks_non_idempotent_receiver_but_passes_idempotent() {
        let init = NetState {
            nodes: vec![0u64],
            in_flight: BTreeSet::from([(0usize, 1u64)]),
        };
        // Non-idempotent: += breaks under duplicate delivery.
        let bad = explore_network(
            init.clone(),
            FaultConfig {
                allow_drop: false,
                allow_duplicate: true,
                allow_reorder: false,
                max_states: 100,
            },
            |n, m| {
                *n += *m;
                vec![]
            },
            |s| s.nodes[0] <= 1,
        );
        assert!(matches!(bad, Err(SearchError::Violation(_))));

        // Idempotent: max() holds under drop + duplicate.
        let ok = explore_network(
            init,
            FaultConfig {
                allow_drop: true,
                allow_duplicate: true,
                allow_reorder: true,
                max_states: 100,
            },
            |n, m| {
                *n = (*n).max(*m);
                vec![]
            },
            |s| s.nodes[0] <= 1,
        );
        assert!(ok.is_ok());
    }

    #[test]
    fn counts_delivery_drop_and_duplicate_at_the_boundary() {
        let run = |max_states, resend| {
            explore_network(
                NetState {
                    nodes: vec![()],
                    in_flight: BTreeSet::from([(0, ())]),
                },
                FaultConfig {
                    max_states,
                    ..FaultConfig::default()
                },
                |_, _| if resend { vec![(0, ())] } else { vec![] },
                |_| true,
            )
        };
        // With a resend only the drop discovers a new state. Otherwise
        // delivery discovers it first and dropping revisits it at capacity.
        for resend in [false, true] {
            assert_eq!(run(0, resend), Err(SearchError::StateLimit { visited: 0 }));
            assert_eq!(run(1, resend), Err(SearchError::StateLimit { visited: 1 }));
            assert_eq!(run(2, resend), Ok(2));
        }
    }

    #[test]
    fn finite_protocol_can_outgrow_the_old_default() {
        let result = explore_network(
            NetState {
                nodes: vec![0usize],
                in_flight: BTreeSet::from([(0, ())]),
            },
            FaultConfig {
                allow_duplicate: false,
                allow_drop: false,
                ..FaultConfig::default()
            },
            |n, _| {
                *n += 1;
                if *n < 10_000 {
                    vec![(0, ())]
                } else {
                    vec![]
                }
            },
            |_| true,
        );
        assert_eq!(result, Ok(10_001));
    }

    #[test]
    fn explicit_limit_stops_unbounded_duplicate_delivery() {
        let result = explore_network(
            NetState {
                nodes: vec![0usize],
                in_flight: BTreeSet::from([(0, ())]),
            },
            FaultConfig {
                max_states: 8,
                ..FaultConfig::default()
            },
            |n, _| {
                *n += 1;
                vec![]
            },
            |_| true,
        );
        assert_eq!(result, Err(SearchError::StateLimit { visited: 8 }));
    }
}
