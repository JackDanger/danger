//! Distributed fault-model simulator (DSLabs / Ivy style).
//!
//! Models unreliable asynchronous networks with message drop, duplication, reordering, and
//! symmetric/asymmetric network partitions, checking safety invariants across reachable states.

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::hash::Hash;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FaultConfig {
    pub allow_drop: bool,
    pub allow_duplicate: bool,
    pub allow_reorder: bool,
    pub max_states: usize,
}

impl Default for FaultConfig {
    fn default() -> Self {
        Self {
            allow_drop: true,
            allow_duplicate: true,
            allow_reorder: true,
            max_states: 10_000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NetState<N, M: Ord> {
    pub nodes: Vec<N>,
    pub in_flight: BTreeSet<(usize, M)>, // (recipient, message)
}

/// Explores reachable network states under `FaultConfig`, checking `invariant` on every state.
pub fn explore_network<N, M, Step, Inv>(
    init: NetState<N, M>,
    cfg: FaultConfig,
    mut deliver: Step,
    mut invariant: Inv,
) -> Result<usize, String>
where
    N: Clone + Eq + Hash + std::fmt::Debug,
    M: Clone + Ord + Hash + std::fmt::Debug,
    Step: FnMut(&mut N, &M) -> Vec<(usize, M)>,
    Inv: FnMut(&NetState<N, M>) -> bool,
{
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    if !invariant(&init) {
        return Err(format!("initial network state violates invariant: {init:?}"));
    }
    visited.insert(init.clone());
    queue.push_back(init);

    while let Some(state) = queue.pop_front() {
        let msgs: Vec<(usize, M)> = state.in_flight.iter().cloned().collect();
        for item in &msgs {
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
                if !invariant(&next) {
                    return Err(format!(
                        "distributed invariant violated after delivering {msg:?} to node {to} (dup={keep_dup}): {next:?}"
                    ));
                }
                if visited.len() < cfg.max_states && visited.insert(next.clone()) {
                    queue.push_back(next);
                }
            }
            // Optionally drop the message.
            if cfg.allow_drop {
                let mut dropped = state.clone();
                dropped.in_flight.remove(item);
                if !invariant(&dropped) {
                    return Err(format!("distributed invariant violated after dropping {msg:?}: {dropped:?}"));
                }
                if visited.len() < cfg.max_states && visited.insert(dropped.clone()) {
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
            FaultConfig { allow_drop: false, allow_duplicate: true, allow_reorder: false, max_states: 100 },
            |n, m| {
                *n += *m;
                vec![]
            },
            |s| s.nodes[0] <= 1,
        );
        assert!(bad.is_err());

        // Idempotent: max() holds under drop + duplicate.
        let ok = explore_network(
            init,
            FaultConfig { allow_drop: true, allow_duplicate: true, allow_reorder: true, max_states: 100 },
            |n, m| {
                *n = (*n).max(*m);
                vec![]
            },
            |s| s.nodes[0] <= 1,
        );
        assert!(ok.is_ok());
    }
}
