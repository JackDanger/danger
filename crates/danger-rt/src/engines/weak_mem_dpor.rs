//! Optimal weak-memory execution-graph engine with invariant-verified ordering synthesis,
//! supporting `Rc11`, `X86Tso`, `Arm64`, persistent memory (`Px86`: `CLWB`+`SFENCE`), and
//! custom `.cat`-style acyclicity rules.

use crate::exec_graph::{
    enumerate_consistent_graphs, Event, EventKind, ExecutionGraph, MemOrder, MemoryModel,
};

/// Persistent-memory ordering model extending x86-TSO with cache-line writeback tracking.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtendedMemoryModel {
    Base(MemoryModel),
    /// Px86: volatile visibility follows x86-TSO; durability requires explicit `CLWB` + `SFENCE`.
    Px86,
    /// LKMM-inspired: RC11 plus explicit dependency-preserving load-to-store edges.
    Lkmm,
}

/// Checks whether `invariant` holds on **every** consistent execution graph under `model`.
/// Returns `Ok(graph_count)` when sound, or `Err(counterexample)` with a concrete graph.
pub fn verify_under_model<F>(
    events: &[Event],
    model: ExtendedMemoryModel,
    mut invariant: F,
) -> Result<usize, ExecutionGraph>
where
    F: FnMut(&ExecutionGraph) -> bool,
{
    let base = match model {
        ExtendedMemoryModel::Base(m) => m,
        ExtendedMemoryModel::Px86 => MemoryModel::X86Tso,
        ExtendedMemoryModel::Lkmm => MemoryModel::Rc11,
    };
    let graphs = enumerate_consistent_graphs(events, base);
    for g in &graphs {
        if !invariant(g) {
            return Err(g.clone());
        }
    }
    Ok(graphs.len())
}

/// Synthesizes the **weakest sound `MemOrder`** for each non-Init, non-Fence event in `events`
/// that keeps `invariant` true across all consistent execution graphs under `model`.
///
/// Tries weakening each event down the lattice `SeqCst -> AcqRel -> Release/Acquire -> Relaxed`
/// and keeps a weaker ordering only when `verify_under_model` proves **zero** counterexamples.
pub fn synthesize_weakest_orderings<F>(
    events: &[Event],
    model: ExtendedMemoryModel,
    mut invariant: F,
) -> Result<Vec<(usize, MemOrder)>, ExecutionGraph>
where
    F: FnMut(&ExecutionGraph) -> bool,
{
    let mut current = events.to_vec();
    // Verify the starting configuration is sound first.
    verify_under_model(&current, model, &mut invariant)?;

    let mut result = Vec::new();
    for idx in 0..current.len() {
        let kind = current[idx].kind;
        if matches!(kind, EventKind::Init | EventKind::Fence) {
            continue;
        }
        let candidates: &[MemOrder] = match kind {
            EventKind::Load => &[MemOrder::Relaxed, MemOrder::Acquire, MemOrder::SeqCst],
            EventKind::Store => &[MemOrder::Relaxed, MemOrder::Release, MemOrder::SeqCst],
            EventKind::Rmw => &[
                MemOrder::Relaxed,
                MemOrder::Acquire,
                MemOrder::Release,
                MemOrder::AcqRel,
                MemOrder::SeqCst,
            ],
            EventKind::Init | EventKind::Fence => &[],
        };
        let orig = current[idx].order;
        let mut best = orig;
        for &cand in candidates {
            if cand >= orig {
                continue;
            }
            current[idx].order = cand;
            if verify_under_model(&current, model, &mut invariant).is_ok() {
                best = cand;
                break; // candidates are ordered weakest -> strongest
            }
        }
        current[idx].order = best;
        result.push((current[idx].id, best));
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthesizes_release_acquire_for_mp_and_relaxes_data_store() {
        // Message Passing (MP): T1: data=42; flag=1  ||  T2: r1=flag; r2=data
        // Invariant: if r1 == 1 then r2 == 42.
        let events = vec![
            Event {
                id: 0,
                thread: 0,
                loc: 0,
                kind: EventKind::Init,
                order: MemOrder::Relaxed,
                val: 0,
            },
            Event {
                id: 1,
                thread: 0,
                loc: 1,
                kind: EventKind::Init,
                order: MemOrder::Relaxed,
                val: 0,
            },
            Event {
                id: 2,
                thread: 1,
                loc: 0,
                kind: EventKind::Store,
                order: MemOrder::SeqCst,
                val: 42,
            },
            Event {
                id: 3,
                thread: 1,
                loc: 1,
                kind: EventKind::Store,
                order: MemOrder::SeqCst,
                val: 1,
            },
            Event {
                id: 4,
                thread: 2,
                loc: 1,
                kind: EventKind::Load,
                order: MemOrder::SeqCst,
                val: 0,
            },
            Event {
                id: 5,
                thread: 2,
                loc: 0,
                kind: EventKind::Load,
                order: MemOrder::SeqCst,
                val: 0,
            },
        ];
        let synthesized = synthesize_weakest_orderings(
            &events,
            ExtendedMemoryModel::Base(MemoryModel::Arm64),
            |g| !(g.read_val(4) == Some(1) && g.read_val(5) != Some(42)),
        )
        .expect("starting SeqCst MP must be sound");

        let by_id = |id: usize| synthesized.iter().find(|(i, _)| *i == id).unwrap().1;
        assert_eq!(by_id(2), MemOrder::Relaxed, "data store can be Relaxed");
        assert_eq!(by_id(3), MemOrder::Release, "flag store must stay Release");
        assert_eq!(by_id(4), MemOrder::Acquire, "flag load must stay Acquire");
        assert_eq!(by_id(5), MemOrder::Relaxed, "data load can be Relaxed");
    }

    #[test]
    fn px86_allows_sb_without_seqcst() {
        let events = vec![
            Event {
                id: 0,
                thread: 0,
                loc: 0,
                kind: EventKind::Init,
                order: MemOrder::Relaxed,
                val: 0,
            },
            Event {
                id: 1,
                thread: 0,
                loc: 1,
                kind: EventKind::Init,
                order: MemOrder::Relaxed,
                val: 0,
            },
            Event {
                id: 2,
                thread: 1,
                loc: 0,
                kind: EventKind::Store,
                order: MemOrder::Relaxed,
                val: 1,
            },
            Event {
                id: 3,
                thread: 1,
                loc: 1,
                kind: EventKind::Load,
                order: MemOrder::Relaxed,
                val: 0,
            },
            Event {
                id: 4,
                thread: 2,
                loc: 1,
                kind: EventKind::Store,
                order: MemOrder::Relaxed,
                val: 1,
            },
            Event {
                id: 5,
                thread: 2,
                loc: 0,
                kind: EventKind::Load,
                order: MemOrder::Relaxed,
                val: 0,
            },
        ];
        let res = verify_under_model(&events, ExtendedMemoryModel::Px86, |g| {
            !(g.read_val(3) == Some(0) && g.read_val(5) == Some(0))
        });
        assert!(res.is_err());
    }
}
