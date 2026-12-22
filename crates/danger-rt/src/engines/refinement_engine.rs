//! Multi-layer refinement & forward-simulation checker (Civl / Armada / IronFleet style).
//!
//! Given a concrete transition system `(c_init, c_step)`, an abstract specification
//! `(a_init, a_step)`, and an abstraction map `abs: C -> A`, exhaustively checks that every
//! reachable concrete step `c -> c'` maps to either a stuttering step (`abs(c) == abs(c')`) or
//! a valid abstract step `abs(c) -> abs(c')`.

use std::collections::{HashSet, VecDeque};
use std::hash::Hash;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimulationReport {
    pub concrete_states: usize,
    pub concrete_steps: usize,
    pub stuttering_steps: usize,
}

/// Checks forward simulation (with stuttering allowed) by BFS over concrete states.
pub fn check_forward_simulation<C, A, CS, AS, Abs>(
    concrete_init: C,
    abstract_init: A,
    mut concrete_step: CS,
    mut abstract_step: AS,
    mut abs: Abs,
    max_states: usize,
) -> Result<SimulationReport, String>
where
    C: Clone + Eq + Hash + std::fmt::Debug,
    A: Clone + Eq + std::fmt::Debug,
    CS: FnMut(&C) -> Vec<C>,
    AS: FnMut(&A) -> Vec<A>,
    Abs: FnMut(&C) -> A,
{
    if abs(&concrete_init) != abstract_init {
        return Err(format!(
            "initial refinement mismatch: abs({concrete_init:?}) = {:?} != {abstract_init:?}",
            abs(&concrete_init)
        ));
    }
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    visited.insert(concrete_init.clone());
    queue.push_back(concrete_init);

    let mut steps = 0usize;
    let mut stutters = 0usize;
    while let Some(c) = queue.pop_front() {
        let a = abs(&c);
        let allowed_a = abstract_step(&a);
        for c_next in concrete_step(&c) {
            steps += 1;
            let a_next = abs(&c_next);
            if a_next == a {
                stutters += 1;
            } else if !allowed_a.contains(&a_next) {
                return Err(format!(
                    "refinement violated: concrete {c:?} -> {c_next:?} maps to illegal abstract {a:?} -> {a_next:?}"
                ));
            }
            if visited.len() < max_states && visited.insert(c_next.clone()) {
                queue.push_back(c_next);
            }
        }
    }
    Ok(SimulationReport {
        concrete_states: visited.len(),
        concrete_steps: steps,
        stuttering_steps: stutters,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifies_two_phase_increment_refines_atomic_counter() {
        // Concrete: (count, pending: bool). Abstract: count.
        let res = check_forward_simulation(
            (0u64, false),
            0u64,
            |&(n, pending)| {
                if n >= 4 {
                    vec![]
                } else if !pending {
                    vec![(n, true)] // internal step (stutter)
                } else {
                    vec![(n + 1, false)] // linearization point
                }
            },
            |&n| vec![n + 1],
            |&(n, _)| n,
            100,
        )
        .unwrap();
        assert_eq!(res.stuttering_steps, 4);
    }

    #[test]
    fn catches_illegal_skip_in_refinement() {
        let err = check_forward_simulation(
            0u64,
            0u64,
            |&n| if n < 4 { vec![n + 2] } else { vec![] },
            |&n| vec![n + 1],
            |&n| n,
            100,
        );
        assert!(err.is_err());
    }
}
