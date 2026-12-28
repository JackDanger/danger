//! Multi-layer refinement & forward-simulation checker (Civl / Armada / IronFleet style).
//!
//! Given a concrete transition system `(c_init, c_step)`, an abstract specification
//! `(a_init, a_step)`, and an abstraction map `abs: C -> A`, exhaustively checks that every
//! reachable concrete step `c -> c'` maps to either a stuttering step (`abs(c) == abs(c')`) or
//! a valid abstract step `abs(c) -> abs(c')`.

use std::collections::{HashSet, VecDeque};
use std::hash::Hash;

use super::{admit, SearchError};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimulationReport {
    pub concrete_states: usize,
    pub concrete_steps: usize,
    pub stuttering_steps: usize,
}

/// Checks forward simulation, including transitions back to known states.
///
/// `max_states` counts distinct concrete states including the initial one.
/// Use `usize::MAX` for no preset cutoff. A partial exploration returns
/// [`SearchError::StateLimit`] instead of a simulation report.
pub fn check_forward_simulation<C, A, CS, AS, Abs>(
    concrete_init: C,
    abstract_init: A,
    mut concrete_step: CS,
    mut abstract_step: AS,
    mut abs: Abs,
    max_states: usize,
) -> Result<SimulationReport, SearchError<String>>
where
    C: Clone + Eq + Hash + std::fmt::Debug,
    A: Clone + Eq + std::fmt::Debug,
    CS: FnMut(&C) -> Vec<C>,
    AS: FnMut(&A) -> Vec<A>,
    Abs: FnMut(&C) -> A,
{
    let mut visited = HashSet::new();
    admit(&mut visited, &concrete_init, max_states)?;
    let initial = abs(&concrete_init);
    if initial != abstract_init {
        return Err(SearchError::Violation(format!(
            "initial refinement mismatch: abs({concrete_init:?}) = {initial:?} != {abstract_init:?}"
        )));
    }
    let mut queue = VecDeque::from([concrete_init]);

    let mut steps = 0usize;
    let mut stutters = 0usize;
    while let Some(c) = queue.pop_front() {
        let a = abs(&c);
        let allowed_a = abstract_step(&a);
        for c_next in concrete_step(&c) {
            let fresh = admit(&mut visited, &c_next, max_states)?;
            // A known destination can still have an illegal incoming step.
            steps += 1;
            let a_next = abs(&c_next);
            if a_next == a {
                stutters += 1;
            } else if !allowed_a.contains(&a_next) {
                return Err(SearchError::Violation(format!(
                    "refinement violated: concrete {c:?} -> {c_next:?} maps to illegal abstract {a:?} -> {a_next:?}"
                )));
            }
            if fresh {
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
        assert!(matches!(err, Err(SearchError::Violation(_))));
    }

    #[test]
    fn exact_budget_still_checks_every_edge() {
        let run = |max_states| {
            check_forward_simulation(
                0,
                0,
                |&n| vec![1 - n, n],
                |&n| vec![1 - n],
                |&n| n,
                max_states,
            )
        };
        assert_eq!(run(0), Err(SearchError::StateLimit { visited: 0 }));
        assert_eq!(run(1), Err(SearchError::StateLimit { visited: 1 }));
        assert_eq!(
            run(2),
            Ok(SimulationReport {
                concrete_states: 2,
                concrete_steps: 4,
                stuttering_steps: 2
            })
        );
    }

    #[test]
    fn an_illegal_edge_back_to_the_initial_state_is_a_violation() {
        let result = check_forward_simulation(0, 0, |&n| vec![1 - n], |&n| vec![n + 1], |&n| n, 2);
        assert!(matches!(result, Err(SearchError::Violation(_))));
    }
}
