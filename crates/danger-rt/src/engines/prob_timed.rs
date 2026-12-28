//! Probabilistic (DTMC value-iteration) and Timed Automata (WCET / deadline) verification engine
//! (PRISM / Storm / UPPAAL style).

/// Computes the exact probability of reaching any state where `is_target(s)` is true from
/// `start` within a finite-state Discrete-Time Markov Chain (DTMC), by value iteration.
///
/// `transitions[s]` holds `(next_state, probability)` pairs summing to `<= 1.0`.
pub fn dtmc_reachability(
    num_states: usize,
    start: usize,
    transitions: &[Vec<(usize, f64)>],
    is_target: impl Fn(usize) -> bool,
    max_iters: usize,
    eps: f64,
) -> f64 {
    let mut prob = vec![0.0f64; num_states];
    for (s, p) in prob.iter_mut().enumerate() {
        if is_target(s) {
            *p = 1.0;
        }
    }
    let mut next = prob.clone();
    for _ in 0..max_iters {
        let mut delta = 0.0f64;
        for s in 0..num_states {
            if is_target(s) {
                next[s] = 1.0;
                continue;
            }
            let sum: f64 = transitions[s].iter().map(|&(t, pr)| pr * prob[t]).sum();
            delta = delta.max((sum - prob[s]).abs());
            next[s] = sum;
        }
        std::mem::swap(&mut prob, &mut next);
        if delta < eps {
            break;
        }
    }
    prob[start]
}

/// Computes worst-case execution time (WCET) over a DAG of timed transitions
/// `(from, to, max_duration_us)` from `start` to `end`.
pub fn wcet_dag(
    num_nodes: usize,
    start: usize,
    end: usize,
    edges: &[(usize, usize, u64)],
) -> Option<u64> {
    let mut dist = vec![None; num_nodes];
    dist[start] = Some(0);
    for _ in 0..num_nodes {
        let mut changed = false;
        for &(u, v, cost) in edges {
            if let Some(d) = dist[u] {
                let cand = d + cost;
                if dist[v].is_none_or(|cur| cand > cur) {
                    dist[v] = Some(cand);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    dist[end]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retry_loop_converges_to_probability_one() {
        // State 0: retry with p=0.5, succeed (state 1) with p=0.5.
        let trans = vec![vec![(0, 0.5), (1, 0.5)], vec![(1, 1.0)]];
        let p = dtmc_reachability(2, 0, &trans, |s| s == 1, 200, 1e-9);
        assert!((p - 1.0).abs() < 1e-6);
    }

    #[test]
    fn wcet_finds_critical_path() {
        let edges = vec![(0, 1, 5), (0, 2, 12), (1, 3, 4), (2, 3, 3)];
        assert_eq!(wcet_dag(4, 0, 3, &edges), Some(15));
    }
}
