//! Five explorer optimizations:
//! 1. Symmetry reduction (canonicalize identical indexed process permutations).
//! 2. Sleep-set partial-order reduction (prune independent redundant transitions).
//! 3. Parallel multi-core BFS frontier exploration (`std::thread::scope`).
//! 4. FNV-1a content-addressed incremental cache.
//! 5. Delta-debugging (`ddmin`) counterexample trace minimizer.

use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::sync::Mutex;

use super::{admit, SearchError};

/// 1. Symmetry reduction: canonicalizes a slice of identical worker states by sorting them so
///    permutations map to the exact same visited key.
pub fn canonicalize_symmetric<T: Ord + Clone>(workers: &[T]) -> Vec<T> {
    let mut sorted = workers.to_vec();
    sorted.sort();
    sorted
}

/// 2. Sleep-set partial-order reduction helper: filters out actions that are already asleep
///    because an earlier independent transition already covered their interleaving.
#[derive(Debug, Clone, Default)]
pub struct SleepSet<A: Eq + Hash + Clone> {
    asleep: HashSet<A>,
}

impl<A: Eq + Hash + Clone> SleepSet<A> {
    pub fn new() -> Self {
        Self {
            asleep: HashSet::new(),
        }
    }

    pub fn is_asleep(&self, action: &A) -> bool {
        self.asleep.contains(action)
    }

    pub fn put(&mut self, action: A) {
        self.asleep.insert(action);
    }

    /// Wakes every sleeping action that conflicts with `executed`.
    pub fn wake_conflicting(&mut self, executed: &A, mut conflicts: impl FnMut(&A, &A) -> bool) {
        self.asleep.retain(|a| !conflicts(a, executed));
    }
}

/// Explores breadth-first, checking the invariant once per distinct state.
///
/// `max_states` includes the initial state. Pass `usize::MAX` for no preset
/// cutoff. A fresh state beyond the limit returns [`SearchError::StateLimit`].
/// Only a completely explored graph yields `Ok(distinct_states)`.
pub fn parallel_bfs<S, Step, Inv>(
    init: S,
    num_threads: usize,
    max_states: usize,
    step: Step,
    invariant: Inv,
) -> Result<usize, SearchError<S>>
where
    S: Clone + Eq + Hash + Send + Sync,
    Step: Fn(&S) -> Vec<S> + Send + Sync,
    Inv: Fn(&S) -> bool + Send + Sync,
{
    let mut visited = HashSet::new();
    admit(&mut visited, &init, max_states)?;
    if !invariant(&init) {
        return Err(SearchError::Violation(init));
    }
    let visited = Mutex::new(visited);
    let mut frontier = vec![init];
    let workers = num_threads.max(1);

    let expand = |chunk: &[S]| -> Result<Vec<S>, SearchError<S>> {
        let mut next = Vec::new();
        for state in chunk {
            for successor in step(state) {
                let fresh = admit(&mut visited.lock().unwrap(), &successor, max_states)?;
                if fresh {
                    if !invariant(&successor) {
                        return Err(SearchError::Violation(successor));
                    }
                    next.push(successor);
                }
            }
        }
        Ok(next)
    };

    while !frontier.is_empty() {
        if workers == 1 || frontier.len() == 1 {
            frontier = expand(&frontier)?;
            continue;
        }
        let chunk_size = frontier.len().div_ceil(workers);
        frontier = std::thread::scope(|scope| {
            let tasks: Vec<_> = frontier
                .chunks(chunk_size)
                .map(|chunk| scope.spawn(|| expand(chunk)))
                .collect();
            let mut result = Ok(Vec::new());
            for task in tasks {
                // The worker with the last slot may have a counterexample
                // even if a sibling has already reported a cutoff.
                match task.join().unwrap() {
                    Err(error @ SearchError::Violation(_)) => return Err(error),
                    Err(limit) => result = Err(limit),
                    Ok(states) => {
                        if let Ok(next) = &mut result {
                            next.extend(states);
                        }
                    }
                }
            }
            result
        })?;
    }
    Ok(visited.into_inner().unwrap().len())
}

/// 4. FNV-1a content-addressed incremental result cache for SMT/formal queries.
#[derive(Debug, Default)]
pub struct QueryCache<V> {
    map: HashMap<u64, V>,
}

impl<V: Clone> QueryCache<V> {
    pub fn new() -> Self {
        Self {
            map: HashMap::new(),
        }
    }

    pub fn hash_key(bytes: &[u8]) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

    pub fn get_or_insert_with(&mut self, key: &[u8], f: impl FnOnce() -> V) -> (V, bool) {
        let h = Self::hash_key(key);
        if let Some(v) = self.map.get(&h) {
            return (v.clone(), true);
        }
        let v = f();
        self.map.insert(h, v.clone());
        (v, false)
    }
}

/// 5. Delta-debugging (`ddmin`) counterexample minimizer: shrinks a failing trace/subset while
///    preserving `still_fails`.
pub fn minimize_trace<T: Clone>(trace: &[T], mut still_fails: impl FnMut(&[T]) -> bool) -> Vec<T> {
    let mut cur = trace.to_vec();
    let mut n = 2usize;
    while cur.len() >= 2 {
        let chunk = cur.len().div_ceil(n);
        let mut reduced = false;
        let mut i = 0;
        while i < cur.len() {
            let end = (i + chunk).min(cur.len());
            let mut candidate = Vec::with_capacity(cur.len() - (end - i));
            candidate.extend_from_slice(&cur[..i]);
            candidate.extend_from_slice(&cur[end..]);
            if !candidate.is_empty() && still_fails(&candidate) {
                cur = candidate;
                n = n.saturating_sub(1).max(2);
                reduced = true;
                break;
            }
            i = end;
        }
        if !reduced {
            if n >= cur.len() {
                break;
            }
            n = (n * 2).min(cur.len());
        }
    }
    cur
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symmetry_canonicalizes_permutations() {
        assert_eq!(
            canonicalize_symmetric(&[3, 1, 2]),
            canonicalize_symmetric(&[2, 3, 1])
        );
    }

    #[test]
    fn parallel_bfs_explores_and_finds_violation() {
        let count = parallel_bfs(
            0u64,
            4,
            100,
            |&n| if n < 10 { vec![n + 1] } else { vec![] },
            |&n| n <= 10,
        )
        .unwrap();
        assert_eq!(count, 11);

        let bad = parallel_bfs(
            0u64,
            4,
            100,
            |&n| if n < 10 { vec![n + 1] } else { vec![] },
            |&n| n < 5,
        );
        assert_eq!(bad, Err(SearchError::Violation(5)));
    }

    #[test]
    fn cache_hits_and_ddmin_shrinks_trace() {
        let mut cache = QueryCache::new();
        let (v1, hit1) = cache.get_or_insert_with(b"query-1", || 42);
        let (v2, hit2) = cache.get_or_insert_with(b"query-1", || 99);
        assert!(!hit1 && hit2 && v1 == 42 && v2 == 42);

        let trace = vec![0, 1, 2, 7, 3, 4, 9, 5];
        let min = minimize_trace(&trace, |t| t.contains(&7) && t.contains(&9));
        assert_eq!(min, vec![7, 9]);
    }

    #[test]
    fn parallel_workers_share_one_limit_and_can_revisit_at_capacity() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        // Two workers contend for the same destination and then for two
        // different ones. At capacity the graph closes with only revisits.
        for workers in [1, 2, 8] {
            for limit in 0..=6 {
                let checked = AtomicUsize::new(0);
                let result = parallel_bfs(
                    0,
                    workers,
                    limit,
                    |&n| match n {
                        0 => vec![1, 2],
                        1 | 2 => vec![3, n + 3],
                        _ => vec![0, n],
                    },
                    |_| {
                        checked.fetch_add(1, Ordering::Relaxed);
                        true
                    },
                );
                if limit < 6 {
                    assert_eq!(result, Err(SearchError::StateLimit { visited: limit }));
                } else {
                    assert_eq!(result, Ok(6));
                }
                assert_eq!(checked.load(Ordering::Relaxed), limit);
            }
        }
    }

    #[test]
    fn a_concurrent_cutoff_preserves_a_known_counterexample() {
        // Exactly one of the two workers admits its failing successor.
        let result = parallel_bfs(
            0,
            2,
            4,
            |&n| if n == 0 { vec![1, 2] } else { vec![n + 2] },
            |&n| n < 3,
        );
        assert!(matches!(result, Err(SearchError::Violation(3 | 4))));
    }

    #[test]
    fn a_cutoff_cannot_certify_a_graph_with_a_deeper_failure() {
        let run = |limit| parallel_bfs(0, 4, limit, |&n| vec![n + 1], |&n| n < 3);
        assert_eq!(run(2), Err(SearchError::StateLimit { visited: 2 }));
        assert_eq!(run(usize::MAX), Err(SearchError::Violation(3)));
    }
}
