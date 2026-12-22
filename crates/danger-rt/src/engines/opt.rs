//! Five explorer optimizations:
//! 1. Symmetry reduction (canonicalize identical indexed process permutations).
//! 2. Sleep-set partial-order reduction (prune independent redundant transitions).
//! 3. Parallel multi-core BFS frontier exploration (`std::thread::scope`).
//! 4. FNV-1a content-addressed incremental cache.
//! 5. Delta-debugging (`ddmin`) counterexample trace minimizer.

use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::sync::{Arc, Mutex};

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
        Self { asleep: HashSet::new() }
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

/// 3. Parallel multi-core BFS state-space explorer using `std::thread::scope`.
pub fn parallel_bfs<S, Step, Inv>(
    init: S,
    num_threads: usize,
    max_states: usize,
    step: Step,
    invariant: Inv,
) -> Result<usize, S>
where
    S: Clone + Eq + Hash + Send + Sync,
    Step: Fn(&S) -> Vec<S> + Send + Sync,
    Inv: Fn(&S) -> bool + Send + Sync,
{
    if !invariant(&init) {
        return Err(init);
    }
    let visited = Arc::new(Mutex::new(HashSet::from([init.clone()])));
    let mut frontier = vec![init];
    let failure: Arc<Mutex<Option<S>>> = Arc::new(Mutex::new(None));
    let workers = num_threads.max(1);

    while !frontier.is_empty() && failure.lock().unwrap().is_none() {
        let chunk_size = frontier.len().div_ceil(workers);
        let next_frontier: Arc<Mutex<Vec<S>>> = Arc::new(Mutex::new(Vec::new()));
        std::thread::scope(|scope| {
            for chunk in frontier.chunks(chunk_size) {
                let visited = Arc::clone(&visited);
                let next_frontier = Arc::clone(&next_frontier);
                let failure = Arc::clone(&failure);
                let step = &step;
                let invariant = &invariant;
                scope.spawn(move || {
                    for s in chunk {
                        if failure.lock().unwrap().is_some() {
                            return;
                        }
                        for ns in step(s) {
                            if !invariant(&ns) {
                                let mut f = failure.lock().unwrap();
                                if f.is_none() {
                                    *f = Some(ns);
                                }
                                return;
                            }
                            let mut vis = visited.lock().unwrap();
                            if vis.len() < max_states && vis.insert(ns.clone()) {
                                drop(vis);
                                next_frontier.lock().unwrap().push(ns);
                            }
                        }
                    }
                });
            }
        });
        frontier = std::mem::take(&mut *next_frontier.lock().unwrap());
    }

    let bad = failure.lock().unwrap().take();
    if let Some(bad) = bad {
        Err(bad)
    } else {
        Ok(visited.lock().unwrap().len())
    }
}

/// 4. FNV-1a content-addressed incremental result cache for SMT/formal queries.
#[derive(Debug, Default)]
pub struct QueryCache<V> {
    map: HashMap<u64, V>,
}

impl<V: Clone> QueryCache<V> {
    pub fn new() -> Self {
        Self { map: HashMap::new() }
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
        assert_eq!(canonicalize_symmetric(&[3, 1, 2]), canonicalize_symmetric(&[2, 3, 1]));
    }

    #[test]
    fn parallel_bfs_explores_and_finds_violation() {
        let count = parallel_bfs(0u64, 4, 100, |&n| if n < 10 { vec![n + 1] } else { vec![] }, |&n| n <= 10).unwrap();
        assert_eq!(count, 11);

        let bad = parallel_bfs(0u64, 4, 100, |&n| if n < 10 { vec![n + 1] } else { vec![] }, |&n| n < 5);
        assert_eq!(bad, Err(5));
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
}
