use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
struct Collision(usize);

impl Hash for Collision {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(7);
    }
}

// Every state has the same fingerprint. Choice 0 stutters, choice 1
// moves forward. State 4 returns to the root, a non-tree edge.
struct Cycle;
impl Model for Cycle {
    type State = Collision;
    fn init() -> Collision { Collision(0) }
    fn processes(_: &Collision) -> usize { 1 }
    fn process_name(_: usize) -> String { "worker".into() }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(_: &Collision, _: usize) -> bool { false }
    fn step(s: &mut Collision, _: usize, oracle: &mut Oracle) -> Status {
        s.0 = (s.0 + oracle.choose(2)) % 5;
        Status::Ran
    }
    fn location(_: &Collision, _: usize) -> String { "tick".into() }
    fn describe(s: &Collision) -> Vec<(String, String)> { vec![("counter".into(), s.0.to_string())] }
    fn invariants() -> Vec<Invariant<Collision>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<Collision>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<Collision>>> { Vec::new() }
}

fn cycle(limit: usize) -> (Explorer<Cycle>, Options) {
    let options = Options { max_states: limit, check_liveness: true };
    let history = History::with_settings(4, std::path::PathBuf::new(), 0);
    let mut ex = Explorer::new("collisions", &options, history);
    // Evict the root and every preceding state before the back edge.
    ex.keep = 1;
    (ex, options)
}

#[test]
fn colliding_revisits_close_the_cycle_at_exact_capacity() {
    let (ex, options) = cycle(5);
    assert!(matches!(ex.run(&options), Ok(Verdict::Pass)));
    let (ex, options) = cycle(4);
    assert!(matches!(ex.run(&options), Ok(Verdict::Incomplete)));
}

#[test]
fn colliding_failure_replays_the_correct_choice_after_eviction() {
    let (mut ex, options) = cycle(5);
    ex.invariants.push(Invariant { name: "under_four".into(), holds: Box::new(|s| s.0 < 4) });
    assert!(matches!(ex.run(&options), Ok(Verdict::Fail)));
}

#[test]
fn exhausted_storage_cannot_finish_a_search() {
    let (mut ex, options) = cycle(5);
    ex.history = History::with_settings(2, std::path::PathBuf::new(), 0);
    assert!(ex.run(&options).is_err());
}

#[derive(Debug, Clone, Eq, PartialEq)]
struct TestState {
    g: Collision,
    workers: Vec<Collision>,
    net: crate::Net<Collision>,
}

crate::model_snapshots!(TestSnapshots, TestState, Collision, Collision, { workers: Collision });

fn snapshot(id: usize) -> TestState {
    TestState {
        g: Collision(id % 2),
        workers: vec![Collision(0), Collision(id % 3)],
        net: crate::Net { boxes: vec![vec![(id % 2, Collision(id % 5))], vec![]] },
    }
}

#[test]
fn compact_rows_compare_all_values_even_when_their_hashes_collide() {
    let history = History::with_settings(16, std::path::PathBuf::new(), 0);
    let mut rows = packed::Cache::new(Box::new(TestSnapshots::default()), 16_384, 47);
    for id in 47..4047 {
        rows.push(id, &snapshot(id)).unwrap();
    }
    assert!(rows.get(47, &history).is_none());
    assert!(rows.get(4047, &history).is_none());
    for id in 3500..4047 {
        let state = snapshot(id);
        assert_eq!(rows.get(id, &history), Some(state.clone()));
        assert_eq!(rows.matches(id, &state, &history), Some(true));
        let mut different = state.clone();
        different.g.0 += 1;
        assert_eq!(rows.matches(id, &different, &history), Some(false));
        let mut different = state.clone();
        different.workers.swap(0, 1);
        assert_eq!(rows.matches(id, &different, &history), Some(different == state));
        let mut different = state.clone();
        different.net.boxes[0][0].0 += 1;
        assert_eq!(rows.matches(id, &different, &history), Some(false));
        let mut different = state.clone();
        different.net.boxes[0][0].1.0 += 1;
        assert_eq!(rows.matches(id, &different, &history), Some(false));
    }
}

#[test]
fn a_failed_snapshot_never_replaces_a_valid_row() {
    let history = History::with_settings(16, std::path::PathBuf::new(), 0);
    let mut rows = packed::Cache::new(Box::new(TestSnapshots::default()), 16_384, 0);
    let mut state = snapshot(0);
    rows.push(0, &state).unwrap();
    state.workers.clear();
    assert!(rows.push(1, &state).is_none());
    assert!(rows.get(1, &history).is_none());
    assert_eq!(rows.get(0, &history), Some(snapshot(0)));
    let mut small = packed::Cache::new(Box::new(TestSnapshots::default()), 16, 0);
    assert!(small.push(0, &state).is_none());
    assert!(small.get(0, &history).is_none());
}

#[test]
fn a_wide_frontier_compares_exact_rows_across_multiple_wraps() {
    let mut history = History::with_test_disk(16, 1 << 20);
    let mut rows = packed::Cache::new(Box::new(TestSnapshots::default()), 16_384, 47);
    for id in 47..5037 {
        rows.save_pending(47, &mut history);
        rows.push(id, &snapshot(id)).unwrap();
    }
    assert!(history.archived_row(47).is_some());
    for id in (47..5037).rev() {
        let state = snapshot(id);
        assert_eq!(rows.get(id, &history), Some(state.clone()));
        assert_eq!(rows.matches(id, &state, &history), Some(true));
        assert_eq!(rows.matches(id, &snapshot(id + 1), &history), Some(false));
    }
    history.discard_rows();
    assert_eq!(rows.get(47, &history), None);
    assert_eq!(rows.get(5036, &history), Some(snapshot(5036)));
}

#[test]
fn a_distant_back_edge_starts_archiving_without_a_full_frontier() {
    let mut history = History::with_test_disk(16, 1 << 20);
    let mut rows = packed::Cache::new(Box::new(TestSnapshots::default()), 16_384, 47);
    for id in 47..2047 {
        rows.save_pending(id, &mut history);
        rows.push(id, &snapshot(id)).unwrap();
    }
    assert!(history.archived_row(47).is_none());
    assert_eq!(rows.get(47, &history), None);
    for id in 2047..5047 {
        rows.save_pending(id, &mut history);
        rows.push(id, &snapshot(id)).unwrap();
    }
    assert_eq!(rows.get(47, &history), None);
    assert_eq!(rows.get(2047, &history), Some(snapshot(2047)));
    assert_eq!(rows.matches(2047, &snapshot(2048), &history), Some(false));
}
