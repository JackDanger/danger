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

// The first leaf stops and the second choice has its own subtree. Only
// leaves 3, 4 and 5 move. Every state collides to force exact replay.
struct Siblings<const DAEMON: bool>;
impl<const DAEMON: bool> Model for Siblings<DAEMON> {
    type State = Collision;
    fn init() -> Collision { Collision(0) }
    fn processes(_: &Collision) -> usize { 1 }
    fn process_name(_: usize) -> String { "waiter".into() }
    fn is_daemon(_: usize) -> bool { DAEMON }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(s: &Collision, _: usize) -> bool { s.0 != 0 }
    fn step(s: &mut Collision, _: usize, oracle: &mut Oracle) -> Status {
        if s.0 != 0 { return Status::Done; }
        s.0 = match oracle.choose(3) {
            0 => {
                // A stopped attempt must not leak into the next attempt.
                s.0 = 99;
                oracle.spurious = true;
                return Status::Blocked;
            }
            1 => match oracle.choose(4) {
                0 => return Status::Done,
                1 => return Status::BlockedOnLock,
                pick => pick - 1,
            },
            _ => 3,
        };
        Status::Ran
    }
    fn location(_: &Collision, _: usize) -> String { "wait".into() }
    fn describe(s: &Collision) -> Vec<(String, String)> { vec![("value".into(), s.0.to_string())] }
    fn invariants() -> Vec<Invariant<Collision>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<Collision>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<Collision>>> { Vec::new() }
}

// The second fingerprint changes when a state's contents change, even where a first
// fingerprint would not, and the pair stays equal for equal states.
#[test]
fn fingerprint_pair_moves_with_the_state_and_agrees_with_itself() {
    let (a, a2) = fingerprint_pair(&17usize);
    assert_eq!((a, a2), fingerprint_pair(&17usize));

    // Two hashes with different seeds differ on ordinary inputs: if they were identical,
    // the hash2 column would never filter anything. A constant hasher (Collision, above)
    // keeps both fingerprints equal and falls back to exact materialization, which is fine.
    let (b, b2) = fingerprint_pair(&18usize);
    assert_ne!(a, b);
    assert_ne!(a2, b2);
}

#[test]
fn stopped_siblings_keep_their_ordinals_during_replay() {
    let root = Collision(0);
    let mut moves = Vec::new();
    for (choice, step) in successors::<Siblings<false>>(&root, 0).enumerate() {
        match step {
            Ok(Step::Ran(next)) => {
                assert!(!next.spurious);
                moves.push((choice, next.state));
            }
            Ok(Step::Stopped(_)) => {}
            Err(_) => panic!("unexpected step failure"),
        }
    }
    assert_eq!(moves, [(3, Collision(1)), (4, Collision(2)), (5, Collision(3))]);
    for (choice, state) in moves {
        assert_eq!(replay_choice::<Siblings<false>>(&root, 0, choice), state);
    }
}

#[test]
fn stopped_siblings_neither_hide_errors_nor_cause_deadlock() {
    let run = |limit| {
        let options = Options { max_states: limit, check_liveness: false, ..Default::default() };
        let history = History::with_settings(8, std::path::PathBuf::new(), 0);
        let mut ex = Explorer::<Siblings<false>>::new("wait", &options, history);
        ex.keep = 1;
        ex.run(&options)
    };
    assert!(matches!(run(4), Ok(Verdict::Pass)));
    assert!(matches!(run(3), Ok(Verdict::Incomplete)));
}

#[test]
fn a_blocked_daemon_choice_cannot_hide_a_later_violation() {
    let options = Options { max_states: 4, check_liveness: false, ..Default::default() };
    let history = History::with_settings(8, std::path::PathBuf::new(), 0);
    let mut ex = Explorer::<Siblings<true>>::new("wait", &options, history);
    ex.keep = 1;
    ex.invariants.push(Invariant { name: "under_three".into(), holds: Box::new(|s| s.0 < 3) });
    assert!(matches!(ex.run(&options), Ok(Verdict::Fail)));
}

fn cycle(limit: usize) -> (Explorer<Cycle>, Options) {
    let options = Options { max_states: limit, check_liveness: true, ..Default::default() };
    let history = History::with_settings(4, std::path::PathBuf::new(), 0);
    let mut ex = Explorer::new("collisions", &options, history);
    // Evict the root and every preceding state before the back edge.
    ex.keep = 1;
    (ex, options)
}

#[test]
fn colliding_revisits_close_the_cycle_at_exact_capacity() {
    let (mut ex, options) = cycle(5);
    assert!(matches!(ex.run(&options), Ok(Verdict::Pass)));
    let (mut ex, options) = cycle(4);
    assert!(matches!(ex.run(&options), Ok(Verdict::Incomplete)));
}

struct Ring<const FAIR: bool, const BYPASS: bool>;

impl<const FAIR: bool, const BYPASS: bool> Model for Ring<FAIR, BYPASS> {
    type State = usize;
    fn init() -> usize { 0 }
    fn processes(_: &usize) -> usize { 1 }
    fn process_name(_: usize) -> String { "worker".into() }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { FAIR }
    fn is_done(_: &usize, _: usize) -> bool { false }
    fn step(s: &mut usize, _: usize, oracle: &mut Oracle) -> Status {
        let skip = BYPASS && *s == 1 && oracle.choose(2) == 1;
        *s = if skip { 3 } else { (*s + 1) % 5 };
        Status::Ran
    }
    fn location(_: &usize, _: usize) -> String { "tick".into() }
    fn describe(s: &usize) -> Vec<(String, String)> { vec![("counter".into(), s.to_string())] }
    fn invariants() -> Vec<Invariant<usize>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<usize>> {
        vec![LeadsTo { name: "midpoint".into(), p: Box::new(|_| true), q: Box::new(|&s| s == 2) }]
    }
    fn refinements() -> Vec<Box<dyn Refinement<usize>>> { Vec::new() }
}

#[test]
fn a_midpoint_goal_needs_both_fair_progress_and_an_unavoidable_visit() {
    fn run<const FAIR: bool, const BYPASS: bool>(limit: usize) -> Verdict {
        let options = Options { max_states: limit, ..Default::default() };
        let history = History::with_settings(8, std::path::PathBuf::new(), 0);
        Explorer::<Ring<FAIR, BYPASS>>::new("ring", &options, history).run(&options).unwrap()
    }
    assert!(matches!(run::<true, false>(5), Verdict::Pass));
    assert!(matches!(run::<true, false>(4), Verdict::Incomplete));
    assert!(matches!(run::<false, false>(5), Verdict::Fail));
    assert!(matches!(run::<true, true>(5), Verdict::Fail));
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

// A straight line of N states: one process walks to the end, where it is done.
// With a block of 4 records, admitting state 8 spills the first 4 to disk.
struct Line<const N: usize>;
impl<const N: usize> Model for Line<N> {
    type State = usize;
    fn init() -> usize { 0 }
    fn processes(_: &usize) -> usize { 1 }
    fn process_name(_: usize) -> String { "walker".into() }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { false }
    fn is_done(s: &usize, _: usize) -> bool { *s == N - 1 }
    fn step(s: &mut usize, _: usize, _: &mut Oracle) -> Status {
        if *s == N - 1 { return Status::Done; }
        *s += 1;
        Status::Ran
    }
    fn location(_: &usize, _: usize) -> String { "walk".into() }
    fn describe(s: &usize) -> Vec<(String, String)> { vec![("step".into(), s.to_string())] }
    fn invariants() -> Vec<Invariant<usize>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<usize>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<usize>>> { Vec::new() }
}

#[test]
fn spilled_read_budget_refuses_the_check_until_it_is_allowed() {
    let run = |allow: bool| {
        let options = Options {
            max_states: 24,
            check_liveness: false,
            allow_slow_storage: allow,
            slow_storage_records: 3,
            ..Default::default()
        };
        let history = History::with_test_disk(4, u64::MAX);
        Explorer::<Line<12>>::new("line", &options, history).run(&options)
    };
    let spill = run(false).expect("the storage check refuses");
    assert!(matches!(spill, Verdict::SlowStorage), "{spill:?}");
    let full = run(true).expect("the allowed check finishes");
    assert!(matches!(full, Verdict::Pass), "{full:?}");
}

#[test]
fn in_memory_searches_stay_unbounded_without_the_allow_flag() {
    let options = Options { max_states: 24, check_liveness: false, ..Default::default() };
    let history = History::with_settings(8, std::path::PathBuf::new(), 0);
    let verdict = Explorer::<Line<12>>::new("line", &options, history).run(&options).unwrap();
    assert!(matches!(verdict, Verdict::Pass), "{verdict:?}");
}

// Three workers count to two in their own slot. `FLAWED` starts them in different states, which
// no relabeling may touch.
struct Slots<const FLAWED: bool>;
impl<const FLAWED: bool> Model for Slots<FLAWED> {
    type State = [u8; 3];
    fn init() -> [u8; 3] { [0, 0, u8::from(FLAWED)] }
    fn processes(_: &[u8; 3]) -> usize { 3 }
    fn process_name(pid: usize) -> String { format!("w[{pid}]") }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(s: &[u8; 3], pid: usize) -> bool { s[pid] == 2 }
    fn step(s: &mut [u8; 3], pid: usize, _: &mut Oracle) -> Status {
        if s[pid] == 2 { return Status::Done; }
        s[pid] += 1;
        Status::Ran
    }
    fn location(_: &[u8; 3], _: usize) -> String { "count".into() }
    fn describe(s: &[u8; 3]) -> Vec<(String, String)> { vec![("slots".into(), format!("{s:?}"))] }
    fn invariants() -> Vec<Invariant<[u8; 3]>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<[u8; 3]>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<[u8; 3]>>> { Vec::new() }
    fn interchangeable(_: &[u8; 3]) -> Vec<std::ops::Range<usize>> { std::iter::once(0..3).collect() }
    fn permute(s: &[u8; 3], to: &[usize]) -> [u8; 3] {
        let mut n = [0; 3];
        for (pid, &slot) in to.iter().enumerate() { n[slot] = s[pid]; }
        n
    }
    fn process_key(s: &[u8; 3], pid: usize) -> u64 { s[pid].into() }
}

fn slots(limit: usize, bad: Option<[u8; 3]>) -> Verdict {
    let options = Options { max_states: limit, ..Default::default() };
    let mut ex = Explorer::<Slots<false>>::new("slots", &options, History::with_settings(16, std::path::PathBuf::new(), 0));
    // Rebuild every state from the log, where each step must be made canonical again.
    ex.keep = 1;
    ex.invariants.extend(bad.map(|bad| Invariant { name: "bad".into(), holds: Box::new(move |s: &[u8; 3]| *s != bad) }));
    ex.run(&options).unwrap()
}

#[test]
fn relabeled_states_count_once_and_every_relabeling_is_judged() {
    assert!(matches!(slots(10, None), Verdict::Pass));
    assert!(matches!(slots(9, None), Verdict::Incomplete));
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                assert!(matches!(slots(10, Some([a, b, c])), Verdict::Fail), "{a}{b}{c}");
            }
        }
    }
}

#[test]
fn relabelings_are_distinct_and_unlike_starts_are_left_alone() {
    let symmetry = Symmetry::of::<Slots<false>>();
    for (state, orbit) in [([1, 1, 1], 1), ([0, 1, 1], 3), ([0, 1, 2], 6)] {
        let mut seen = HashSet::new();
        symmetry.relabelings::<Slots<false>, ()>(&[&state], |to| {
            assert!(seen.insert(Slots::<false>::permute(&state, to)), "{to:?}");
            None
        });
        assert_eq!(seen.len(), orbit);
    }
    assert!(Symmetry::of::<Slots<true>>().is_none());
}
