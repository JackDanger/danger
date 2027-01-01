use super::*;
use std::panic::{catch_unwind, AssertUnwindSafe};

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
                moves.push((choice, *next.state));
            }
            Ok(Step::Stopped(_)) => {}
            Err(_) => panic!("unexpected step failure"),
        }
    }
    assert_eq!(moves, [(3, Collision(1)), (4, Collision(2)), (5, Collision(3))]);
    for (choice, state) in moves {
        assert_eq!(replay_choice::<Siblings<false>>(&root, 0, choice), Some(state));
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
        vec![LeadsTo { name: "midpoint".into(), p: Box::new(|_| true), q: Box::new(|&s| s == 2), within: None }]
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
        net: crate::Net { boxes: vec![vec![(id % 2, Collision(id % 5))], vec![]], history: None },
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
            slow_storage: |_, _| true,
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
fn only_reads_that_took_over_a_minute_and_most_of_the_time_stop_a_search() {
    let ago = |seconds| Instant::now().checked_sub(Duration::from_secs(seconds)).expect("the machine has been up for longer");
    assert!(reads_dominate(Duration::from_secs(61), ago(100)));
    assert!(!reads_dominate(Duration::from_secs(61), ago(130)));
    assert!(!reads_dominate(Duration::from_secs(59), ago(60)));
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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct SymAsymModel;

impl Model for SymAsymModel {
    type State = [u8; 3];
    fn init() -> Self::State { [0, 0, 0] }
    fn processes(_: &Self::State) -> usize { 3 }
    fn process_name(pid: usize) -> String { format!("p{pid}") }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { false }
    fn is_done(s: &Self::State, pid: usize) -> bool { s[pid] >= 2 }
    fn step(s: &mut Self::State, pid: usize, _: &mut Oracle) -> Status {
        if s[pid] >= 2 { return Status::Done; }
        s[pid] += 1;
        Status::Ran
    }
    fn location(_: &Self::State, _: usize) -> String { String::new() }
    fn describe(s: &Self::State) -> Vec<(String, String)> { vec![("s".into(), format!("{s:?}"))] }
    fn invariants() -> Vec<Invariant<Self::State>> {
        vec![Invariant { name: "only_p2_under_2".into(), holds: Box::new(|s| s[2] < 2) }]
    }
    fn properties() -> Vec<LeadsTo<Self::State>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    fn interchangeable(_: &Self::State) -> Vec<std::ops::Range<usize>> { std::iter::once(0..3).collect() }
    fn permute(s: &Self::State, to: &[usize]) -> Self::State {
        let mut out = [0u8; 3];
        for (old, &new) in to.iter().enumerate() { out[new] = s[old]; }
        out
    }
    fn process_key(s: &Self::State, pid: usize) -> u64 { u64::from(s[pid]) }
    fn tells_apart(predicate: &str) -> bool { predicate == "only_p2_under_2" }
    fn rows() -> Option<rows::Rows<Self::State>> { Some(rows::Rows::of()) }
}

#[test]
fn worker_judging_under_symmetry_catches_asymmetric_violation() {
    let run = |name: &str, symmetry: bool| {
        let options = Options { symmetry, ..Default::default() };
        Explorer::<SymAsymModel>::new(name, &options, History::with_settings(16, std::path::PathBuf::new(), 0))
            .run(&options)
            .unwrap()
    };
    assert!(matches!(run("sym", true), Verdict::Fail));
    assert!(matches!(run("nosym", false), Verdict::Fail));
}

/// More invariants than one word holds, and more property sides than one word holds: the shares
/// judge them all, so a broken claim past the sixtieth is still caught where the step was made.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct WideClaimsModel<const BUG: bool>;

impl<const BUG: bool> Model for WideClaimsModel<BUG> {
    type State = u8;
    fn init() -> Self::State { 0 }
    fn processes(_: &Self::State) -> usize { 1 }
    fn process_name(pid: usize) -> String { format!("p{pid}") }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(s: &Self::State, _: usize) -> bool { *s >= 3 }
    fn step(s: &mut Self::State, _: usize, _: &mut Oracle) -> Status {
        if *s >= 3 { return Status::Done; }
        *s += 1;
        Status::Ran
    }
    fn location(_: &Self::State, _: usize) -> String { String::new() }
    fn describe(s: &Self::State) -> Vec<(String, String)> { vec![("s".into(), s.to_string())] }
    fn invariants() -> Vec<Invariant<Self::State>> {
        (0..70)
            .map(|k| Invariant { name: format!("c{k}"), holds: Box::new(move |s: &u8| !BUG || k != 69 || *s < 3) as Box<dyn Fn(&u8) -> bool> })
            .collect()
    }
    fn properties() -> Vec<LeadsTo<Self::State>> {
        (0..33)
            .map(|k| LeadsTo {
                name: format!("g{k}"),
                p: Box::new(|s: &u8| *s == 0) as Box<dyn Fn(&u8) -> bool>,
                q: Box::new(|_: &u8| true) as Box<dyn Fn(&u8) -> bool>,
                within: None,
            })
            .collect()
    }
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    fn rows() -> Option<rows::Rows<Self::State>> { Some(rows::Rows::of()) }
}

#[test]
fn claims_wider_than_a_word_are_judged_where_the_step_is_made() {
    let run = |name: &str, bug: bool| {
        let options = Options::default();
        if bug {
            Explorer::<WideClaimsModel<true>>::new(name, &options, History::with_settings(16, std::path::PathBuf::new(), 0)).run(&options).unwrap()
        } else {
            Explorer::<WideClaimsModel<false>>::new(name, &options, History::with_settings(16, std::path::PathBuf::new(), 0)).run(&options).unwrap()
        }
    };
    // The sixty-ninth invariant (the second word of the bitmap) breaks at state 3.
    assert!(matches!(run("wide_bug", true), Verdict::Fail));
    assert!(matches!(run("wide_ok", false), Verdict::Pass));
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct CyclicPorModel<const BUG: bool>;

impl<const BUG: bool> Model for CyclicPorModel<BUG> {
    type State = [u8; 3];
    fn init() -> Self::State { [0, 0, 0] }
    fn processes(_: &Self::State) -> usize { 3 }
    fn process_name(pid: usize) -> String { format!("a{pid}") }
    fn is_daemon(_: usize) -> bool { true }
    fn is_fair(_: usize) -> bool { false }
    fn is_done(_: &Self::State, _: usize) -> bool { false }
    fn step(s: &mut Self::State, pid: usize, _: &mut Oracle) -> Status {
        s[pid] = (s[pid] + 1) % 3;
        Status::Ran
    }
    fn steps(s: &Self::State, pid: usize) -> Option<Vec<Self::State>> {
        let mut next = *s;
        next[pid] = (next[pid] + 1) % 3;
        Some(vec![next])
    }
    fn location(_: &Self::State, _: usize) -> String { String::new() }
    fn describe(s: &Self::State) -> Vec<(String, String)> { vec![("s".into(), format!("{s:?}"))] }
    fn invariants() -> Vec<Invariant<Self::State>> {
        vec![Invariant { name: "ok".into(), holds: Box::new(|s| !BUG || s[2] < 2) }]
    }
    fn properties() -> Vec<LeadsTo<Self::State>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    fn stubborn_table() -> Option<PorTable> {
        Some(PorTable {
            conflicts: vec![0b001, 0b010, 0b100],
            enablers: vec![0, 0, 0],
            visible: if BUG { 0b100 } else { 0 },
        })
    }
    fn rows() -> Option<rows::Rows<Self::State>> { Some(rows::Rows::of()) }
}

#[test]
fn stubborn_set_por_with_cycle_proviso_matches_full_search() {
    let run_ok = |name: &str, por: bool| {
        let options = Options { por, ..Default::default() };
        Explorer::<CyclicPorModel<false>>::new(name, &options, History::with_settings(16, std::path::PathBuf::new(), 0))
            .run(&options)
            .unwrap()
    };
    let run_bug = |name: &str, por: bool| {
        let options = Options { por, ..Default::default() };
        Explorer::<CyclicPorModel<true>>::new(name, &options, History::with_settings(16, std::path::PathBuf::new(), 0))
            .run(&options)
            .unwrap()
    };
    assert!(matches!(run_ok("por_ok", true), Verdict::Pass));
    assert!(matches!(run_ok("full_ok", false), Verdict::Pass));
    assert!(matches!(run_bug("por_bug", true), Verdict::Fail));
    assert!(matches!(run_bug("full_bug", false), Verdict::Fail));
}

/// What a process may do at a node, for each choice it has there.
#[derive(Clone, Copy, PartialEq)]
enum Way {
    To(usize),
    Panics,
    Overflows,
    Waits,
}

const NODES: usize = 9;

/// Two processes that share one place in a random graph.
#[derive(Clone, Default)]
struct Maze {
    ways: Vec<[Vec<Way>; 2]>,
    /// Where each of two invariants is false, and where each panics.
    wrong: [Vec<usize>; 2],
    raises: [Vec<usize>; 2],
    /// The steps that a transition predicate rejects.
    rejects: Vec<(usize, usize)>,
    leaks: Vec<usize>,
}

thread_local! {
    static MAZE: RefCell<Maze> = RefCell::default();
}

impl Maze {
    fn random(seed: u64) -> Self {
        let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        let mut below = |n: usize| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 20) as usize % n
        };
        let mut maze = Maze::default();
        for _ in 0..NODES {
            maze.ways.push([0, 1].map(|_| {
                (0..1 + below(3))
                    .map(|_| match below(24) {
                        0 => Way::Panics,
                        1 => Way::Overflows,
                        2..=9 => Way::Waits,
                        _ => Way::To(below(NODES)),
                    })
                    .collect()
            }));
        }
        for k in 0..2 {
            maze.wrong[k] = (0..below(3)).map(|_| below(NODES)).collect();
            maze.raises[k] = (0..below(8) / 6).map(|_| below(NODES)).collect();
        }
        maze.rejects = (0..below(4)).map(|_| (below(NODES), below(NODES))).collect();
        maze.leaks = (0..below(3)).map(|_| below(NODES)).collect();
        maze
    }

    fn holds(&self, k: usize, at: usize) -> bool {
        if self.raises[k].contains(&at) {
            fault(format_args!("raised"));
        }
        !self.wrong[k].contains(&at)
    }

    /// The fewest steps after which each claim breaks, found by asking about every node and step.
    fn breaks(&self) -> HashMap<&'static str, usize> {
        let mut far = HashMap::from([(0, 0)]);
        let mut queue = VecDeque::from([0]);
        let mut out = HashMap::new();
        let mut note = |id, steps: usize| {
            let least = out.entry(id).or_insert(steps);
            *least = steps.min(*least);
        };
        while let Some(at) = queue.pop_front() {
            let steps = far[&at];
            for (k, id) in ["first", "second"].into_iter().enumerate() {
                if self.raises[k].contains(&at) {
                    note("panic", steps);
                } else if self.wrong[k].contains(&at) {
                    note(id, steps);
                }
            }
            let ways: Vec<Way> = self.ways[at].iter().flatten().copied().collect();
            for way in &ways {
                match way {
                    Way::To(next) => {
                        if self.rejects.contains(&(at, *next)) {
                            note("moves", steps + 1);
                        }
                        far.entry(*next).or_insert_with(|| {
                            queue.push_back(*next);
                            steps + 1
                        });
                    }
                    Way::Panics => note("panic", steps + 1),
                    Way::Overflows => note("overflow", steps + 1),
                    Way::Waits => {}
                }
            }
            if ways.iter().all(|w| *w == Way::Waits) {
                note("deadlock", steps);
                if self.leaks.contains(&at) {
                    note("leak", steps);
                }
            }
        }
        out
    }
}

struct Lost;
impl Model for Lost {
    type State = usize;
    fn init() -> usize { 0 }
    fn processes(_: &usize) -> usize { 2 }
    fn process_name(pid: usize) -> String { format!("p{pid}") }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(_: &usize, _: usize) -> bool { false }
    fn step(s: &mut usize, pid: usize, oracle: &mut Oracle) -> Status {
        let way = MAZE.with_borrow(|m| m.ways[*s][pid][oracle.choose(m.ways[*s][pid].len())]);
        match way {
            Way::To(next) => *s = next,
            Way::Panics => fault(format_args!("lost")),
            Way::Overflows => fault(format_args!("attempt to add with overflow")),
            Way::Waits => return Status::Blocked,
        }
        Status::Ran
    }
    fn location(_: &usize, _: usize) -> String { "line 3: go".into() }
    fn describe(s: &usize) -> Vec<(String, String)> { vec![("at".into(), s.to_string())] }
    fn invariants() -> Vec<Invariant<usize>> {
        let ask = |k: usize| move |s: &usize| MAZE.with_borrow(|m| m.holds(k, *s));
        vec![Invariant { name: "first".into(), holds: Box::new(ask(0)) }, Invariant { name: "second".into(), holds: Box::new(ask(1)) }]
    }
    fn properties() -> Vec<LeadsTo<usize>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<usize>>> {
        let holds = |a: &usize, b: &usize| MAZE.with_borrow(|m| !m.rejects.contains(&(*a, *b)));
        vec![Box::new(Transition { name: "moves".into(), holds: Box::new(holds) })]
    }
    fn leaked(s: &usize) -> Option<String> { MAZE.with_borrow(|m| m.leaks.contains(s)).then(|| "a message".into()) }
}

fn lost(options: &Options) -> (Verdict, Answers) {
    let history = History::with_settings(8, std::path::PathBuf::new(), 0);
    let mut ex = Explorer::<Lost>::new("lost", options, history);
    let verdict = ex.run(options).unwrap();
    let answers = answers::<Lost>(&verdict, ex.found.take(), ex.history.len(), options);
    (verdict, answers)
}

/// Runs an assertion whose failure the checker's own panic hook would keep quiet.
fn aloud(body: impl FnOnce()) {
    silence_panics();
    if catch_unwind(AssertUnwindSafe(body)).is_err() {
        println!("FAILED: {}", PANIC_MESSAGE.take().unwrap_or_default());
        panic!("see the line that starts with FAILED");
    }
}

#[test]
fn one_search_finds_every_broken_claim_with_its_shortest_run_and_settles_no_other() {
    aloud(|| {
        let (mut several, mut checked) = (0, 0);
        for seed in 1..=3000 {
            let maze = Maze::random(seed);
            let breaks = maze.breaks();
            let crashes = maze.ways.iter().flatten().flatten().any(|w| matches!(w, Way::Panics | Way::Overflows));
            let raises = maze.raises.iter().any(|r| !r.is_empty());
            MAZE.set(maze);
            let (verdict, all) = lost(&Options::default());
            assert_eq!(matches!(verdict, Verdict::Fail), !breaks.is_empty(), "{seed}");
            several += usize::from(breaks.len() > 1);
            for claim in &all.claims {
                match (&claim.status, breaks.get(claim.id.as_str())) {
                    (Answer::Broken { trace: Some(trace) }, Some(steps)) => {
                        // The step that panics is told apart from the ones that lead to it.
                        let shown = steps - usize::from(trace.contains(" panics in its next step"));
                        assert!(trace.contains(&format!("Counterexample, {shown} step")), "{seed} {} {steps}: {trace}", claim.id);
                    }
                    (Answer::Checked { .. }, None) => checked += usize::from(!breaks.is_empty()),
                    // Nothing is known past a panic.
                    (Answer::Unchecked, None) => assert!(crashes || raises, "{seed} {}: {}", claim.id, claim.reason),
                    // An invariant that panicked is asked nothing more, so its other failures wait.
                    (Answer::Unchecked, Some(_)) => assert!(raises && claim.reason.contains("not asked again"), "{seed} {}", claim.id),
                    (status, known) => panic!("{seed} {}: {status:?}, {known:?}", claim.id),
                }
            }
        }
        assert!(several > 300 && checked > 300, "{several} {checked}");
    });
}

#[test]
fn a_search_for_the_first_failure_says_nothing_of_the_other_claims() {
    aloud(|| {
        for seed in 1..=300 {
            let maze = Maze::random(seed);
            let least = maze.breaks().into_values().min();
            MAZE.set(maze);
            let (_, all) = lost(&Options { until: Some(Vec::new()), ..Options::default() });
            if least.is_some() {
                let broken = all.claims.iter().filter(|c| matches!(c.status, Answer::Broken { .. })).count();
                assert!(broken >= 1 && all.claims.iter().all(|c| !matches!(c.status, Answer::Checked { .. })), "{seed}");
            }
        }
    });
}

/// Counts up for ever, or to `END`, with a failure at 5.
struct Climb<const END: usize>;
impl<const END: usize> Model for Climb<END> {
    type State = usize;
    fn init() -> usize { 0 }
    fn processes(_: &usize) -> usize { 1 }
    fn process_name(_: usize) -> String { "p".into() }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(s: &usize, _: usize) -> bool { *s == END }
    fn step(s: &mut usize, _: usize, _: &mut Oracle) -> Status {
        if *s == END { return Status::Done; }
        *s += 1;
        Status::Ran
    }
    fn location(_: &usize, _: usize) -> String { "line 1: go".into() }
    fn describe(s: &usize) -> Vec<(String, String)> { vec![("p.k".into(), s.to_string()), ("n".into(), s.to_string())] }
    fn invariants() -> Vec<Invariant<usize>> { vec![Invariant { name: "low".into(), holds: Box::new(|s| *s != 5) }] }
    fn properties() -> Vec<LeadsTo<usize>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<usize>>> { Vec::new() }
}

fn climb<const END: usize>(max_states: usize, fails: bool) -> Answers {
    let options = Options { max_states, ..Options::default() };
    let mut ex = Explorer::<Climb<END>>::new("climb", &options, History::new().unwrap());
    if !fails {
        ex.invariants.clear();
    }
    let verdict = ex.run(&options).unwrap();
    answers::<Climb<END>>(&verdict, ex.found.take(), ex.history.len(), &options)
}

#[test]
fn the_search_past_a_failure_is_bounded_and_then_settles_nothing_else() {
    let ended = climb::<{ usize::MAX }>(usize::MAX, true);
    assert_eq!(ended.states, Some(PAST_FAILURE as u64));
    assert!(matches!(ended.claims[0].status, Answer::Broken { .. }) && ended.growing.is_empty());
    assert!(ended.claims[1..].iter().all(|c| c.status == Answer::Unchecked && c.next == "fix `low`, then check again"));
    assert_eq!(climb::<{ usize::MAX }>(50, true).states, Some(50));
    let whole = climb::<100>(usize::MAX, true);
    assert!(whole.claims[1..].iter().all(|c| matches!(c.status, Answer::Checked { .. })));
}

#[test]
fn a_cut_search_names_the_word_that_kept_growing() {
    let endless = climb::<{ usize::MAX }>(2000, false);
    let named = Growing { word: "n".into(), to: "1999".into(), constraint: Some("n < 100".into()), sure: true };
    assert_eq!(endless.growing, [named]);
    assert!(endless.claims.iter().all(|c| c.status == Answer::Unchecked && c.next.is_empty() && c.reason.contains("`n` kept growing, to 1999")));
    let short = climb::<{ usize::MAX }>(20, false);
    assert!(short.growing.is_empty() && short.claims[0].next == "check again with --max-states 80");
}

#[test]
fn only_a_word_that_moves_one_way_at_every_point_counts() {
    let run = |words: &[[i64; 5]], steady: bool| {
        let names = ["a", "w[0].k", "aux c"];
        let points: Vec<_> = (0..5).map(|at| words.iter().zip(names).map(|(w, n)| (n.to_owned(), w[at].to_string())).collect()).collect();
        growing(&[points], steady, 1_000_000).into_iter().map(|g| (g.word, g.constraint.unwrap_or_default(), g.sure)).collect::<Vec<_>>()
    };
    let named = |word: &str, constraint: &str, sure| (word.to_owned(), constraint.to_owned(), sure);
    assert_eq!(run(&[[0, 9, 3, 12, 20]], true), []);
    assert_eq!(run(&[[0, 1, 2, 3, 3]], true), []);
    assert_eq!(run(&[[0, 2, 5, 9, 12]], false), [], "a wide search and a short way");
    assert_eq!(run(&[[0, 5, 10, 15, 20]], false), [named("a", "a < 5", false)]);
    for far in [[0, 500, 900, 1300, 2000], [0, 0, 0, 300, 700], [0, 400, 700, 700, 700]] {
        assert_eq!(run(&[far], false), [named("a", "a < 100", true)]);
    }
    assert_eq!(run(&[[0, 400, 300, 700, 700]], false), []);
    assert_eq!(run(&[[0, -5, -10, -15, -20]], true), [named("a", "a > -5", true)]);
    assert_eq!(run(&[[0; 5], [0, 5, 10, 15, 20]], true), [named("w[0].k", "", true)]);
    assert_eq!(run(&[[0; 5], [0, 5, 10, 15, 20], [1, 2, 3, 4, 5]], true), [named("c", "c < 2", true), named("w[0].k", "", true)]);
    assert_eq!(run(&[[0; 5], [0, 1, 2, 3, 4], [1, 2, 3, 4, 5]], true), [named("c", "c < 2", true)], "a copy of `c`");
}

/// `N` counters that never wait for each other, and one that ends at 9.
struct Apart<const N: usize>;
impl<const N: usize> Model for Apart<N> {
    type State = Vec<usize>;
    fn init() -> Vec<usize> { vec![0; N + 1] }
    fn processes(_: &Vec<usize>) -> usize { N + 1 }
    fn process_name(pid: usize) -> String { format!("p{pid}") }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(s: &Vec<usize>, pid: usize) -> bool { pid == N && s[N] == 9 }
    fn step(s: &mut Vec<usize>, pid: usize, _: &mut Oracle) -> Status {
        if pid == N && s[N] == 9 { return Status::Done; }
        s[pid] += 1;
        Status::Ran
    }
    fn location(_: &Vec<usize>, _: usize) -> String { "line 1: go".into() }
    fn describe(s: &Vec<usize>) -> Vec<(String, String)> { s.iter().enumerate().map(|(k, n)| (format!("n{k}"), n.to_string())).collect() }
    fn invariants() -> Vec<Invariant<Vec<usize>>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<Vec<usize>>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<Vec<usize>>>> { Vec::new() }
}

#[test]
fn each_of_several_words_that_grow_side_by_side_is_named() {
    fn named<const N: usize>(max_states: usize) -> Answers {
        let options = Options { max_states, ..Options::default() };
        let mut ex = Explorer::<Apart<N>>::new("apart", &options, History::new().unwrap());
        let verdict = ex.run(&options).unwrap();
        let answers = answers::<Apart<N>>(&verdict, ex.found.take(), ex.history.len(), &options);
        assert_eq!(answers.growing.iter().map(|g| g.word.clone()).collect::<Vec<_>>(), (0..N).map(|k| format!("n{k}")).collect::<Vec<_>>(), "{answers:?}");
        answers
    }
    named::<2>(20_000);
    let three = named::<3>(100_000);
    let claim = &three.claims[0];
    assert!(claim.reason.contains("`n0`, `n1` and `n2` were still growing, to ") && claim.next.starts_with("add `constraint n0 < "), "{claim:?}");
    assert!(claim.next.ends_with("If the program itself bounds them, check again with --max-states 400000"), "{claim:?}");
}

// The F4 shape without its lock: a process parks one statement before the release that ends
// another's wait. The statement is enabled in every state, so weak process fairness must schedule
// it and the waiter's property holds. `LockedRelease` is the shape of examples/fairness_probe.dg.
// State: (part, holder_pc, waiter_pc, waiter_v); parts: 0 idle, 1 armed, 2 released.
struct ParkedRelease;

impl Model for ParkedRelease {
    type State = (u64, u64, u64, u64);
    fn init() -> Self::State { (0, 0, 0, 0) }
    fn processes(_: &Self::State) -> usize { 2 }
    fn process_name(p: usize) -> String { if p == 0 { "holder".into() } else { "waiter".into() } }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(s: &Self::State, p: usize) -> bool { p == 0 && s.1 == 2 }
    fn step(s: &mut Self::State, p: usize, _: &mut Oracle) -> Status {
        if p == 0 {
            match s.1 {
                0 => { s.0 = 1; s.1 = 1; }
                1 => { s.0 = 2; s.1 = 2; }
                _ => return Status::Done,
            }
            Status::Ran
        } else {
            match s.2 {
                0 => { s.3 = 0; s.2 = 1; }
                1 => { s.3 = s.0; s.2 = 2; }
                2 => s.2 = 1,
                _ => return Status::Done,
            }
            Status::Ran
        }
    }
    fn location(_: &Self::State, p: usize) -> String { if p == 0 { "arm/released".into() } else { "poll".into() } }
    fn describe(s: &Self::State) -> Vec<(String, String)> {
        vec![("part".into(), s.0.to_string()), ("v".into(), s.3.to_string())]
    }
    fn invariants() -> Vec<Invariant<Self::State>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<Self::State>> {
        vec![LeadsTo {
            name: "released".into(),
            p: Box::new(|s: &Self::State| s.2 == 1),
            q: Box::new(|s: &Self::State| s.2 == 3 || s.3 == 2),
            within: None,
        }]
    }
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
}

#[test]
fn a_parked_release_still_releases_a_fair_waiter() {
    let options = Options { max_states: 64, check_liveness: true, ..Default::default() };
    let history = History::with_settings(8, std::path::PathBuf::new(), 0);
    let mut ex = Explorer::<ParkedRelease>::new("parked", &options, history);
    ex.keep = 4;
    let verdict = ex.run(&options).expect("the parked-release probe runs");
    assert!(matches!(verdict, Verdict::Pass), "{verdict:?}");
}

// The same with the lock that both take in examples/fairness_probe.dg. The waiter holds it in one
// state of each round, so the parked statement is not enabled throughout: weak fairness owes the
// holder nothing, and strong fairness does. State: (part, holder_pc, waiter_pc).
struct LockedRelease<const STRONG: bool>;

impl<const STRONG: bool> Model for LockedRelease<STRONG> {
    type State = (u64, u64, u64);
    fn init() -> Self::State { (0, 0, 0) }
    fn processes(_: &Self::State) -> usize { 2 }
    fn process_name(p: usize) -> String { if p == 0 { "holder".into() } else { "waiter".into() } }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { true }
    fn is_strong(p: usize) -> bool { STRONG && p == 0 }
    fn is_done(s: &Self::State, p: usize) -> bool { if p == 0 { s.1 == 1 } else { s.2 == 3 } }
    fn step(s: &mut Self::State, p: usize, _: &mut Oracle) -> Status {
        match (p, s.1, s.2) {
            (0, 0, 2) => return Status::Blocked,
            (0, 0, _) => (s.0, s.1) = (2, 1),
            (1, _, 0) => s.2 = 1,
            (1, _, 1) => s.2 = 2,
            (1, _, 2) => s.2 = if s.0 == 2 { 3 } else { 1 },
            _ => return Status::Done,
        }
        Status::Ran
    }
    fn location(_: &Self::State, p: usize) -> String { Self::process_name(p) }
    fn describe(s: &Self::State) -> Vec<(String, String)> { vec![("part".into(), s.0.to_string())] }
    fn invariants() -> Vec<Invariant<Self::State>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<Self::State>> {
        vec![LeadsTo { name: "released".into(), p: Box::new(|s: &Self::State| s.2 == 1), q: Box::new(|s: &Self::State| s.2 == 3), within: None }]
    }
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
}

#[test]
fn a_release_behind_a_contended_lock_needs_strong_fairness() {
    fn verdict<M: Model>() -> Verdict {
        let options = Options { max_states: 64, check_liveness: true, ..Default::default() };
        let mut ex = Explorer::<M>::new("locked", &options, History::with_settings(8, std::path::PathBuf::new(), 0));
        ex.keep = 4;
        ex.run(&options).expect("the locked-release probe runs")
    }
    let weak = verdict::<LockedRelease<false>>();
    assert!(!matches!(weak, Verdict::Pass), "{weak:?}");
    let strong = verdict::<LockedRelease<true>>();
    assert!(matches!(strong, Verdict::Pass), "{strong:?}");
}

/// Three processes that each step twice. Process 2 answers with what `N` holds, which no state does.
struct Leaky<const HOW: u8>;

thread_local! {
    static HIDDEN: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl<const HOW: u8> Model for Leaky<HOW> {
    type State = [usize; 3];
    fn init() -> [usize; 3] { [0; 3] }
    fn processes(_: &[usize; 3]) -> usize { 3 }
    fn process_name(pid: usize) -> String { format!("p{pid}") }
    fn is_daemon(_: usize) -> bool { true }
    fn is_fair(_: usize) -> bool { true }
    fn is_done(s: &[usize; 3], pid: usize) -> bool { s[pid] >= 2 }
    fn step(s: &mut [usize; 3], pid: usize, _: &mut Oracle) -> Status {
        if s[pid] >= 2 { return Status::Done; }
        s[pid] += 1;
        match (HOW, pid) {
            // Counts each time it is asked.
            (1, 2) => s[2] += HIDDEN.replace(HIDDEN.get() + 1) * 10,
            // One process writes and another reads, so a step taken twice in a row ends the same.
            (2, 1) => HIDDEN.set(s[0] + 1),
            (2, 2) => s[2] += HIDDEN.get() * 10,
            // Only alternates.
            (3, 2) => s[2] += HIDDEN.replace(1 - HIDDEN.get()) * 10,
            _ => {}
        }
        Status::Ran
    }
    fn location(s: &[usize; 3], pid: usize) -> String { format!("line {}", s[pid] % 10) }
    fn describe(s: &[usize; 3]) -> Vec<(String, String)> { vec![("s".into(), format!("{s:?}"))] }
    fn invariants() -> Vec<Invariant<[usize; 3]>> {
        vec![Invariant { name: "read".into(), holds: Box::new(|s| HOW != 4 || s[0] == 0 || HIDDEN.replace(HIDDEN.get() + 1) < 20) }]
    }
    fn properties() -> Vec<LeadsTo<[usize; 3]>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<[usize; 3]>>> { Vec::new() }
}

#[test]
fn a_step_that_ends_otherwise_the_second_time_gives_no_verdict() {
    fn verdict<const HOW: u8>() -> Verdict {
        HIDDEN.set(0);
        let options = Options { max_states: 1000, ..Default::default() };
        let history = History::with_settings(1 << 20, std::path::PathBuf::new(), 0);
        let mut ex = Explorer::<Leaky<HOW>>::new("leaky", &options, history);
        let end = ex.run(&options).unwrap();
        let found = ex.found.take();
        assert_eq!(found.hidden.is_some(), matches!(end, Verdict::Hidden));
        let claims = settle(vec![(Kind::Invariant, "read".into())], &[], false, &end, found, 1, &options);
        assert_eq!(claims.refused.is_some(), HOW != 0);
        assert!(HOW == 0 || claims.claims.iter().all(|c| c.status == Answer::Unchecked));
        end
    }
    aloud(|| {
        assert!(matches!(verdict::<0>(), Verdict::Pass));
        assert!(matches!(verdict::<1>(), Verdict::Hidden));
        assert!(matches!(verdict::<2>(), Verdict::Hidden));
        assert!(matches!(verdict::<3>(), Verdict::Hidden));
        assert!(matches!(verdict::<4>(), Verdict::Hidden));
    });
}

struct WideCounter;

impl Model for WideCounter {
    type State = [u64; 12];
    fn init() -> Self::State { [0; 12] }
    fn processes(_: &Self::State) -> usize { 1 }
    fn process_name(pid: usize) -> String { format!("w{pid}") }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { false }
    fn is_done(s: &Self::State, _: usize) -> bool { s[0] >= 25_000 }
    fn step(state: &mut Self::State, _: usize, _: &mut Oracle) -> Status {
        if state[0] >= 25_000 {
            return Status::Blocked;
        }
        let n = state[0] + 1;
        *state = [n, n * 3, n * 5, n * 7, n * 11, n * 13, n * 17, n * 19, n * 23, n * 29, n * 31, n * 37];
        Status::Ran
    }
    fn location(s: &Self::State, _: usize) -> String { format!("n={}", s[0]) }
    fn describe(s: &Self::State) -> Vec<(String, String)> { vec![("n".into(), s[0].to_string())] }
    fn invariants() -> Vec<Invariant<Self::State>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<Self::State>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> { Vec::new() }
    fn rows() -> Option<rows::Rows<Self::State>> { Some(rows::Rows::of()) }
}

#[test]
fn explorer_spills_tree_into_non_exact_mode_and_keeps_every_row() {
    use std::sync::atomic::{AtomicU64, Ordering};
    static TAKEN: AtomicU64 = AtomicU64::new(0);
    const CAP: u64 = 512 * 1024;
    fn take(more: u64) -> bool {
        let cur = TAKEN.load(Ordering::Relaxed);
        if cur.saturating_add(more) > CAP {
            return false;
        }
        TAKEN.store(cur + more, Ordering::Relaxed);
        true
    }
    fn give_back(less: u64) {
        let mut cur = TAKEN.load(Ordering::Relaxed);
        loop {
            let next = cur.saturating_sub(less);
            match TAKEN.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => break,
                Err(now) => cur = now,
            }
        }
    }
    TAKEN.store(0, Ordering::Relaxed);
    let options = Options { max_states: 30_000, check_liveness: false, allow_slow_storage: true, ..Default::default() };
    let history = History::with_test_disk(1024, 64 * 1024 * 1024);
    let budget = history.spill_budget().expect("test disk has budget");
    let mut ex = Explorer::<WideCounter>::new("wide_counter", &options, history);
    let rows = WideCounter::rows().expect("rows");
    let tree = tree::Tree::with_spill(12, take, give_back, budget);
    ex.rows = Some(Kept { rows, tree: Arc::new(tree::Shared::new(tree)) });
    let verdict = ex.run(&options).expect("explorer finishes");
    assert!(matches!(verdict, Verdict::Pass), "{verdict:?}");
    assert_eq!(ex.history.len(), 25_001);
    let kept = ex.rows.as_ref().expect("kept");
    let tree = kept.tree.read();
    assert!(tree.has_spilled(), "expected tree to spill to disk");
    assert!(!tree.is_exact(), "expected tree to switch to non-exact mode");
    assert_eq!(tree.root_count(), ex.history.len());
}

/// Three counters, and words that no two states share, so that nearly every state needs a leaf of its own.
struct Counters;

const COUNT: u64 = 26;

fn counted(count: [u64; 3]) -> [u64; 7] {
    let mixed = |k: u64| (count[0] + COUNT * (count[1] + COUNT * count[2]) + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(k as u32 * 13);
    [count[0], count[1], count[2], mixed(1), mixed(2), mixed(3), mixed(4)]
}

impl Model for Counters {
    type State = [u64; 7];
    fn init() -> [u64; 7] { counted([0; 3]) }
    fn processes(_: &[u64; 7]) -> usize { 3 }
    fn process_name(pid: usize) -> String { format!("c{pid}") }
    fn is_daemon(_: usize) -> bool { false }
    fn is_fair(_: usize) -> bool { false }
    fn is_done(s: &[u64; 7], pid: usize) -> bool { s[pid] == COUNT - 1 }
    fn step(s: &mut [u64; 7], pid: usize, _: &mut Oracle) -> Status {
        if s[pid] == COUNT - 1 { return Status::Done; }
        let mut count = [s[0], s[1], s[2]];
        count[pid] += 1;
        *s = counted(count);
        Status::Ran
    }
    fn location(_: &[u64; 7], _: usize) -> String { "count".into() }
    fn describe(s: &[u64; 7]) -> Vec<(String, String)> { vec![("counts".into(), format!("{s:?}"))] }
    fn invariants() -> Vec<Invariant<[u64; 7]>> { Vec::new() }
    fn properties() -> Vec<LeadsTo<[u64; 7]>> { Vec::new() }
    fn refinements() -> Vec<Box<dyn Refinement<[u64; 7]>>> { Vec::new() }
    fn rows() -> Option<rows::Rows<[u64; 7]>> { Some(rows::Rows::of()) }
}

#[test]
fn a_tree_without_room_at_any_moment_loses_no_state_and_counts_none_twice() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static ASKED: AtomicUsize = AtomicUsize::new(0);
    static NONE_FROM: AtomicUsize = AtomicUsize::new(0);
    static NONE_TO: AtomicUsize = AtomicUsize::new(0);
    fn may_take(_: u64) -> bool {
        let asked = ASKED.fetch_add(1, Ordering::Relaxed);
        !(NONE_FROM.load(Ordering::Relaxed)..NONE_TO.load(Ordering::Relaxed)).contains(&asked)
    }
    let run = |none: std::ops::Range<usize>, threads: usize, spills: bool| {
        ASKED.store(0, Ordering::Relaxed);
        NONE_FROM.store(none.start, Ordering::Relaxed);
        NONE_TO.store(none.end, Ordering::Relaxed);
        let options = Options { max_states: 1 << 20, ..Default::default() };
        let mut ex = Explorer::<Counters>::new("counters", &options, History::with_settings(1 << 18, std::path::PathBuf::new(), 0));
        // States that have no tree are read back from the log.
        ex.keep = 1 << 10;
        ex.rows.as_mut().expect("the states have rows").tree = Arc::new(tree::Shared::new(if spills {
            let budget = Arc::new(history::SpillBudget::new(std::env::temp_dir(), 1 << 30, 1 << 20));
            tree::Tree::with_spill(7, may_take, |_| {}, budget)
        } else {
            tree::Tree::new(7, may_take)
        }));
        let verdict = catch_unwind(AssertUnwindSafe(|| ex.search_on(&options, threads)));
        assert!(matches!(verdict, Ok(Ok(Verdict::Pass))), "no room {none:?} on {threads} threads, spills: {spills}");
        assert_eq!(ex.history.len() as u64, COUNT.pow(3), "no room {none:?} on {threads} threads, spills: {spills}");
        ASKED.load(Ordering::Relaxed)
    };
    for spills in [false, true] {
        let asked = run(0..0, 4, spills);
        for from in (0..asked).step_by(asked.div_ceil(12)) {
            run(from..from + 1, 1 + from % 4, spills);
            run(from..usize::MAX, 4, spills);
        }
    }
}

fn temp_checkpoint(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("danger-ckpt-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir.join("state.ckpt")
}

#[test]
fn checkpoint_and_resume_completes_safety_search_identically() {
    let ckpt = temp_checkpoint("safety");
    let full_opts = Options { max_states: 100_000, check_liveness: false, ..Default::default() };
    let mut full = Explorer::<Counters>::new("counters", &full_opts, History::with_settings(1 << 16, PathBuf::new(), 0));
    assert!(matches!(full.search_on(&full_opts, 1), Ok(Verdict::Pass)));

    let leg1 = Options { max_states: 500, check_liveness: false, checkpoint: Some(ckpt.clone()), ..Default::default() };
    let mut ex1 = Explorer::<Counters>::new("counters", &leg1, History::with_settings(1 << 16, PathBuf::new(), 0));
    assert!(matches!(ex1.search_on(&leg1, 1), Ok(Verdict::Incomplete)));
    assert!(ckpt.is_file());

    let leg2 = Options { max_states: 5_000, check_liveness: false, checkpoint: Some(ckpt.clone()), resume: Some(ckpt.clone()), ..Default::default() };
    let mut ex2 = Explorer::<Counters>::new("counters", &leg2, History::with_settings(1 << 16, PathBuf::new(), 0));
    assert!(matches!(ex2.search_on(&leg2, 2), Ok(Verdict::Incomplete)));

    let leg3 = Options { max_states: 100_000, check_liveness: false, resume: Some(ckpt.clone()), ..Default::default() };
    let mut ex3 = Explorer::<Counters>::new("counters", &leg3, History::with_settings(1 << 16, PathBuf::new(), 0));
    assert!(matches!(ex3.search_on(&leg3, 4), Ok(Verdict::Pass)));
    assert_eq!(ex3.history.len(), full.history.len());
    let _ = std::fs::remove_dir_all(ckpt.parent().unwrap());
}

#[test]
fn checkpoint_and_resume_preserves_failure_and_trace() {
    let ckpt = temp_checkpoint("failure");
    let make_inv = || vec![Invariant { name: "under_four".into(), holds: Box::new(|s: &Collision| s.0 < 4) }];
    let leg1 = Options { max_states: 3, check_liveness: false, checkpoint: Some(ckpt.clone()), ..Default::default() };
    let mut ex1 = Explorer::<Cycle>::new("cycle", &leg1, History::with_settings(8, PathBuf::new(), 0));
    ex1.invariants = make_inv();
    assert!(matches!(ex1.search_on(&leg1, 1), Ok(Verdict::Incomplete)));

    let leg2 = Options { max_states: 10, check_liveness: false, resume: Some(ckpt.clone()), ..Default::default() };
    let mut ex2 = Explorer::<Cycle>::new("cycle", &leg2, History::with_settings(8, PathBuf::new(), 0));
    ex2.invariants = make_inv();
    assert!(matches!(ex2.run(&leg2), Ok(Verdict::Fail)));
    let broken = &ex2.found.borrow().broken;
    assert_eq!(broken.len(), 1);
    assert_eq!(broken[0].id, "under_four");
    assert!(matches!(&broken[0].status, Answer::Broken { trace: Some(t) } if !t.is_empty()));
    let _ = std::fs::remove_dir_all(ckpt.parent().unwrap());
}

#[test]
fn checkpoint_and_resume_preserves_liveness_pass_and_lasso() {
    let ckpt_pass = temp_checkpoint("live-pass");
    let leg1 = Options { max_states: 3, check_liveness: true, checkpoint: Some(ckpt_pass.clone()), ..Default::default() };
    let mut ex1 = Explorer::<Ring<true, false>>::new("ring", &leg1, History::with_settings(8, PathBuf::new(), 0));
    assert!(matches!(ex1.search_on(&leg1, 1), Ok(Verdict::Incomplete)));

    let leg2 = Options { max_states: 10, check_liveness: true, resume: Some(ckpt_pass.clone()), ..Default::default() };
    let mut ex2 = Explorer::<Ring<true, false>>::new("ring", &leg2, History::with_settings(8, PathBuf::new(), 0));
    assert!(matches!(ex2.search_on(&leg2, 1), Ok(Verdict::Pass)));
    assert_eq!(ex2.history.len(), 5);
    let _ = std::fs::remove_dir_all(ckpt_pass.parent().unwrap());

    let ckpt_fail = temp_checkpoint("live-fail");
    let leg1 = Options { max_states: 3, check_liveness: true, checkpoint: Some(ckpt_fail.clone()), ..Default::default() };
    let mut ex1 = Explorer::<Ring<true, true>>::new("ring", &leg1, History::with_settings(8, PathBuf::new(), 0));
    assert!(matches!(ex1.search_on(&leg1, 1), Ok(Verdict::Incomplete)));

    let leg2 = Options { max_states: 10, check_liveness: true, resume: Some(ckpt_fail.clone()), ..Default::default() };
    let mut ex2 = Explorer::<Ring<true, true>>::new("ring", &leg2, History::with_settings(8, PathBuf::new(), 0));
    assert!(matches!(ex2.search_on(&leg2, 1), Ok(Verdict::Fail)));
    assert_eq!(ex2.found.borrow().broken[0].id, "midpoint");
    let _ = std::fs::remove_dir_all(ckpt_fail.parent().unwrap());
}

#[test]
fn checkpoint_saves_on_disk_limit_and_resumes_to_completion() {
    use std::sync::atomic::{AtomicU64, Ordering};
    static TAKEN: AtomicU64 = AtomicU64::new(0);
    fn take(more: u64) -> bool {
        let cur = TAKEN.load(Ordering::Relaxed);
        if cur.saturating_add(more) > 128 * 1024 {
            return false;
        }
        TAKEN.fetch_add(more, Ordering::Relaxed);
        true
    }
    fn give_back(less: u64) {
        let mut cur = TAKEN.load(Ordering::Relaxed);
        loop {
            let next = cur.saturating_sub(less);
            match TAKEN.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => break,
                Err(now) => cur = now,
            }
        }
    }
    TAKEN.store(0, Ordering::Relaxed);
    let ckpt = temp_checkpoint("disk-limit");
    let leg1 = Options { max_states: 30_000, check_liveness: false, allow_slow_storage: true, checkpoint: Some(ckpt.clone()), ..Default::default() };
    let history1 = History::with_test_disk(1024, 64 * 1024);
    let budget1 = history1.spill_budget().expect("test disk has budget");
    let mut ex1 = Explorer::<WideCounter>::new("wide_counter", &leg1, history1);
    ex1.rows = Some(Kept { rows: WideCounter::rows().expect("rows"), tree: Arc::new(tree::Shared::new(tree::Tree::with_spill(12, take, give_back, budget1))) });
    assert!(ex1.search_on(&leg1, 1).is_err());
    assert!(ckpt.is_file());

    let leg2 = Options { max_states: 30_000, check_liveness: false, allow_slow_storage: true, resume: Some(ckpt.clone()), ..Default::default() };
    let mut ex2 = Explorer::<WideCounter>::new("wide_counter", &leg2, History::with_test_disk(1024, 64 * 1024 * 1024));
    assert!(matches!(ex2.search_on(&leg2, 2), Ok(Verdict::Pass)));
    assert_eq!(ex2.history.len(), 25_001);
    let _ = std::fs::remove_dir_all(ckpt.parent().unwrap());
}

#[test]
fn resume_rejects_mismatched_model_options_and_corrupt_file() {
    let ckpt = temp_checkpoint("mismatch");
    let save_opts = Options { max_states: 2, check_liveness: true, checkpoint: Some(ckpt.clone()), ..Default::default() };
    let mut ex = Explorer::<Ring<true, false>>::new("ring", &save_opts, History::with_settings(8, PathBuf::new(), 0));
    assert!(matches!(ex.search_on(&save_opts, 1), Ok(Verdict::Incomplete)));

    let wrong_name = Options { max_states: 10, check_liveness: true, resume: Some(ckpt.clone()), ..Default::default() };
    let mut ex_name = Explorer::<Ring<true, false>>::new("other", &wrong_name, History::with_settings(8, PathBuf::new(), 0));
    assert!(ex_name.search_on(&wrong_name, 1).is_err());

    let wrong_live = Options { max_states: 10, check_liveness: false, resume: Some(ckpt.clone()), ..Default::default() };
    let mut ex_live = Explorer::<Ring<true, false>>::new("ring", &wrong_live, History::with_settings(8, PathBuf::new(), 0));
    assert!(ex_live.search_on(&wrong_live, 1).is_err());

    let wrong_sym = Options { max_states: 10, check_liveness: true, symmetry: false, resume: Some(ckpt.clone()), ..Default::default() };
    let mut ex_sym = Explorer::<Counters>::new("ring", &wrong_sym, History::with_settings(8, PathBuf::new(), 0));
    assert!(ex_sym.search_on(&wrong_sym, 1).is_err());

    let mut bytes = std::fs::read(&ckpt).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff;
    std::fs::write(&ckpt, &bytes).unwrap();
    let mut ex_bad = Explorer::<Ring<true, false>>::new("ring", &Options { max_states: 10, check_liveness: true, resume: Some(ckpt.clone()), ..Default::default() }, History::with_settings(8, PathBuf::new(), 0));
    assert!(ex_bad.search_on(&Options { max_states: 10, check_liveness: true, resume: Some(ckpt.clone()), ..Default::default() }, 1).is_err());

    bytes.truncate(4);
    std::fs::write(&ckpt, &bytes).unwrap();
    let mut ex_trunc = Explorer::<Ring<true, false>>::new("ring", &Options { max_states: 10, check_liveness: true, resume: Some(ckpt.clone()), ..Default::default() }, History::with_settings(8, PathBuf::new(), 0));
    assert!(ex_trunc.search_on(&Options { max_states: 10, check_liveness: true, resume: Some(ckpt.clone()), ..Default::default() }, 1).is_err());
    let _ = std::fs::remove_dir_all(ckpt.parent().unwrap());
}
