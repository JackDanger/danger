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
