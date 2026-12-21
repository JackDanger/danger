use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Debug;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Mutex;
use std::time::Instant;

use crate::oracle::Oracle;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Ran,
    Blocked,
    BlockedOnLock,
    Done,
}

pub struct Invariant<S> {
    pub name: String,
    pub holds: Box<dyn Fn(&S) -> bool>,
}

/// `p ~> q`: whenever `p` holds, `q` holds then or later, on every behavior that is weakly fair to
/// each fair process.
pub struct LeadsTo<S> {
    pub name: String,
    pub p: Box<dyn Fn(&S) -> bool>,
    pub q: Box<dyn Fn(&S) -> bool>,
}

/// A property of every step, checked on each edge of the explored graph: a refinement mapping or a
/// `transition` predicate.
pub trait Refinement<S> {
    fn name(&self) -> &str;
    fn kind(&self) -> &str {
        "REFINEMENT"
    }
    fn check_init(&self, s: &S) -> Result<(), String>;
    fn check_step(&self, from: &S, to: &S) -> Result<(), String>;
}

/// A TLA+ refinement: `map` sends each concrete state to an abstract one, which must satisfy
/// `init` initially and take a `next` step or stutter on every concrete step.
pub struct RefinementOf<S, A> {
    pub name: String,
    pub map: fn(&S) -> A,
    pub init: fn(&A) -> bool,
    pub next: fn(&A, &A) -> bool,
}

impl<S, A: PartialEq + Debug> Refinement<S> for RefinementOf<S, A> {
    fn name(&self) -> &str {
        &self.name
    }

    fn check_init(&self, s: &S) -> Result<(), String> {
        let a = (self.map)(s);
        if (self.init)(&a) {
            Ok(())
        } else {
            Err(format!("the initial state maps to {a:?}, which the abstract Init rejects"))
        }
    }

    fn check_step(&self, from: &S, to: &S) -> Result<(), String> {
        let (a, b) = ((self.map)(from), (self.map)(to));
        if a == b || (self.next)(&a, &b) {
            Ok(())
        } else {
            Err(format!("the step maps {a:?} -> {b:?}, which is neither a stutter nor an abstract Next step"))
        }
    }
}

/// `transition NAME: EXPR;`: a predicate over the state before and after every step.
pub struct Transition<S> {
    pub name: String,
    pub holds: StepPredicate<S>,
}

pub type StepPredicate<S> = Box<dyn Fn(&S, &S) -> bool>;

impl<S> Refinement<S> for Transition<S> {
    fn name(&self) -> &str {
        &self.name
    }

    fn kind(&self) -> &str {
        "TRANSITION"
    }

    fn check_init(&self, _: &S) -> Result<(), String> {
        Ok(())
    }

    fn check_step(&self, from: &S, to: &S) -> Result<(), String> {
        if (self.holds)(from, to) {
            Ok(())
        } else {
            Err("the step breaks it".to_string())
        }
    }
}

pub trait Model {
    type State: Clone + Eq + Hash + Debug;

    fn init() -> Self::State;
    fn processes(s: &Self::State) -> usize;
    fn process_name(pid: usize) -> String;
    fn is_daemon(pid: usize) -> bool;
    fn is_fair(pid: usize) -> bool;
    /// Strong fairness: a process enabled infinitely often moves infinitely often.
    fn is_strong(_pid: usize) -> bool {
        false
    }
    fn is_done(s: &Self::State, pid: usize) -> bool;
    fn step(s: &mut Self::State, pid: usize, oracle: &mut Oracle) -> Status;
    fn location(s: &Self::State, pid: usize) -> String;
    fn describe(s: &Self::State) -> Vec<(String, String)>;
    fn invariants() -> Vec<Invariant<Self::State>>;
    fn properties() -> Vec<LeadsTo<Self::State>>;
    fn refinements() -> Vec<Box<dyn Refinement<Self::State>>>;
    /// `eventually always P` properties: every fair behavior reaches a point after which `P`
    /// holds forever.
    fn persistence() -> Vec<Invariant<Self::State>> {
        Vec::new()
    }
    /// A `model` block's constraints: the search does not continue from a state that breaks one.
    fn constraints() -> Vec<Invariant<Self::State>> {
        Vec::new()
    }
    /// A linear message that can never be received, in a state where no process can move.
    fn leaked(_s: &Self::State) -> Option<String> {
        None
    }
    /// Whether some access is weaker than `seqcst`, so a pass needs the robustness test.
    fn weak_orderings() -> bool {
        false
    }
}

pub struct Options {
    pub max_states: usize,
    pub check_liveness: bool,
}

static FINE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--fine` atomicity: every send and unlock is its own transition instead of joining the step
/// before it.
pub fn fine() -> bool {
    FINE.load(std::sync::atomic::Ordering::Relaxed)
}

static SPLITS_LOCKS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether an unlock in the step that took its lock is its own transition, as it must be when a
/// liveness property is checked (`proofs/src/Lassos.antt`).
pub fn splits_locks() -> bool {
    SPLITS_LOCKS.load(std::sync::atomic::Ordering::Relaxed)
}

const CHECKER_OPTIONS: &str = "the checker takes --max-states N, --no-liveness and --fine";

fn refuse_option(message: String) -> ! {
    eprintln!("error: {message}; {CHECKER_OPTIONS}");
    std::process::exit(64)
}

impl Options {
    pub fn from_args() -> Self {
        let mut options = Options { max_states: 50_000_000, check_liveness: true };
        let mut args = std::env::args().skip(1);
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--max-states" => {
                    let value = args.next().unwrap_or_default();
                    options.max_states = value
                        .replace('_', "")
                        .parse()
                        .unwrap_or_else(|_| refuse_option(format!("--max-states takes a number of states, not `{value}`")))
                }
                "--no-liveness" => options.check_liveness = false,
                "--fine" => FINE.store(true, std::sync::atomic::Ordering::Relaxed),
                other => refuse_option(format!("unknown checker option `{other}`")),
            }
        }
        options
    }
}

#[derive(Default)]
struct FoldHasher(u64);

impl Hasher for FoldHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.0 = (self.0 ^ u64::from_le_bytes(word)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = value;
    }
}

type Fingerprints = HashMap<u64, u32, BuildHasherDefault<FoldHasher>>;

/// A 64-bit fingerprint, as in TLC: with n distinct states the chance that two collide (and one
/// is wrongly treated as already explored) is about n²/2⁶⁵, around 1e-4 at fifty million states.
fn fingerprint<S: Hash>(s: &S) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    s.hash(&mut hasher);
    hasher.finish()
}

/// A transition in the explored graph. `sender` is set when the step received a message from a
/// pairwise-FIFO mailbox: receiving from a given sender is an action under strong fairness.
#[derive(Clone, Copy)]
struct Edge {
    to: u32,
    pid: u16,
    sender: u16,
    spurious: bool,
}

const NO_SENDER: u16 = u16::MAX;

/// Marks a step of a strongly fair process that received nothing: under strong fairness the whole
/// process is one action, tracked like a receive from one more sender.
const STRONG_PROCESS: u16 = u16::MAX - 1;

const ROOT: u32 = u32::MAX;

/// What the explorer remembers about each distinct state besides its fingerprint: how it was first
/// reached. Counterexample states are rebuilt by replaying the steps from the initial state.
struct Node {
    parent: u32,
    pid: u16,
}

struct Liveness {
    edges: Vec<Vec<Edge>>,
    enabled: Vec<u64>,
    p: Vec<Vec<bool>>,
    q: Vec<Vec<bool>>,
    persistent: Vec<Vec<bool>>,
}

static PANIC_MESSAGE: Mutex<Option<String>> = Mutex::new(None);

fn silence_panics() {
    std::panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        let message = payload
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "panic".to_string());
        *PANIC_MESSAGE.lock().unwrap() = Some(message);
    }));
}

/// Whether a panic is Rust's report of an arithmetic overflow, which a release build would wrap.
fn is_overflow(message: &str) -> bool {
    message.starts_with("attempt to ") && message.ends_with(" with overflow")
}

enum Verdict {
    Pass,
    Fail,
    Incomplete,
    NotRobust,
}

/// One successor of a step: the state, the sender it received from, and whether a `cas_weak`
/// failed spuriously on the way.
struct Successor<S> {
    state: S,
    sender: u16,
    spurious: bool,
}

pub fn check<M: Model>(name: &str, options: Options) {
    silence_panics();
    let started = Instant::now();
    let verdict = Explorer::<M>::new(name, &options).run(&options);
    let seconds = started.elapsed().as_secs_f64();
    let (word, code, next) = match verdict {
        Verdict::Pass => ("PASS", 0, "Every reachable state within the model’s bounds passed."),
        Verdict::Fail => (
            "FAIL",
            1,
            "The trace above shows a shortest schedule that reaches the failure.",
        ),
        Verdict::Incomplete => (
            "INCOMPLETE, the state bound was reached",
            2,
            "Nothing failed in the states explored, but not every state was. Raise the bound with `--max-states N`, or shrink the values in the file's `model { .. }` block.",
        ),
        Verdict::NotRobust => (
            "REFUSED, the program may have behaviors that are not sequentially consistent",
            3,
            "The checker explores sequentially consistent runs only, so it gives no verdict on a program whose weak accesses race.",
        ),
    };
    println!("\nRESULT: {word} ({seconds:.2}s)");
    println!("  {next}");
    std::process::exit(code)
}

fn replay_diverged() -> ! {
    eprintln!(
        "internal error: replaying the trace did not reach the state the search found. A step's outcome must depend \
         only on the state and its `choose` picks, and code that reads a clock, a random number or a thread id breaks that."
    );
    std::process::exit(70)
}

/// A step that panicked: the message and the nondeterministic choices that led to it.
struct StepPanic {
    message: String,
    choices: Vec<usize>,
}

/// Every way process `pid` can step from `state`, in choice order. The
/// caller drains the buffer after each call, retaining its allocation.
fn successors<M: Model>(state: &M::State, pid: usize, found: &mut Vec<Successor<M::State>>) -> Result<Status, StepPanic> {
    debug_assert!(found.is_empty());
    let mut prefix = Vec::new();
    loop {
        let mut successor = state.clone();
        let mut oracle = Oracle::new(prefix);
        match catch_unwind(AssertUnwindSafe(|| M::step(&mut successor, pid, &mut oracle))) {
            Err(_) => {
                let message = PANIC_MESSAGE.lock().unwrap().take().unwrap_or_default();
                return Err(StepPanic { message, choices: oracle.choices_made().to_vec() });
            }
            Ok(Status::Ran) => {
                let action = match oracle.received_from {
                    Some(sender) => sender as u16,
                    None if M::is_strong(pid) => STRONG_PROCESS,
                    None => NO_SENDER,
                };
                found.push(Successor { state: successor, sender: action, spurious: oracle.spurious })
            }
            Ok(other) => return Ok(other),
        }
        match oracle.next_prefix() {
            Some(next) => prefix = next,
            None => return Ok(Status::Ran),
        }
    }
}

struct Explorer<M: Model> {
    name: String,
    processes: usize,
    invariants: Vec<Invariant<M::State>>,
    properties: Vec<LeadsTo<M::State>>,
    refinements: Vec<Box<dyn Refinement<M::State>>>,
    persistence: Vec<Invariant<M::State>>,
    constraints: Vec<Invariant<M::State>>,
    nodes: Vec<Node>,
    seen: Fingerprints,
    liveness: Option<Liveness>,
    /// States that break a constraint: kept, never expanded, and never a stopping point.
    outside: HashSet<u32>,
    /// The first race on a weak access: its description, the state, and the process that stepped.
    race: Option<(String, u32, usize)>,
}

impl<M: Model> Explorer<M> {
    fn new(name: &str, options: &Options) -> Self {
        let processes = M::processes(&M::init());
        assert!(processes <= 64, "the prototype checker supports at most 64 processes");
        let properties = if options.check_liveness { M::properties() } else { Vec::new() };
        let persistence = if options.check_liveness { M::persistence() } else { Vec::new() };
        let checks_liveness = !properties.is_empty() || !persistence.is_empty();
        SPLITS_LOCKS.store(checks_liveness, std::sync::atomic::Ordering::Relaxed);
        let liveness = checks_liveness.then(|| Liveness {
            edges: Vec::new(),
            enabled: Vec::new(),
            p: vec![Vec::new(); properties.len()],
            q: vec![Vec::new(); properties.len()],
            persistent: vec![Vec::new(); persistence.len()],
        });
        Explorer {
            name: name.to_string(),
            processes,
            invariants: M::invariants(),
            properties,
            refinements: M::refinements(),
            persistence,
            constraints: M::constraints(),
            nodes: Vec::new(),
            seen: Fingerprints::default(),
            liveness,
            outside: HashSet::new(),
            race: None,
        }
    }

    fn admit(&mut self, state: &M::State, fingerprint: u64, parent: u32, pid: usize) -> u32 {
        let id = self.nodes.len() as u32;
        self.seen.insert(fingerprint, id);
        self.nodes.push(Node { parent, pid: pid as u16 });
        if let Some(live) = &mut self.liveness {
            live.edges.push(Vec::new());
            live.enabled.push(0);
            for (k, property) in self.properties.iter().enumerate() {
                live.p[k].push((property.p)(state));
                live.q[k].push((property.q)(state));
            }
            for (k, property) in self.persistence.iter().enumerate() {
                live.persistent[k].push((property.holds)(state));
            }
        }
        id
    }

    fn run(mut self, options: &Options) -> Verdict {
        let fair: Vec<String> = (0..self.processes).filter(|&p| M::is_fair(p)).map(M::process_name).collect();
        let count = |n, one: &str, many: &str| format!("{n} {}", if n == 1 { one } else { many });
        let mut summary = vec![count(self.processes, "process", "processes")];
        for (n, one, many) in [
            (self.invariants.len(), "invariant", "invariants"),
            (self.properties.len() + self.persistence.len(), "liveness property", "liveness properties"),
            (self.refinements.len(), "refinement", "refinements"),
        ] {
            if n > 0 { summary.push(count(n, one, many)); }
        }
        println!("danger check {}  ·  {}", self.name, summary.join("  ·  "));
        if self.liveness.is_some() {
            let strong: Vec<String> = (0..self.processes).filter(|&p| M::is_strong(p)).map(M::process_name).collect();
            if !fair.is_empty() {
                println!("Assuming weak fairness for {}", fair.join(", "));
            }
            if !strong.is_empty() {
                println!("Assuming strong fairness for {}", strong.join(", "));
            }
        }
        let init = M::init();
        let init_fp = fingerprint(&init);
        self.admit(&init, init_fp, ROOT, 0);
        if let Some(broken) = self.invariants.iter().find(|inv| !(inv.holds)(&init)) {
            println!("\nINVARIANT VIOLATED: `{}` fails in the initial state", broken.name);
            println!("  It is false before any process moves: check the initial values of the shared and aux state it reads.");
            self.print_trace(0, None);
            return Verdict::Fail;
        }
        for refinement in &self.refinements {
            if let Err(why) = refinement.check_init(&init) {
                println!("\n{} VIOLATED: `{}`: {why}", refinement.kind(), refinement.name());
                println!("  The mapping fails before any process moves.");
                self.print_trace(0, None);
                return Verdict::Fail;
            }
        }

        let mut frontier: VecDeque<(u32, M::State)> = VecDeque::from([(0, init)]);
        let mut transitions: u64 = 0;
        let mut nexts = Vec::new();
        let show_progress = std::env::var_os("DANGER_CHECK_PROGRESS").is_some();
        while let Some((current, state)) = frontier.pop_front() {
            if self.nodes.len() > options.max_states {
                println!("stopped after {} states, the bound that --max-states sets", self.nodes.len());
                return Verdict::Incomplete;
            }
            let mut enabled = 0u64;
            let mut waiting_on_lock = Vec::new();
            for pid in 0..self.processes {
                let stepped = successors::<M>(&state, pid, &mut nexts);
                if let Some(race) = crate::hb::take() {
                    self.race.get_or_insert((race, current, pid));
                }
                let status = match stepped {
                    Ok(found) => found,
                    Err(StepPanic { message, choices }) => {
                        let overflow = is_overflow(&message);
                        let kind = if overflow { "OVERFLOW" } else { "ASSERTION FAILED" };
                        println!("\n{kind} in {} at {}:\n  {message}", M::process_name(pid), M::location(&state, pid));
                        if overflow {
                            println!("  An integer went out of its type's range. A `danger build --release` binary would wrap it silently.");
                        } else {
                            println!("  A step panicked: for example a failed assert!, an unwrap of None, an index out of range, a message no arm handles, or a broken contract.");
                        }
                        if !choices.is_empty() {
                            println!("  (nondeterministic choices in the failing step: {choices:?})");
                        }
                        self.print_trace(current, None);
                        println!("  then {} panics in its next step, from {}", M::process_name(pid), M::location(&state, pid));
                        return Verdict::Fail;
                    }
                };
                if status == Status::BlockedOnLock {
                    waiting_on_lock.push(pid);
                }
                if !nexts.is_empty() {
                    enabled |= 1 << pid;
                }
                for Successor { state: next, sender, spurious } in nexts.drain(..) {
                    transitions += 1;
                    let fp = fingerprint(&next);
                    let mut enqueue = false;
                    let target = match self.seen.get(&fp) {
                        Some(&id) => id,
                        None => {
                            let id = self.admit(&next, fp, current, pid);
                            if let Some(broken) = self.invariants.iter().find(|inv| !(inv.holds)(&next)) {
                                println!("\nINVARIANT VIOLATED: `{}`", broken.name);
                                println!("  It holds in every state before the last one of this trace, and is false in that one.");
                                println!("explored {} states and {transitions} transitions before the violation", self.nodes.len());
                                self.print_trace(id, None);
                                println!("  `{}` is false here.", broken.name);
                                return Verdict::Fail;
                            }
                            if self.nodes.len().is_multiple_of(1_000_000) {
                                if show_progress {
                                    eprint!("\r\x1b[2K  Checking {}  •  {} states", self.name, self.nodes.len());
                                } else {
                                    println!("  {} states, {} in the frontier", self.nodes.len(), frontier.len());
                                }
                            }
                            if self.constraints.iter().all(|c| (c.holds)(&next)) {
                                enqueue = true;
                            } else {
                                self.outside.insert(id);
                            }
                            id
                        }
                    };
                    for refinement in &self.refinements {
                        if let Err(why) = refinement.check_step(&state, &next) {
                            println!(
                                "\n{} VIOLATED: `{}`: {why}\n  (in the step {} takes from {})",
                                refinement.kind(),
                                refinement.name(),
                                M::process_name(pid),
                                M::location(&state, pid)
                            );
                            self.print_trace(current, Some((pid, target)));
                            println!("  The last step is the one `{}` rejects.", refinement.name());
                            return Verdict::Fail;
                        }
                    }
                    // Refinements borrow the successor. Once checked, move
                    // that same state into the FIFO instead of cloning it.
                    if enqueue {
                        frontier.push_back((target, next));
                    }
                    if let Some(live) = &mut self.liveness {
                        live.edges[current as usize].push(Edge { to: target, pid: pid as u16, sender, spurious });
                    }
                }
            }
            if let Some(live) = &mut self.liveness {
                live.enabled[current as usize] = enabled;
            }
            if enabled == 0 {
                let unfinished: Vec<usize> =
                    (0..self.processes).filter(|&pid| !M::is_daemon(pid) && !M::is_done(&state, pid)).collect();
                if !waiting_on_lock.is_empty() || !unfinished.is_empty() {
                    println!("\nDEADLOCK: no process can take a step");
                    for pid in waiting_on_lock.iter().chain(unfinished.iter().filter(|p| !waiting_on_lock.contains(p))) {
                        println!("  {} is stuck at {}", M::process_name(*pid), M::location(&state, *pid));
                    }
                    println!("  Each one waits on a lock, a `receive` or a `load .. until` that no process left can satisfy.");
                    println!("  A process that should be allowed to wait forever, such as a server, is declared `daemon`.");
                    self.print_trace(current, None);
                    return Verdict::Fail;
                }
                if let Some(why) = M::leaked(&state) {
                    println!("\nLEAK: {why}");
                    println!("  Every process has stopped, and a linear message was never received: a message must be consumed exactly once.");
                    self.print_trace(current, None);
                    return Verdict::Fail;
                }
            }
        }
        println!(
            "explored {} distinct states, {transitions} transitions: no invariant, assertion, deadlock or refinement violation",
            self.nodes.len()
        );
        if let Some((race, at, pid)) = self.race.take() {
            println!("\nNOT ROBUST: {race}");
            println!("  No violation is reachable under sequential consistency, but a pass needs every race to be between two seqcst accesses.");
            println!("  Use a stronger ordering on one of the two accesses, or mark the location #[model(havoc)].");
            self.print_trace(at, None);
            println!("  then {} makes the racing access in its next step", M::process_name(pid));
            return Verdict::NotRobust;
        }
        if M::weak_orderings() && self.liveness.is_some() {
            println!("robust: every race in every explored execution is between two seqcst accesses");
            println!("assuming every write eventually becomes visible to every thread (needed for liveness under weak orderings)");
        }
        let mut verdict = Verdict::Pass;
        for k in 0..self.properties.len() {
            if !self.check_leads_to(k) {
                verdict = Verdict::Fail;
            }
        }
        for k in 0..self.persistence.len() {
            if !self.check_eventually_always(k) {
                verdict = Verdict::Fail;
            }
        }
        verdict
    }

    fn step_to(&self, state: &M::State, pid: usize, target: u32) -> M::State {
        let mut nexts = Vec::new();
        if successors::<M>(state, pid, &mut nexts).is_err() { replay_diverged() }
        let Some(next) = nexts.into_iter().map(|successor| successor.state).find(|s| self.seen.get(&fingerprint(s)) == Some(&target)) else {
            replay_diverged()
        };
        next
    }

    fn path_from_root(&self, mut at: u32) -> Vec<(usize, u32)> {
        let mut steps = Vec::new();
        while self.nodes[at as usize].parent != ROOT {
            let node = &self.nodes[at as usize];
            steps.push((node.pid as usize, at));
            at = node.parent;
        }
        steps.reverse();
        steps
    }

    fn print_trace(&self, at: u32, extra: Option<(usize, u32)>) {
        let mut steps = self.path_from_root(at);
        steps.extend(extra);
        self.print_behavior(&steps, None);
    }

    fn print_behavior(&self, steps: &[(usize, u32)], loop_from: Option<usize>) {
        let mut state = M::init();
        let mut previous = M::describe(&state);
        let plural = if steps.len() == 1 { "" } else { "s" };
        println!("\nCounterexample, {} step{plural}. Each step names the process that moved, the statement it", steps.len());
        println!("moved from and the one it stopped at, then every variable it changed (old -> new).");
        println!("Initial state:");
        for (key, value) in &previous {
            println!("    {key} = {value}");
        }
        for (number, &(pid, target)) in steps.iter().enumerate() {
            if loop_from == Some(number) {
                println!("  ---- from here the behavior repeats forever: steps {} to {} form a cycle ----", number + 1, steps.len());
            }
            let next = self.step_to(&state, pid, target);
            println!(
                "  {:>3}. {:<14} {}\n         {:<14} -> {}",
                number + 1,
                M::process_name(pid),
                M::location(&state, pid),
                "",
                M::location(&next, pid)
            );
            let current = M::describe(&next);
            for ((key, old), (_, new)) in previous.iter().zip(current.iter()) {
                if old != new && !key.ends_with(".pc") {
                    println!("         {key}: {old} -> {new}");
                }
            }
            previous = current;
            state = next;
        }
    }

    fn check_leads_to(&self, k: usize) -> bool {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let name = &self.properties[k].name;
        let (p, q) = (&live.p[k], &live.q[k]);
        let count = self.nodes.len();
        let mut reached_from = vec![ROOT; count];
        let mut pending = vec![false; count];
        let mut queue = VecDeque::new();
        for id in 0..count {
            if p[id] && !q[id] {
                pending[id] = true;
                queue.push_back(id as u32);
            }
        }
        let triggers = queue.len();
        while let Some(at) = queue.pop_front() {
            for edge in &live.edges[at as usize] {
                let to = edge.to as usize;
                if !q[to] && !pending[to] {
                    pending[to] = true;
                    reached_from[to] = at;
                    queue.push_back(edge.to);
                }
            }
        }
        let prefix_to = |entry: u32| -> Vec<(usize, u32)> {
            let mut tail = Vec::new();
            let mut at = entry;
            while reached_from[at as usize] != ROOT {
                let before = reached_from[at as usize];
                let pid = live.edges[before as usize].iter().find(|e| e.to == at).map_or(0, |e| e.pid as usize);
                tail.push((pid, at));
                at = before;
            }
            tail.reverse();
            let mut steps = self.path_from_root(at);
            steps.extend(tail);
            steps
        };

        let fair: u64 = (0..self.processes).filter(|&pid| M::is_fair(pid)).fold(0, |mask, pid| mask | 1 << pid);
        for (id, &is_pending) in pending.iter().enumerate() {
            if self.outside.contains(&(id as u32)) {
                continue;
            }
            let stuck = live.enabled[id] == 0;
            let may_stutter = live.enabled[id] & fair == 0 && live.edges[id].iter().all(|e| e.sender == NO_SENDER);
            if is_pending && (stuck || may_stutter) {
                println!("\nLIVENESS VIOLATED: `{name}`: the system stops before the goal holds");
                println!("  The trace reaches a state where the left side has held and the right side has not since, and no fair process moves again.");
                self.print_behavior(&prefix_to(id as u32), None);
                if stuck {
                    println!("  (no process can move again)");
                } else {
                    println!("  (only processes without fairness can move, and they may never do so)");
                }
                return false;
            }
        }
        if let Some((component, members)) = self.fair_component(&pending, None) {
            println!("\nLIVENESS VIOLATED: `{name}`: a fair behavior cycles forever without reaching the goal");
            println!("  Every fair process keeps moving in the cycle, so fairness does not rule it out: the program itself never reaches the goal.");
            let entry = component[0];
            let mut steps = prefix_to(entry);
            let loop_from = steps.len();
            for (to, pid) in fair_cycle(&live.edges, entry, &members) {
                steps.push((pid as usize, to));
            }
            self.print_behavior(&steps, Some(loop_from));
            return false;
        }
        println!("liveness `{name}` holds (triggered in {triggers} states)");
        true
    }
}

impl<M: Model> Explorer<M> {
    /// `eventually always P` fails when some fair behavior leaves `P` infinitely often, or stops in
    /// a state outside `P`.
    fn check_eventually_always(&self, k: usize) -> bool {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let name = &self.persistence[k].name;
        let outside_p: Vec<bool> = live.persistent[k].iter().map(|holds| !holds).collect();
        let fair: u64 = (0..self.processes).filter(|&pid| M::is_fair(pid)).fold(0, |mask, pid| mask | 1 << pid);
        for (id, &bad) in outside_p.iter().enumerate() {
            if !bad || self.outside.contains(&(id as u32)) {
                continue;
            }
            let stuck = live.enabled[id] == 0;
            let may_stutter = live.enabled[id] & fair == 0 && live.edges[id].iter().all(|e| e.sender == NO_SENDER);
            if stuck || may_stutter {
                println!("\nLIVENESS VIOLATED: `{name}`: the system may stop where it does not hold");
                println!("  The trace ends in a state where it is false and no fair process can move again.");
                self.print_behavior(&self.path_from_root(id as u32), None);
                return false;
            }
        }
        let everywhere = vec![true; outside_p.len()];
        if let Some((component, members)) = self.fair_component(&everywhere, Some(&outside_p)) {
            println!("\nLIVENESS VIOLATED: `{name}`: a fair behavior leaves it again and again");
            println!("  Every fair process keeps moving in the cycle, and the cycle passes through states where it is false.");
            let entry = *component.iter().find(|&&s| outside_p[s as usize]).unwrap_or(&component[0]);
            let mut steps = self.path_from_root(entry);
            let loop_from = steps.len();
            for (to, pid) in fair_cycle(&live.edges, entry, &members) {
                steps.push((pid as usize, to));
            }
            self.print_behavior(&steps, Some(loop_from));
            return false;
        }
        println!("liveness `{name}` holds");
        true
    }

    /// Finds a strongly connected set of `inside` states that a fair behavior can stay in forever:
    /// weak fairness for each fair process, and strong fairness for receiving from each sender.
    /// Streett-style: a component that starves some receive action loses the states where that
    /// action is enabled, and what remains is searched again.
    fn fair_component(&self, inside: &[bool], required: Option<&[bool]>) -> Option<(Vec<u32>, HashSet<u32>)> {
        let live = self.liveness.as_ref()?;
        for component in strongly_connected(&live.edges, inside) {
            let members: HashSet<u32> = component.iter().copied().collect();
            let mut stepped = 0u64;
            let mut sometimes_disabled = 0u64;
            let mut taken: HashSet<(u16, u16)> = HashSet::new();
            let mut offered: HashSet<(u16, u16)> = HashSet::new();
            for &s in &component {
                sometimes_disabled |= !live.enabled[s as usize];
                for edge in &live.edges[s as usize] {
                    if edge.spurious {
                        continue;
                    }
                    if edge.sender != NO_SENDER {
                        offered.insert((edge.pid, edge.sender));
                    }
                    if members.contains(&edge.to) {
                        stepped |= 1 << edge.pid;
                        if edge.sender != NO_SENDER {
                            taken.insert((edge.pid, edge.sender));
                        }
                    }
                }
            }
            if stepped == 0 {
                continue;
            }
            let weakly_unfair = (0..self.processes)
                .any(|pid| M::is_fair(pid) && stepped & (1 << pid) == 0 && sometimes_disabled & (1 << pid) == 0);
            if weakly_unfair {
                continue;
            }
            let starved: HashSet<(u16, u16)> = offered.difference(&taken).copied().collect();
            if starved.is_empty() {
                if required.is_none_or(|r| component.iter().any(|&s| r[s as usize])) {
                    return Some((component, members));
                }
                continue;
            }
            let mut rest = vec![false; inside.len()];
            for &s in &component {
                let offers_starved = live.edges[s as usize]
                    .iter()
                    .any(|e| e.sender != NO_SENDER && starved.contains(&(e.pid, e.sender)));
                rest[s as usize] = !offers_starved;
            }
            if let Some(found) = self.fair_component(&rest, required) {
                return Some(found);
            }
        }
        None
    }
}

fn fair_cycle(edges: &[Vec<Edge>], entry: u32, members: &HashSet<u32>) -> Vec<(u32, u16)> {
    let shortest = |from: u32, goal: &dyn Fn(Edge) -> bool| -> Vec<(u32, u16)> {
        let mut parent: HashMap<u32, (u32, u16)> = HashMap::new();
        let mut queue = VecDeque::from([from]);
        let mut seen = HashSet::from([from]);
        while let Some(at) = queue.pop_front() {
            for &edge in &edges[at as usize] {
                if !members.contains(&edge.to) || edge.spurious {
                    continue;
                }
                if goal(edge) {
                    let mut path = vec![(edge.to, edge.pid)];
                    let mut cursor = at;
                    while cursor != from {
                        let (before, pid) = parent[&cursor];
                        path.push((cursor, pid));
                        cursor = before;
                    }
                    path.reverse();
                    return path;
                }
                if seen.insert(edge.to) {
                    parent.insert(edge.to, (at, edge.pid));
                    queue.push_back(edge.to);
                }
            }
        }
        Vec::new()
    };
    let mut labels: Vec<(u16, u16)> = members
        .iter()
        .flat_map(|&s| edges[s as usize].iter().filter(|e| members.contains(&e.to) && !e.spurious).map(|e| (e.pid, e.sender)))
        .collect();
    labels.sort();
    labels.dedup();
    let mut cycle = Vec::new();
    let mut at = entry;
    for (pid, sender) in labels {
        let leg = shortest(at, &|e: Edge| e.pid == pid && e.sender == sender);
        if let Some(&(end, _)) = leg.last() {
            at = end;
        }
        cycle.extend(leg);
    }
    if at != entry {
        cycle.extend(shortest(at, &|e: Edge| e.to == entry));
    }
    cycle
}

fn strongly_connected(edges: &[Vec<Edge>], inside: &[bool]) -> Vec<Vec<u32>> {
    let count = edges.len();
    let mut index = vec![u32::MAX; count];
    let mut low = vec![0u32; count];
    let mut on_stack = vec![false; count];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut counter = 0u32;
    for root in 0..count {
        if !inside[root] || index[root] != u32::MAX {
            continue;
        }
        let mut work: Vec<(u32, usize)> = vec![(root as u32, 0)];
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root as u32);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut next_edge)) = work.last_mut() {
            let out = &edges[v as usize];
            if *next_edge < out.len() {
                let edge = out[*next_edge];
                let w = edge.to as usize;
                *next_edge += 1;
                if !inside[w] || edge.spurious {
                    continue;
                }
                if index[w] == u32::MAX {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w as u32);
                    on_stack[w] = true;
                    work.push((w as u32, 0));
                } else if on_stack[w] {
                    low[v as usize] = low[v as usize].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(parent, _)) = work.last() {
                    low[parent as usize] = low[parent as usize].min(low[v as usize]);
                }
                if low[v as usize] == index[v as usize] {
                    let mut component = Vec::new();
                    loop {
                        let w = stack.pop().unwrap();
                        on_stack[w as usize] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    components.push(component);
                }
            }
        }
    }
    components
}
