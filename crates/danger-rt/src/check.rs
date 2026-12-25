use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::io;
use std::mem::size_of;
use std::rc::Rc;

#[doc(hidden)]
pub mod audit;
mod graph;
mod history;
mod symmetry;
use graph::{Flags, GoalCuts, Graph};
#[doc(hidden)]
pub mod packed;
#[cfg(test)]
mod tests;
use history::History;
use symmetry::Symmetry;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;
use std::sync::Mutex;
use std::time::Instant;

use crate::claims::{Answers, Claim, Kind, Scope, Status as Answer, ANSWERS};
use crate::oracle::{Oracle, StepLimit, STEP_FUEL};

/// What was printed since [`evidence`] began, which is the trace of the claim that broke.
static SAID: Mutex<String> = Mutex::new(String::new());

/// Prints a line, and keeps it for the claim it may be evidence of.
macro_rules! say {
    ($($text:tt)*) => {
        tell(format_args!($($text)*))
    };
}

/// Apart from its callers, which each model compiles again.
#[inline(never)]
fn tell(line: std::fmt::Arguments<'_>) {
    let line = line.to_string();
    println!("{line}");
    let mut said = SAID.lock().unwrap();
    said.push_str(&line);
    said.push('\n');
}

fn evidence() -> String {
    std::mem::take(&mut *SAID.lock().unwrap())
}

/// The members of a `for p in ..` family are one claim.
fn family(name: &str) -> &str {
    name.split('[').next().unwrap_or(name)
}

/// The line that a process position names.
fn line_of(location: &str) -> Option<u32> {
    location.strip_prefix("line ")?.split(':').next()?.parse().ok()
}

/// What a search found out, beside its verdict.
#[derive(Default)]
struct Found {
    broken: Vec<Claim>,
    /// Properties that hold, by family. A family with a broken member is in `broken` too.
    held: BTreeSet<String>,
    vacuous: BTreeSet<String>,
    /// Every state within the constraints was expanded, and there was a process to expand.
    finished: bool,
    race: Option<String>,
    cut: u64,
}

impl Found {
    #[inline(never)]
    fn broke(&mut self, kind: Kind, id: &str, line: Option<u32>, reason: String) {
        let trace = Some(evidence().trim_matches('\n').to_owned());
        let status = Answer::Broken { trace };
        self.broken.push(Claim { kind, id: id.to_owned(), line, status, reason, next: String::new(), accepted: None });
    }
}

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
    fn noun(&self) -> &'static str {
        "refinement"
    }
    fn claim(&self) -> Kind {
        Kind::Refinement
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

    fn noun(&self) -> &'static str {
        "transition"
    }

    fn claim(&self) -> Kind {
        Kind::Transition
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

/// A predicate that panicked, so it is neither true nor false.
struct Unanswered {
    kind: &'static str,
    name: String,
    message: String,
}

impl Unanswered {
    fn print(&self) {
        let what = if is_overflow(&self.message) { "OVERFLOW" } else { "ASSERTION FAILED" };
        say!("\n{what} in {} `{}`:\n  {}", self.kind, self.name, self.message);
        say!("  It panicked instead of being true or false in the last state below: for example an index out of range or an unwrap of None.");
    }
}

/// Asks a predicate from the model, which is user code and may panic.
fn ask<T>(kind: &'static str, name: &str, predicate: impl FnOnce() -> T) -> Result<T, Unanswered> {
    catch_unwind(AssertUnwindSafe(predicate)).map_err(|_| Unanswered {
        kind,
        name: name.to_string(),
        message: PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default(),
    })
}

/// The first of these that is false in the state.
fn first_broken<'a, S>(kind: &'static str, all: &'a [Invariant<S>], state: &S) -> Result<Option<&'a Invariant<S>>, Unanswered> {
    for predicate in all {
        if !ask(kind, &predicate.name, || (predicate.holds)(state))? {
            return Ok(Some(predicate));
        }
    }
    Ok(None)
}

pub trait Model {
    type State: Clone + Eq + Hash + Debug;

    /// Generated programs can share identical globals, process locals
    /// and mailboxes across a wide search frontier.
    fn snapshots() -> Option<Box<dyn packed::Codec<Self::State>>> {
        None
    }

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
    /// Sets of processes that run the same code and cannot learn which one they are, so that
    /// `permute` maps every step to a step.
    fn interchangeable(_s: &Self::State) -> Vec<std::ops::Range<usize>> {
        Vec::new()
    }
    /// The state in which process `p` has become process `to[p]`.
    fn permute(s: &Self::State, _to: &[usize]) -> Self::State {
        s.clone()
    }
    /// A hash of all that belongs to one process of an interchangeable set.
    fn process_key(_s: &Self::State, pid: usize) -> u64 {
        pid as u64
    }
    /// Whether an invariant, transition or refinement can tell interchangeable processes apart.
    fn tells_apart(_predicate: &str) -> bool {
        true
    }
    /// Whether the MIR explorer runs every weak access with the order it was written with, so it
    /// can judge a program this checker refuses.
    fn mir_decides() -> bool {
        false
    }
    /// Whether some access is weaker than `seqcst`, so a pass needs the robustness test.
    fn weak_orderings() -> bool {
        false
    }
}

pub struct Options {
    pub max_states: usize,
    pub check_liveness: bool,
    /// `--no-symmetry`: explore every relabeling of interchangeable processes.
    pub symmetry: bool,
    /// `--trace PATH`: replay one observed schedule instead of exploring.
    pub trace: Option<PathBuf>,
    /// `--allow-slow-storage`: keep exploring once older states are gone from memory.
    pub allow_slow_storage: bool,
    /// The storage check refuses at this many spilled records unless allowed above.
    pub slow_storage_records: usize,
}

/// Spilled records are read back at a measured ~19µs each on the pg-lock
/// models (12.4M spilled cost ~236s of reads); 3M therefore marks about a
/// minute of state-file reading, past which the check is disk-bound.
pub const SPILL_MINUTE_RECORDS: usize = 3_000_000;

impl Default for Options {
    fn default() -> Self {
        Self {
            max_states: usize::MAX,
            check_liveness: true,
            symmetry: true,
            trace: None,
            allow_slow_storage: false,
            slow_storage_records: SPILL_MINUTE_RECORDS,
        }
    }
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

const CHECKER_OPTIONS: &str =
    "the checker takes --max-states N, --no-liveness, --no-symmetry, --fine, --trace PATH and --allow-slow-storage";

fn refuse_option(message: String) -> ! {
    eprintln!("error: {message}; {CHECKER_OPTIONS}");
    std::process::exit(64)
}

impl Options {
    pub fn from_args() -> Self {
        let mut options = Options::default();
        let mut args = std::env::args().skip(1);
        while let Some(arg) = args.next() {
            match arg.as_str() {
                "--max-states" => {
                    let value = args.next().unwrap_or_default();
                    options.max_states = value
                        .replace('_', "")
                        .parse().ok().filter(|&n| n > 0)
                        .unwrap_or_else(|| refuse_option(format!("--max-states needs a positive integer, got `{value}`")))
                }
                "--no-liveness" => options.check_liveness = false,
                "--no-symmetry" => options.symmetry = false,
                "--allow-slow-storage" => options.allow_slow_storage = true,
                "--fine" => FINE.store(true, std::sync::atomic::Ordering::Relaxed),
                "--trace" => {
                    let value = args.next().unwrap_or_default();
                    let path = PathBuf::from(&value);
                    if value.is_empty() || !path.is_file() {
                        refuse_option(format!("--trace needs the path of an observed trace file, got `{value}`"));
                    }
                    options.trace = Some(path);
                }
                other => refuse_option(format!("unknown checker option `{other}`")),
            }
        }
        options
    }
}

/// A word-at-a-time bucket selector for generated, integer-heavy model
/// states. Even a deliberately constant Hash implementation is safe here
/// because every candidate must also pass model equality.
struct StateHash(u64);

impl Default for StateHash {
    fn default() -> Self { Self(1) }
}

impl Hasher for StateHash {
    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (words, tail) = bytes.as_chunks::<8>();
        for word in words {
            self.write_u64(u64::from_ne_bytes(*word));
        }
        if !tail.is_empty() {
            let mut word = [0u8; 8];
            word[..tail.len()].copy_from_slice(tail);
            self.write_u64(u64::from_ne_bytes(word));
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        // Spread the last field into both the bucket and the skip mask.
        let mixed = (self.0 ^ (self.0 >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^ (mixed >> 32)
    }
}

/// The hasher behind `Model::process_key`.
pub fn key_hasher() -> impl Hasher {
    StateHash(1)
}

#[inline]
fn fingerprint<S: Hash>(s: &S) -> u64 {
    let mut hasher = StateHash(1);
    s.hash(&mut hasher);
    hasher.finish()
}

/// A second, differently seeded fingerprint of the same state. Stored beside the first in
/// every discovery record, it lets `find` rule out almost every visited-state candidate
/// before exact equality materializes one of them. Anything whose first fingerprint already
/// collides keeps today's behavior: both fingerprints collide too, so the chain falls back
/// to materialization, and the equality contract never changes.
#[inline]
fn fingerprint2<S: Hash>(s: &S) -> u64 {
    let mut hasher = StateHash(0x9e37_79b9_7f4a_7c15);
    s.hash(&mut hasher);
    hasher.finish()
}

/// Both fingerprints in one traversal of the state.
#[inline]
fn fingerprint_pair<S: Hash>(s: &S) -> (u64, u64) {
    (fingerprint(s), fingerprint2(s))
}

/// A transition in the explored graph. `sender` is set when the step received a message from a
/// pairwise-FIFO mailbox: receiving from a given sender is an action under strong fairness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Edge {
    to: usize,
    pid: u16,
    sender: u16,
    spurious: bool,
}

impl Edge {
    fn strong_action(self) -> Option<(u16, u16)> {
        (!self.spurious && self.sender != NO_SENDER).then_some((self.pid, self.sender))
    }
}

const NO_SENDER: u16 = u16::MAX;

/// Marks a step of a strongly fair process that received nothing: under strong fairness the whole
/// process is one action, tracked like a receive from one more sender.
const STRONG_PROCESS: u16 = u16::MAX - 1;

const ROOT: usize = usize::MAX;

struct Liveness {
    edges: Graph,
    p: Vec<Flags>,
    q: Vec<Flags>,
    persistent: Vec<Flags>,
    // A fair behavior can stutter forever only at states with no
    // fairness obligation. Record the goal at each such state
    // even if all of the corresponding edge pages are later spilled.
    goals_at_rest: Vec<bool>,
    cuts: GoalCuts,
    persistent_at_rest: Vec<bool>,
    fair: u64,
}

type Component = (Vec<usize>, HashSet<usize>);

thread_local! {
    static PANIC_MESSAGE: RefCell<Option<String>> = const { RefCell::new(None) };
}

fn silence_panics() {
    std::panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        let message = payload
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "panic".to_string());
        PANIC_MESSAGE.with(|m| *m.borrow_mut() = Some(message));
    }));
}

/// Whether a panic is Rust's report of an arithmetic overflow, which a release build would wrap.
pub(crate) fn is_overflow(message: &str) -> bool {
    let operator = message.starts_with("attempt to ") && message.ends_with(" with overflow");
    let fetch = message.starts_with("fetch ") && message.ends_with("= overflowed");
    operator || fetch
}

#[derive(Debug)]
pub(crate) enum Verdict {
    Pass,
    /// Every state the `constraint`s allow passed, and some state broke one.
    PassWithin,
    /// Nothing failed, and something the model asks for was never put to the test.
    Vacuous,
    Fail,
    Incomplete,
    StepLimit,
    Storage,
    NotRobust,
    SlowStorage,
}

/// One successor of a step: the state, the sender it received from, and whether a `cas_weak`
/// failed spuriously on the way.
pub(crate) struct Successor<S> {
    pub(crate) state: S,
    sender: u16,
    spurious: bool,
}

pub fn check<M: Model>(name: &str, options: Options) {
    silence_panics();
    let started = Instant::now();
    let (verdict, why) = match &options.trace {
        Some(path) => crate::trace::replay_trace::<M>(name, path, &options),
        None => {
            let unavailable = |error: io::Error| {
                println!("State storage unavailable: {error}");
                Verdict::Storage
            };
            let (verdict, found, states) = match History::new() {
                Err(error) => (unavailable(error), Found::default(), 0),
                Ok(history) => {
                    let mut explorer = Explorer::<M>::new(name, &options, history);
                    let verdict = explorer.run(&options).unwrap_or_else(unavailable);
                    (verdict, explorer.found.take(), explorer.history.len())
                }
            };
            leave(&answers::<M>(&verdict, found, states, &options));
            (verdict, None)
        }
    };
    let seconds = started.elapsed().as_secs_f64();
    let (word, code, next) = match verdict {
        Verdict::Pass => ("PASS", 0, "Every reachable state within the model’s bounds passed."),
        Verdict::PassWithin => (
            "PASS",
            0,
            "Every state the model's `constraint`s allow passed. What the program does past a state that breaks one is unchecked.",
        ),
        Verdict::Vacuous => (
            "VACUOUS, nothing failed because something above was never tested",
            2,
            "No verdict. Change the `model { .. }` values so the property's left side is reached or a process runs, or remove what cannot happen.",
        ),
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
        Verdict::StepLimit => (
            "INCOMPLETE, local step limit reached",
            2,
            "No verdict. Check for a long local loop or reduce the work between interleaving points.",
        ),
        Verdict::SlowStorage => (
            "INCOMPLETE, spilled-state reads would exceed a minute",
            2,
            "No verdict. The state file holds more spilled records than the checker will re-read by default. Raise DANGER_STATE_MEMORY_MB, shrink the model's bounds, or pass --allow-slow-storage.",
        ),
        Verdict::Storage => (
            "INCOMPLETE, state storage unavailable",
            2,
            "No verdict. Check free space or set DANGER_STATE_DIR to a larger scratch volume. DANGER_STATE_MEMORY_MB controls the in-memory index.",
        ),
        Verdict::NotRobust => (
            "REFUSED, the program may have behaviors that are not sequentially consistent",
            3,
            "The checker explores sequentially consistent runs only, so it gives no verdict on a program whose weak accesses race.",
        ),
    };
    say!("\nRESULT: {word} ({seconds:.2}s)");
    if let Some(why) = why {
        say!("  {why}");
    } else {
        say!("  {next}");
    }
    std::process::exit(code)
}

/// Hands the answers to the `danger` process that asked for them.
fn leave(answers: &Answers) {
    let Some(path) = std::env::var_os(ANSWERS) else { return };
    if let Err(error) = std::fs::write(&path, answers.encode()) {
        eprintln!("error: cannot write the answers to {}: {error}", PathBuf::from(path).display());
        std::process::exit(70);
    }
}

/// Every claim of the model with what the search says of it.
fn answers<M: Model>(verdict: &Verdict, found: Found, states: usize, options: &Options) -> Answers {
    let mut named: Vec<(Kind, String)> = M::invariants().into_iter().map(|i| (Kind::Invariant, i.name)).collect();
    named.extend(M::refinements().iter().map(|r| (r.claim(), r.name().to_owned())));
    let mut properties: Vec<String> = M::properties().into_iter().map(|p| p.name).collect();
    properties.extend(M::persistence().into_iter().map(|p| p.name));
    settle(named, &properties, M::mir_decides(), verdict, found, states, options)
}

fn settle(
    mut named: Vec<(Kind, String)>, properties: &[String], mir_decides: bool, verdict: &Verdict, mut found: Found, states: usize,
    options: &Options,
) -> Answers {
    let (stopped, resume) = match verdict {
        Verdict::Fail => {
            let broken = found.broken.first().map_or("a failure", |c| c.id.as_str());
            (
                format!("the search stopped at the run that breaks `{broken}`, before it saw every state"),
                format!("fix `{broken}`, then check again"),
            )
        }
        Verdict::Incomplete => (
            format!("the search stopped after {states} states, the bound that --max-states sets"),
            format!("check again with --max-states {}", states.saturating_mul(4)),
        ),
        Verdict::StepLimit => (
            format!("a process took over {STEP_FUEL} local steps without reaching another operation on shared state"),
            "shorten or bound the local loop at the line the search names above".to_owned(),
        ),
        Verdict::SlowStorage => (
            format!("the search stopped after {states} states, where reading older ones back from disk would take over a minute"),
            "lower the values in the `model { .. }` block, or check again with --allow-slow-storage".to_owned(),
        ),
        Verdict::Storage => (
            "the search ran out of room for its states".to_owned(),
            "set DANGER_STATE_DIR to a directory on a volume with free space, and check again".to_owned(),
        ),
        Verdict::Vacuous if !found.finished => (
            "the model has no processes, so only its initial state was seen".to_owned(),
            "give a param in the `model { .. }` block a value at which a process runs".to_owned(),
        ),
        _ => ("the search ended without an answer".to_owned(), String::new()),
    };
    let scope = if found.cut > 0 { Scope::Constrained } else { Scope::Model };
    let race = found.race.take();
    let families: BTreeSet<String> = properties.iter().map(|name| family(name).to_owned()).collect();
    named.extend(families.into_iter().map(|name| (Kind::LeadsTo, name)));
    named.extend([Kind::Panic, Kind::Overflow, Kind::Deadlock, Kind::Leak].map(|kind| (kind, kind.slug().to_owned())));
    let undecided = |reason: String, next: String| (Answer::Unchecked, reason, next);
    let claims = named.into_iter().map(|(kind, id)| {
        if let Some(at) = found.broken.iter().position(|c| c.id == id) {
            return found.broken.swap_remove(at);
        }
        let (status, reason, next) = if kind == Kind::LeadsTo && !options.check_liveness {
            undecided("--no-liveness left it out".into(), "check again without --no-liveness".into())
        } else if !found.finished {
            undecided(stopped.clone(), resume.clone())
        } else if let Some(race) = &race {
            let next = if mir_decides {
                "check again with --explorer mir, which follows acquire and release accesses"
            } else {
                "give one of the two racing accesses a stronger ordering"
            };
            undecided(format!("the program may have runs that are not sequentially consistent: {race}"), next.into())
        } else if kind != Kind::LeadsTo {
            (Answer::Checked { scope }, format!("it holds in all {states} states"), String::new())
        } else if found.vacuous.contains(&id) {
            undecided(
                "its left side held in no state, so it was never put to the test".into(),
                format!("change the `model {{ .. }}` values so that the left side of `{id}` is reached"),
            )
        } else if found.held.contains(&id) {
            (Answer::Checked { scope }, format!("no fair run among the {states} states breaks it"), String::new())
        } else {
            undecided(stopped.clone(), resume.clone())
        };
        Claim { kind, id, line: None, status, reason, next, accepted: None }
    });
    Answers { claims: claims.collect(), refused: race, states: Some(states as u64), cut: found.cut, stopped: matches!(verdict, Verdict::Incomplete) }
}

fn replay_diverged() -> ! {
    eprintln!(
        "internal error: replaying the trace did not reach the state the search found. A step's outcome must depend \
         only on the state and its `choose` picks, and code that reads a clock, a random number or a thread id breaks that."
    );
    std::process::exit(70)
}

pub(crate) enum StepError {
    Panic { message: String, choices: Vec<usize> },
    StepLimit,
}

pub(crate) enum Step<S> {
    Ran(Successor<S>),
    Stopped(Status),
}

struct Successors<'a, M: Model + 'a> {
    state: &'a M::State,
    pid: usize,
    prefix: Option<Vec<usize>>,
}

impl<'a, M: Model + 'a> Iterator for Successors<'a, M> {
    type Item = Result<Step<M::State>, StepError>;

    fn next(&mut self) -> Option<Self::Item> {
        let mut oracle = Oracle::new(self.prefix.take()?);
        let mut successor = self.state.clone();
        let pid = self.pid;
        Some(match catch_unwind(AssertUnwindSafe(|| M::step(&mut successor, pid, &mut oracle))) {
            Err(payload) if payload.is::<StepLimit>() => Err(StepError::StepLimit),
            Err(_) => {
                let message = PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default();
                Err(StepError::Panic { message, choices: oracle.choices_made().to_vec() })
            }
            Ok(Status::Ran) => {
                let sender = match oracle.received_from {
                    Some(sender) => sender as u16,
                    None if M::is_strong(pid) => STRONG_PROCESS,
                    None => NO_SENDER,
                };
                self.prefix = oracle.next_prefix();
                Ok(Step::Ran(Successor { state: successor, sender, spurious: oracle.spurious }))
            }
            Ok(other) => {
                // This leaf consumed a choice too. Keep its replay ordinal
                // and try the next prefix from the original state.
                self.prefix = oracle.next_prefix();
                Ok(Step::Stopped(other))
            }
        })
    }
}

/// Produce a single successor at a time. Even the first step of a model
/// may branch more ways than can be kept in memory at once.
pub(crate) fn successors<'a, M: Model + 'a>(
    state: &'a M::State, pid: usize,
) -> impl Iterator<Item = Result<Step<M::State>, StepError>> + 'a {
    Successors::<M> { state, pid, prefix: Some(Vec::new()) }
}

// Approximate the space for a full snapshot, including heap-backed data.
// This controls eviction only. It never participates in state equality.
#[derive(Default)]
struct StateSize(usize);

impl Hasher for StateSize {
    fn finish(&self) -> u64 { self.0 as u64 }
    fn write(&mut self, bytes: &[u8]) { self.0 = self.0.saturating_add(bytes.len()); }
}

fn replay_choice<M: Model>(state: &M::State, pid: usize, choice: usize) -> M::State {
    let step = successors::<M>(state, pid).nth(choice);
    // Replay must not report a race on the next real edge.
    crate::hb::take();
    let Some(Ok(Step::Ran(next))) = step else { replay_diverged() };
    next.state
}

struct Explorer<M: Model> {
    name: String,
    processes: usize,
    invariants: Vec<Invariant<M::State>>,
    properties: Vec<LeadsTo<M::State>>,
    refinements: Vec<Box<dyn Refinement<M::State>>>,
    persistence: Vec<Invariant<M::State>>,
    constraints: Vec<Invariant<M::State>>,
    history: History,
    /// Consecutive snapshots ending at history.len(). The log, rather
    /// than the cache, determines which states must still be expanded.
    recent: VecDeque<Rc<M::State>>,
    cached_end: usize,
    keep: usize,
    packed: Option<packed::Cache<M::State>>,
    tried_packing: bool,
    liveness: Option<Liveness>,
    /// States that break a constraint: kept, never expanded, and never a stopping point.
    outside: HashSet<usize>,
    /// The first race on a weak access: its description, the state, and the process that stepped.
    race: Option<(String, usize, usize)>,
    symmetry: Symmetry,
    found: RefCell<Found>,
}

/// A last step to show after the path to a state: the process, the state it reached, and which of
/// the process's choices it took.
type LastStep = (usize, usize, usize);

/// A run from the initial state as each step's process and choice, and the name in it of each
/// process of the kept state it ends in.
type RealRun = (Vec<(usize, usize)>, Vec<usize>);

/// Whether a relabeled trace shows the failure, given its last two states.
type Shows<'a, S> = &'a dyn Fn(&S, &S) -> bool;

impl<M: Model> Explorer<M> {
    fn new(name: &str, options: &Options, history: History) -> Self {
        let processes = M::processes(&M::init());
        assert!(processes <= 64, "the prototype checker supports at most 64 processes");
        let properties = if options.check_liveness { M::properties() } else { Vec::new() };
        let persistence = if options.check_liveness { M::persistence() } else { Vec::new() };
        let checks_liveness = !properties.is_empty() || !persistence.is_empty();
        SPLITS_LOCKS.store(checks_liveness, std::sync::atomic::Ordering::Relaxed);
        let liveness = checks_liveness.then(|| Liveness {
            edges: Graph::default(),
            p: vec![Flags::default(); properties.len()],
            q: vec![Flags::default(); properties.len()],
            persistent: vec![Flags::default(); persistence.len()],
            goals_at_rest: vec![true; properties.len()],
            cuts: GoalCuts::new(properties.len()),
            persistent_at_rest: vec![true; persistence.len()],
            fair: (0..processes).filter(|&p| M::is_fair(p)).fold(0, |mask, p| mask | 1 << p),
        });
        Explorer {
            name: name.to_string(),
            processes,
            invariants: M::invariants(),
            properties,
            refinements: M::refinements(),
            persistence,
            constraints: M::constraints(),
            history,
            recent: VecDeque::new(),
            cached_end: 0,
            keep: 65_536,
            packed: None,
            tried_packing: false,
            liveness,
            outside: HashSet::new(),
            race: None,
            symmetry: if options.symmetry && !checks_liveness { Symmetry::of::<M>() } else { Symmetry::none() },
            found: RefCell::default(),
        }
    }

    /// Records the claim that the lines just printed show to be broken.
    fn broke(&self, kind: Kind, id: &str, line: Option<u32>, reason: String) {
        self.found.borrow_mut().broke(kind, id, line, reason);
    }

    fn admit(&mut self, hash: u64, hash2: u64, parent: usize, pid: usize, choice: usize) -> io::Result<usize> {
        self.history.push(hash, hash2, parent, pid, choice)
    }

    /// Records what the liveness properties say about the state just admitted.
    fn record_properties(&mut self, state: &M::State) -> Result<(), Unanswered> {
        let Some(live) = &mut self.liveness else { return Ok(()) };
        for (k, property) in self.properties.iter().enumerate() {
            live.p[k].push(ask("property", &property.name, || (property.p)(state))?);
            live.q[k].push(ask("property", &property.name, || (property.q)(state))?);
        }
        for (k, property) in self.persistence.iter().enumerate() {
            live.persistent[k].push(ask("property", &property.name, || (property.holds)(state))?);
        }
        Ok(())
    }

    fn unanswered(&self, why: &Unanswered, at: usize, last: Option<LastStep>) -> io::Result<Verdict> {
        why.print();
        self.print_shown(at, last, &|a, b| {
            let on_state = self.invariants.iter().filter(|i| i.name == why.name && why.kind == "invariant")
                .any(|i| ask("", "", || (i.holds)(b)).is_err());
            on_state || !["invariant", "transition", "refinement"].contains(&why.kind)
                || self.refinements.iter().filter(|r| r.name() == why.name).any(|r| ask("", "", || r.check_step(a, b)).is_err())
        })?;
        let kind = if is_overflow(&why.message) { Kind::Overflow } else { Kind::Panic };
        self.broke(kind, kind.slug(), None, format!("{} `{}` panicked instead of being true or false: {}", why.kind, why.name, why.message));
        Ok(Verdict::Fail)
    }

    fn remember(&mut self, state: M::State, cursor: usize) -> io::Result<()> {
        // Sample as queues and model-owned vectors grow. At least the
        // previous successor remains available for a linear chain.
        if self.recent.is_empty() || self.history.len().is_multiple_of(1024) {
            let mut size = StateSize::default();
            state.hash(&mut size);
            let estimate = size.0.saturating_mul(2).saturating_add(size_of::<M::State>() + 64);
            self.keep = self.keep.min((self.history.snapshot_bytes() / estimate).max(1));
        }
        while self.recent.len() >= if self.packed.is_some() { (self.keep / 8).max(1) } else { self.keep } {
            let id = self.cached_end - self.recent.len();
            let evicted = self.recent.pop_front().unwrap();
            // No extra indexing on narrow searches. Start packing when
            // a pending BFS node would have to be replayed to expand it.
            if !self.tried_packing && id >= cursor {
                self.tried_packing = true;
                self.packed = M::snapshots().map(|codec| {
                    packed::Cache::new(codec, self.history.snapshot_bytes() / 8 * 7, id)
                });
            }
            if let Some(cache) = &mut self.packed {
                cache.save_pending(cursor, &mut self.history);
                if cache.push(id, &evicted).is_none() {
                    // Too many distinct values or a change in shape.
                    // The complete discovery log remains authoritative.
                    self.packed = None;
                    self.history.discard_rows();
                }
            }
        }
        self.recent.try_reserve(1).map_err(io::Error::other)?;
        self.recent.push_back(Rc::new(state));
        self.cached_end = self.history.len();
        Ok(())
    }

    fn canonical(&self, state: M::State) -> (M::State, Vec<usize>) {
        if self.symmetry.is_none() { (state, Vec::new()) } else { self.symmetry.canonical::<M>(state) }
    }

    /// The first invariant that is false in the state or in one that relabels it.
    fn broken_invariant(&self, state: &M::State) -> Result<Option<&Invariant<M::State>>, Unanswered> {
        if self.symmetry.is_none() {
            return first_broken("invariant", &self.invariants, state);
        }
        for invariant in &self.invariants {
            let holds = |s: &M::State| ask("invariant", &invariant.name, || (invariant.holds)(s));
            if !M::tells_apart(&invariant.name) {
                if !holds(state)? {
                    return Ok(Some(invariant));
                }
                continue;
            }
            let answer = self.symmetry.relabelings::<M, _>(&[state], |to| {
                let answer = if symmetry::is_identity(to) { holds(state) } else { holds(&M::permute(state, to)) };
                (!matches!(answer, Ok(true))).then_some(answer)
            });
            match answer {
                Some(Err(why)) => return Err(why),
                Some(Ok(_)) => return Ok(Some(invariant)),
                None => {}
            }
        }
        Ok(None)
    }

    /// What a refinement or `transition` says about a step, in each way to relabel it.
    fn refined(&self, refinement: &dyn Refinement<M::State>, from: &M::State, to_state: &M::State) -> Result<Result<(), String>, Unanswered> {
        let check = |a: &M::State, b: &M::State| ask(refinement.noun(), refinement.name(), || refinement.check_step(a, b));
        if self.symmetry.is_none() || !M::tells_apart(refinement.name()) {
            return check(from, to_state);
        }
        let answer = self.symmetry.relabelings::<M, _>(&[from, to_state], |to| {
            let answer = check(&M::permute(from, to), &M::permute(to_state, to));
            (!matches!(answer, Ok(Ok(())))).then_some(answer)
        });
        answer.unwrap_or(Ok(Ok(())))
    }

    fn state(&self, id: usize) -> io::Result<Rc<M::State>> {
        let first = self.cached_end - self.recent.len();
        if (first..self.cached_end).contains(&id) {
            return Ok(Rc::clone(&self.recent[id - first]));
        }
        if let Some(snapshot) = self.packed.as_ref().and_then(|cache| cache.get(id, &self.history)) {
            return Ok(Rc::new(snapshot));
        }
        // A hash hit on an evicted state is *not* evidence of equality.
        // Reconstruct the state without consulting the visited table, so
        // this still works when every single hash is identical.
        let mut path = Vec::new();
        let mut at = id;
        while at != 0 {
            let record = self.history.record(at)?;
            path.try_reserve(1).map_err(io::Error::other)?;
            path.push((record.pid, record.choice));
            at = record.parent;
        }
        let mut state = M::init();
        for (pid, choice) in path.into_iter().rev() {
            if choice == 0 {
                // No previous alternatives to enumerate. The intermediate
                // state is private to this replay, so step it in place.
                let ran = catch_unwind(AssertUnwindSafe(|| M::step(&mut state, pid as usize, &mut Oracle::new(Vec::new()))));
                crate::hb::take();
                if !matches!(ran, Ok(Status::Ran)) { replay_diverged() }
            } else {
                state = replay_choice::<M>(&state, pid as usize, choice);
            }
            state = self.canonical(state).0;
        }
        if fingerprint(&state) != self.history.record(id)?.hash { replay_diverged() }
        Ok(Rc::new(state))
    }

    fn run(&mut self, options: &Options) -> io::Result<Verdict> {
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
        say!("danger check {}  ·  {}", self.name, summary.join("  ·  "));
        if self.liveness.is_some() {
            let strong: Vec<String> = (0..self.processes).filter(|&p| M::is_strong(p)).map(M::process_name).collect();
            if !fair.is_empty() {
                say!("Assuming weak fairness for {}", fair.join(", "));
            }
            if !strong.is_empty() {
                say!("Assuming strong fairness for {}", strong.join(", "));
            }
        }
        for group in &self.symmetry.groups {
            say!(
                "{} {} {} are interchangeable: states that differ only in which is which count once (--no-symmetry explores them all)",
                M::process_name(group.start),
                if group.len() == 2 { "and" } else { "to" },
                M::process_name(group.end - 1)
            );
        }
        evidence();
        let init = M::init();
        let (init_fp, init_fp2) = fingerprint_pair(&init);
        self.admit(init_fp, init_fp2, ROOT, 0, 0)?;
        if let Err(why) = self.record_properties(&init) {
            return self.unanswered(&why, 0, None);
        }
        match first_broken("invariant", &self.invariants, &init) {
            Ok(None) => {}
            Ok(Some(broken)) => {
                say!("\nINVARIANT VIOLATED: `{}` fails in the initial state", broken.name);
                say!("  It is false before any process moves: check the initial values of the shared and aux state it reads.");
                self.print_trace(0, None)?;
                self.broke(Kind::Invariant, &broken.name, None, "it is false before any process moves".into());
                return Ok(Verdict::Fail);
            }
            Err(why) => return self.unanswered(&why, 0, None),
        }
        for refinement in &self.refinements {
            let checked = match ask(refinement.noun(), refinement.name(), || refinement.check_init(&init)) {
                Ok(checked) => checked,
                Err(why) => return self.unanswered(&why, 0, None),
            };
            if let Err(why) = checked {
                say!("\n{} VIOLATED: `{}`: {why}", refinement.kind(), refinement.name());
                say!("  The mapping fails before any process moves.");
                self.print_trace(0, None)?;
                self.broke(refinement.claim(), refinement.name(), None, why);
                return Ok(Verdict::Fail);
            }
        }

        self.remember(init, 0)?;
        let mut cursor = 0;
        let mut transitions: u64 = 0;
        let mut cut = 0;
        let show_progress = std::env::var_os("DANGER_CHECK_PROGRESS").is_some();
        while cursor < self.history.len() {
            let current = cursor;
            cursor += 1;
            let state_rc = self.state(current)?;
            let state: &M::State = &state_rc;
            let within = match first_broken("constraint", &self.constraints, state) {
                Ok(broken) => broken.is_none(),
                Err(why) => return self.unanswered(&why, current, None),
            };
            if current != 0 && !within {
                cut += 1;
                if let Some(live) = &mut self.liveness {
                    self.outside.insert(current);
                    live.edges.finish(current, &mut self.history)?;
                }
                continue;
            }
            if let Some(live) = &mut self.liveness {
                live.cuts.begin_row(current, &live.q);
            }
            let mut enabled = 0u64;
            let mut waiting_on_lock = Vec::new();
            for pid in 0..self.processes {
                for (choice, stepped) in successors::<M>(state, pid).enumerate() {
                    if let Some(race) = crate::hb::take() {
                        self.race.get_or_insert((race, current, pid));
                    }
                    let Successor { state: next, sender, spurious } = match stepped {
                        Ok(Step::Ran(next)) => next,
                        Ok(Step::Stopped(status)) => {
                            if status == Status::BlockedOnLock && waiting_on_lock.last() != Some(&pid) {
                                waiting_on_lock.push(pid);
                            }
                            continue;
                        }
                        Err(StepError::StepLimit) => {
                            say!("stopped after {} states, {} at {} exceeded {STEP_FUEL} local transitions in one step",
                                self.history.len(), M::process_name(pid), M::location(state, pid));
                            return Ok(Verdict::StepLimit);
                        }
                        Err(StepError::Panic { message, choices }) => {
                            let overflow = is_overflow(&message);
                            let kind = if overflow { "OVERFLOW" } else { "ASSERTION FAILED" };
                            let who = self.shown_name(current, None, pid, &|_, _| true)?;
                            say!("\n{kind} in {who} at {}:\n  {message}", M::location(state, pid));
                            if overflow {
                                say!("  An integer went out of its type's range. A `danger build --release` binary would wrap it silently.");
                            } else {
                                say!("  A step panicked: for example a failed assert!, an unwrap of None, an index out of range, a message no arm handles, or a broken contract.");
                            }
                            if !choices.is_empty() {
                                say!("  (nondeterministic choices in the failing step: {choices:?})");
                            }
                            self.print_trace(current, None)?;
                            say!("  then {who} panics in its next step, from {}", M::location(state, pid));
                            let kind = if overflow { Kind::Overflow } else { Kind::Panic };
                            self.broke(kind, kind.slug(), line_of(&M::location(state, pid)), format!("{who}: {message}"));
                            return Ok(Verdict::Fail);
                        }
                    };
                    enabled |= 1 << pid;
                    transitions += 1;
                    let raw = (!self.symmetry.is_none() && !self.refinements.is_empty()).then(|| next.clone());
                    let next = self.canonical(next).0;
                    let (fp, fp2) = fingerprint_pair(&next);
                    let known = self.history.find(fp, fp2, |id| {
                        if let Some(same) = self.packed.as_ref().and_then(|cache| cache.matches(id, &next, &self.history)) {
                            return Ok(same);
                        }
                        Ok(*self.state(id)? == next)
                    })?;
                    let target = match known {
                        Some(id) => id,
                        None => {
                            // Re-visiting the last admitted state is still allowed at the limit.
                            if self.history.len() >= options.max_states {
                                say!("stopped after {} states, the bound that --max-states sets", self.history.len());
                                return Ok(Verdict::Incomplete);
                            }
                            let id = self.admit(fp, fp2, current, pid, choice)?;
                            if let Err(why) = self.record_properties(&next) {
                                return self.unanswered(&why, id, None);
                            }
                            let broken = match self.broken_invariant(&next) {
                                Ok(broken) => broken,
                                Err(why) => return self.unanswered(&why, id, None),
                            };
                            if let Some(broken) = broken {
                                say!("\nINVARIANT VIOLATED: `{}`", broken.name);
                                say!("  It holds in every state before the last one of this trace, and is false in that one.");
                                say!("explored {} states and {transitions} transitions before the violation", self.history.len());
                                self.print_shown(id, None, &|_, s| !matches!(ask("", "", || (broken.holds)(s)), Ok(true)))?;
                                say!("  `{}` is false here.", broken.name);
                                self.broke(Kind::Invariant, &broken.name, None, "a run reaches a state in which it is false".into());
                                return Ok(Verdict::Fail);
                            }
                            if self.history.len().is_multiple_of(1_000_000) {
                                if show_progress {
                                    eprint!("\r\x1b[2K  Checking {}  •  {} states", self.name, self.history.len());
                                } else {
                                    println!("  {} states, {} in the frontier", self.history.len(), self.history.len() - cursor);
                                }
                            }
                            id
                        }
                    };
                    for refinement in &self.refinements {
                        let checked = match self.refined(&**refinement, state, raw.as_ref().unwrap_or(&next)) {
                            Ok(checked) => checked,
                            Err(why) => return self.unanswered(&why, current, Some((pid, target, choice))),
                        };
                        if let Err(why) = checked {
                            let rejects = |a: &M::State, b: &M::State| !matches!(ask("", "", || refinement.check_step(a, b)), Ok(Ok(())));
                            let last = Some((pid, target, choice));
                            say!(
                                "\n{} VIOLATED: `{}`: {why}\n  (in the step {} takes from {})",
                                refinement.kind(),
                                refinement.name(),
                                self.shown_name(current, last, pid, &rejects)?,
                                M::location(state, pid)
                            );
                            self.print_shown(current, last, &rejects)?;
                            say!("  The last step is the one `{}` rejects.", refinement.name());
                            self.broke(refinement.claim(), refinement.name(), line_of(&M::location(state, pid)), why);
                            return Ok(Verdict::Fail);
                        }
                    }
                    if known.is_none() {
                        self.remember(next, cursor)?;
                        if !options.allow_slow_storage
                            && self.history.spilled_records() >= options.slow_storage_records
                        {
                            let mibs = std::env::var_os("DANGER_STATE_MEMORY_MB")
                                .and_then(|v| v.to_str().and_then(|s| s.parse::<u64>().ok()))
                                .unwrap_or(256);
                            say!(
                                "stopped after {} states, {} of them spilled to the state file",
                                self.history.len(),
                                self.history.spilled_records()
                            );
                            say!(
                                "  Re-reading older states from the state file now dominates the run: each\n  new state costs about 19\u{b5}s of disk reading, so finishing would take more than a\n  minute. Raise DANGER_STATE_MEMORY_MB (currently {mibs} MiB) so the visited set stays\n  in memory, shrink the model's bounds, or pass --allow-slow-storage to keep going."
                            );
                            return Ok(Verdict::SlowStorage);
                        }
                    }
                    if let Some(live) = &mut self.liveness {
                        let edge = Edge { to: target, pid: pid as u16, sender, spurious };
                        live.cuts.observe(current, edge, &live.q);
                        live.edges.push(edge)?;
                    }
                }
            }
            if let Some(live) = &mut self.liveness {
                if enabled & live.fair == 0 && live.edges.no_strong_action() {
                    for (goal, all) in live.q.iter().zip(&mut live.goals_at_rest) {
                        *all &= goal.get(current);
                    }
                    for (goal, all) in live.persistent.iter().zip(&mut live.persistent_at_rest) {
                        *all &= goal.get(current);
                    }
                }
                live.edges.finish(current, &mut self.history)?;
            }
            if enabled == 0 {
                let unfinished: Vec<usize> =
                    (0..self.processes).filter(|&pid| !M::is_daemon(pid) && !M::is_done(state, pid)).collect();
                if !waiting_on_lock.is_empty() || !unfinished.is_empty() {
                    say!("\nDEADLOCK: no process can take a step");
                    for pid in waiting_on_lock.iter().chain(unfinished.iter().filter(|p| !waiting_on_lock.contains(p))) {
                        say!("  {} is stuck at {}", self.shown_name(current, None, *pid, &|_, _| true)?, M::location(state, *pid));
                    }
                    say!("  Each one waits on a lock, a `receive` or a `load .. until` that no process left can satisfy.");
                    say!("  A process that should be allowed to wait forever, such as a server, is declared `daemon`.");
                    self.print_trace(current, None)?;
                    let stuck = waiting_on_lock.iter().chain(&unfinished).next().and_then(|&pid| line_of(&M::location(state, pid)));
                    self.broke(Kind::Deadlock, Kind::Deadlock.slug(), stuck, "a run reaches a state in which no process can move".into());
                    return Ok(Verdict::Fail);
                }
                if let Some(why) = M::leaked(state) {
                    say!("\nLEAK: {why}");
                    say!("  Every process has stopped, and a linear message was never received: a message must be consumed exactly once.");
                    self.print_trace(current, None)?;
                    self.broke(Kind::Leak, Kind::Leak.slug(), None, why);
                    return Ok(Verdict::Fail);
                }
            }
        }
        say!(
            "explored {} distinct states, {transitions} transitions: no invariant, assertion, deadlock or refinement violation",
            self.history.len()
        );
        if cut > 0 {
            say!("{cut} of these states broke a `constraint`: each was checked, and the search did not go past it");
        }
        {
            let mut found = self.found.borrow_mut();
            found.finished = self.processes > 0;
            found.cut = cut as u64;
            found.race = self.race.as_ref().map(|(race, _, _)| race.clone());
        }
        if let Some((race, at, pid)) = self.race.take() {
            say!("\nNOT ROBUST: {race}");
            say!("  No violation is reachable under sequential consistency, but a pass needs every race to be between two seqcst accesses.");
            say!("  Use a stronger ordering on one of the two accesses, or mark the location #[model(havoc)].");
            if M::mir_decides() {
                say!("  This model orders its weak accesses with acquire and release only, which `--explorer mir` can explore: add it to get a verdict.");
            }
            self.print_trace(at, None)?;
            say!("  then {} makes the racing access in its next step", M::process_name(pid));
            return Ok(Verdict::NotRobust);
        }
        if M::weak_orderings() && self.liveness.is_some() {
            say!("robust: every race in every explored execution is between two seqcst accesses");
            say!("assuming every write eventually becomes visible to every thread (needed for liveness under weak orderings)");
        }
        if let Some(live) = &mut self.liveness {
            live.edges.seal();
        }
        let mut verdict = if cut > 0 { Verdict::PassWithin } else { Verdict::Pass };
        let untested = self.untested();
        for what in &untested {
            say!("VACUOUS: {what}");
        }
        if !untested.is_empty() {
            verdict = Verdict::Vacuous;
        }
        for k in 0..self.properties.len() + self.persistence.len() {
            evidence();
            let (name, held) = match k.checked_sub(self.properties.len()) {
                None => (&self.properties[k].name, self.check_leads_to(k)?),
                Some(k) => (&self.persistence[k].name, self.check_eventually_always(k)?),
            };
            if held {
                self.found.borrow_mut().held.insert(family(name).to_owned());
            } else {
                self.broke(Kind::LeadsTo, family(name), None, "a fair run never reaches what it promises".into());
                verdict = Verdict::Fail;
            }
        }
        Ok(verdict)
    }

    /// What a pass would say nothing about: a model without processes, and each `leads_to` whose
    /// left side held in no explored state. The members of a `for p in ..` family count together.
    fn untested(&self) -> Vec<String> {
        let mut untested = Vec::new();
        if self.processes == 0 {
            untested.push("the model has no processes, so only its initial state was checked".to_string());
        }
        let Some(live) = &self.liveness else { return untested };
        let family = |k: usize| family(&self.properties[k].name);
        for k in 0..self.properties.len() {
            let first = (0..k).all(|j| family(j) != family(k));
            if first && (k..self.properties.len()).all(|j| family(j) != family(k) || !live.p[j].any()) {
                self.found.borrow_mut().vacuous.insert(family(k).to_owned());
                untested.push(format!("`{}` was never triggered: its left side is false in every explored state", family(k)));
            }
        }
        untested
    }

    fn step_to(&self, state: &M::State, from: usize, pid: usize, target: usize) -> io::Result<M::State> {
        let node = self.history.record(target)?;
        if node.parent == from && node.pid as usize == pid {
            return Ok(replay_choice::<M>(state, pid, node.choice));
        }
        // A liveness loop or a rejected refinement may take a non-tree
        // edge. Select by exact state, including under hash collisions.
        let wanted = self.state(target)?;
        for successor in successors::<M>(state, pid) {
            crate::hb::take();
            if let Ok(Step::Ran(next)) = successor {
                if next.state == *wanted { return Ok(next.state); }
            }
        }
        replay_diverged()
    }

    fn path_from_root(&self, mut at: usize) -> io::Result<Vec<(usize, usize)>> {
        let mut steps = Vec::new();
        while at != 0 {
            let node = self.history.record(at)?;
            steps.try_reserve(1).map_err(io::Error::other)?;
            steps.push((node.pid as usize, at));
            at = node.parent;
        }
        steps.reverse();
        Ok(steps)
    }

    fn print_trace(&self, at: usize, last: Option<LastStep>) -> io::Result<()> {
        self.print_shown(at, last, &|_, _| true)
    }

    fn print_shown(&self, at: usize, last: Option<LastStep>, shows: Shows<M::State>) -> io::Result<()> {
        if self.symmetry.is_none() {
            let mut steps = self.path_from_root(at)?;
            steps.extend(last.map(|(pid, target, _)| (pid, target)));
            return self.print_behavior(&steps, None);
        }
        let (moves, _) = self.relabeled(at, last, shows)?;
        let mut moves = moves.into_iter();
        let count = moves.len();
        self.print_steps(count, None, |state, _| {
            let (pid, choice) = moves.next().unwrap_or_else(|| replay_diverged());
            Ok((pid, replay_choice::<M>(state, pid, choice)))
        })
    }

    /// The name, in the trace `print_shown` prints, of a process of the last explored state.
    fn shown_name(&self, at: usize, last: Option<LastStep>, pid: usize, shows: Shows<M::State>) -> io::Result<String> {
        if self.symmetry.is_none() {
            return Ok(M::process_name(pid));
        }
        let (moves, labels) = self.relabeled(at, last, shows)?;
        let who = if last.is_some() { moves.last().map_or(pid, |&(pid, _)| pid) } else { labels[pid] };
        Ok(M::process_name(who))
    }

    /// The path to a state as one real run: each step's process and choice, relabeled so that its
    /// last two states show the failure, and what each process of the kept state is called in it.
    /// Kept states are representatives, so a process changes its place in them from step to step.
    fn relabeled(&self, at: usize, last: Option<LastStep>, shows: Shows<M::State>) -> io::Result<RealRun> {
        let mut path = Vec::new();
        let mut id = at;
        while id != 0 {
            let record = self.history.record(id)?;
            path.push((record.pid as usize, record.choice));
            id = record.parent;
        }
        path.reverse();
        path.extend(last.map(|(pid, _, choice)| (pid, choice)));

        let mut labels: Vec<usize> = (0..self.processes).collect();
        let mut kept = M::init();
        let mut real = M::init();
        let mut before = real.clone();
        let mut moves = Vec::new();
        for (pid, choice) in path {
            moves.push((labels[pid], choice));
            before = real.clone();
            real = replay_choice::<M>(&real, labels[pid], choice);
            let (next, to) = self.canonical(replay_choice::<M>(&kept, pid, choice));
            let mut moved = labels.clone();
            for (old, &new) in to.iter().enumerate() {
                moved[new] = labels[old];
            }
            labels = moved;
            kept = next;
            if M::permute(&kept, &labels) != real {
                replay_diverged();
            }
        }
        let chosen = self.symmetry.relabelings::<M, _>(&[&before, &real], |to| {
            shows(&M::permute(&before, to), &M::permute(&real, to)).then(|| to.to_vec())
        });
        let Some(to) = chosen else { replay_diverged() };
        for (pid, _) in &mut moves {
            *pid = to[*pid];
        }
        for label in &mut labels {
            *label = to[*label];
        }
        Ok((moves, labels))
    }

    fn print_behavior(&self, steps: &[(usize, usize)], loop_from: Option<usize>) -> io::Result<()> {
        let mut from = 0;
        self.print_steps(steps.len(), loop_from, |state, number| {
            let (pid, target) = steps[number];
            let next = self.step_to(state, from, pid, target)?;
            from = target;
            Ok((pid, next))
        })
    }

    fn print_steps(
        &self, count: usize, loop_from: Option<usize>,
        mut take: impl FnMut(&M::State, usize) -> io::Result<(usize, M::State)>,
    ) -> io::Result<()> {
        let mut state = M::init();
        let mut previous = M::describe(&state);
        let plural = if count == 1 { "" } else { "s" };
        say!("\nCounterexample, {count} step{plural}. Each step names the process that moved, the statement it");
        say!("moved from and the one it stopped at, then every variable it changed (old -> new).");
        say!("Initial state:");
        for (key, value) in &previous {
            say!("    {key} = {value}");
        }
        for number in 0..count {
            if loop_from == Some(number) {
                say!("  ---- from here the behavior repeats forever: steps {} to {} form a cycle ----", number + 1, count);
            }
            let (pid, next) = take(&state, number)?;
            say!(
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
                    say!("         {key}: {old} -> {new}");
                }
            }
            previous = current;
            state = next;
        }
        Ok(())
    }

    fn check_leads_to(&self, k: usize) -> io::Result<bool> {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let name = &self.properties[k].name;
        let (p, q) = (&live.p[k], &live.q[k]);
        let count = self.history.len();
        let triggers = p.count_without(q);
        // A bad suffix must be able to stutter or complete a cycle
        // avoiding the goal, including the path back after a return.
        if triggers == 0 || (live.goals_at_rest[k] && live.cuts.covers_returns(k)) {
            say!("liveness `{name}` holds (triggered in {triggers} states)");
            return Ok(true);
        }
        let pending = live.edges.pending(p, q, None)?;
        let prefix_to = |entry: usize| -> io::Result<Vec<(usize, usize)>> {
            if p.get(entry) {
                return self.path_from_root(entry);
            }
            let mut reached_from = Vec::new();
            reached_from.try_reserve_exact(count).map_err(io::Error::other)?;
            reached_from.resize(count, ROOT);
            live.edges.pending(p, q, Some(&mut reached_from))?;
            let mut tail = Vec::new();
            let mut at = entry;
            while reached_from[at] != ROOT {
                let before = reached_from[at];
                let edge = live.edges.row(before)?.iter().find(|e| e.to == at)
                    .ok_or_else(|| io::Error::other("missing predecessor edge in liveness trace"))?;
                let pid = edge.pid as usize;
                tail.push((pid, at));
                at = before;
            }
            tail.reverse();
            let mut steps = self.path_from_root(at)?;
            steps.extend(tail);
            Ok(steps)
        };

        if !live.goals_at_rest[k] {
            for id in 0..count {
                if !pending.get(id) || self.outside.contains(&id) {
                    continue;
                }
                let row = live.edges.row(id)?;
                if row.permits_stutter(live.fair) {
                    let stuck = row.get(0).is_none();
                    say!("\nLIVENESS VIOLATED: `{name}`: the system stops before the goal holds");
                    say!("  The trace reaches a state where the left side has held and the right side has not since, and no fair process moves again.");
                    self.print_behavior(&prefix_to(id)?, None)?;
                    if stuck {
                        say!("  (no process can move again)");
                    } else {
                        say!("  (only processes without fairness can move, and they may never do so)");
                    }
                    return Ok(false);
                }
            }
        }
        if let Some((component, members)) = live.edges.fair_component(live.fair, &|id| pending.get(id), None)? {
            say!("\nLIVENESS VIOLATED: `{name}`: a fair behavior cycles forever without reaching the goal");
            say!("  The cycle respects fairness, but the program never reaches the goal.");
            let entry = component[0];
            let mut steps = prefix_to(entry)?;
            let loop_from = steps.len();
            for (to, pid) in fair_cycle(&live.edges, entry, &members, live.fair)? {
                steps.push((pid as usize, to));
            }
            self.print_behavior(&steps, Some(loop_from))?;
            return Ok(false);
        }
        say!("liveness `{name}` holds (triggered in {triggers} states)");
        Ok(true)
    }
}

impl<M: Model> Explorer<M> {
    /// `eventually always P` fails when some fair behavior leaves `P` infinitely often, or stops in
    /// a state outside `P`.
    fn check_eventually_always(&self, k: usize) -> io::Result<bool> {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let name = &self.persistence[k].name;
        let goal = &live.persistent[k];
        if live.persistent_at_rest[k] && live.edges.cycle_goals_hold(goal) {
            say!("liveness `{name}` holds");
            return Ok(true);
        }
        let outside_p = |id| !goal.get(id);
        if !live.persistent_at_rest[k] {
            for id in 0..live.edges.len() {
                if !outside_p(id) || self.outside.contains(&id) {
                    continue;
                }
                if live.edges.row(id)?.permits_stutter(live.fair) {
                    say!("\nLIVENESS VIOLATED: `{name}`: the system may stop where it does not hold");
                    say!("  The trace ends in a state where it is false and no fair process can move again.");
                    self.print_behavior(&self.path_from_root(id)?, None)?;
                    return Ok(false);
                }
            }
        }
        if let Some((component, members)) = live.edges.fair_component(live.fair, &|_| true, Some(&outside_p))? {
            say!("\nLIVENESS VIOLATED: `{name}`: a fair behavior leaves it again and again");
            say!("  The cycle respects fairness and passes through states where the property is false.");
            let entry = *component.iter().find(|&&s| outside_p(s)).unwrap_or(&component[0]);
            let mut steps = self.path_from_root(entry)?;
            let loop_from = steps.len();
            for (to, pid) in fair_cycle(&live.edges, entry, &members, live.fair)? {
                steps.push((pid as usize, to));
            }
            self.print_behavior(&steps, Some(loop_from))?;
            return Ok(false);
        }
        say!("liveness `{name}` holds");
        Ok(true)
    }
}

impl Graph {
    /// Finds a strongly connected set of `inside` states that a fair behavior can stay in forever:
    /// weak fairness for each fair process, and strong fairness for receiving from each sender.
    /// Streett-style: a component that starves some receive action loses the states where that
    /// action is enabled, and what remains is searched again.
    fn fair_component(
        &self, fair: u64, inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Option<Component>> {
        // Removing vertices cannot join two different components. Search
        // their remainders together in the next pass, freeing the previous
        // traversal and never recursing on the process stack.
        let mut remaining: Option<HashSet<usize>> = None;
        loop {
            let keep = |id| remaining.as_ref().map_or_else(|| inside(id), |set| set.contains(&id));
            let mut rest = HashSet::new();
            let mut components = graph::Components::new(self, &keep);
            while let Some(component) = components.next_cycle()? {
                if required.is_some_and(|r| !component.iter().any(|&s| r(s))) {
                    continue;
                }
                let members: HashSet<usize> = component.iter().copied().collect();
                let mut stepped = 0u64;
                let mut sometimes_disabled = 0u64;
                let mut taken: HashSet<(u16, u16)> = HashSet::new();
                let mut offered: HashSet<(u16, u16)> = HashSet::new();
                for &s in &component {
                    let row = self.row(s)?;
                    sometimes_disabled |= !row.enabled();
                    for edge in row.iter() {
                        if edge.spurious {
                            continue;
                        }
                        if let Some(action) = edge.strong_action() {
                            offered.insert(action);
                        }
                        if members.contains(&edge.to) {
                            stepped |= 1 << edge.pid;
                            if let Some(action) = edge.strong_action() {
                                taken.insert(action);
                            }
                        }
                    }
                }
                if stepped == 0 {
                    continue;
                }
                if fair & !(stepped | sometimes_disabled) != 0 {
                    continue;
                }
                let starved: HashSet<(u16, u16)> = offered.difference(&taken).copied().collect();
                if starved.is_empty() {
                    return Ok(Some((component, members)));
                }
                for &s in &component {
                    let offers_starved = self.row(s)?.iter()
                        .filter_map(Edge::strong_action)
                        .any(|action| starved.contains(&action));
                    if !offers_starved {
                        rest.insert(s);
                    }
                }
            }
            if rest.is_empty() {
                return Ok(None);
            }
            remaining = Some(rest);
        }
    }
}

fn fair_cycle(edges: &Graph, entry: usize, members: &HashSet<usize>, fair: u64) -> io::Result<Vec<(usize, u16)>> {
    let shortest = |from: usize, goal: &dyn Fn(Edge) -> bool| -> io::Result<Vec<(usize, u16)>> {
        let mut parent: HashMap<usize, (usize, u16)> = HashMap::new();
        let mut queue = VecDeque::from([from]);
        let mut seen = HashSet::from([from]);
        while let Some(at) = queue.pop_front() {
            for edge in edges.row(at)?.iter() {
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
                    return Ok(path);
                }
                if seen.insert(edge.to) {
                    parent.insert(edge.to, (at, edge.pid));
                    queue.push_back(edge.to);
                }
            }
        }
        Err(io::Error::other("no path between states of a liveness cycle"))
    };
    let mut labels = HashSet::new();
    let mut missing = fair;
    for &s in members {
        for e in edges.row(s)?.iter() {
            if members.contains(&e.to) && !e.spurious {
                labels.insert((e.pid, e.sender));
                missing &= !(1 << e.pid);
            }
        }
    }
    let mut labels: Vec<_> = labels.into_iter().collect();
    labels.sort_unstable();
    let mut cycle = Vec::new();
    let mut at = entry;
    for (pid, sender) in labels {
        let leg = shortest(at, &|e: Edge| e.pid == pid && e.sender == sender)?;
        if let Some(&(end, _)) = leg.last() {
            at = end;
        }
        cycle.extend(leg);
    }
    // Weak fairness also admits an unstepped process if it is disabled
    // somewhere on the loop. Visit a witness for each such process.
    missing &= edges.row(entry)?.enabled();
    for &s in members {
        if missing == 0 {
            break;
        }
        let enabled = edges.row(s)?.enabled();
        if missing & !enabled != 0 {
            if at != s {
                cycle.extend(shortest(at, &|e: Edge| e.to == s)?);
                at = s;
            }
            missing &= enabled;
        }
    }
    if missing != 0 {
        return Err(io::Error::other("missing fairness witness for a liveness cycle"));
    }
    if at != entry {
        cycle.extend(shortest(at, &|e: Edge| e.to == entry)?);
    }
    Ok(cycle)
}
