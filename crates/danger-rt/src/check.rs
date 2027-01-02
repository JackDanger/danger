use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::io;
use std::mem::size_of;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;

mod again;
pub mod sim;
mod bits;
mod bounded;
mod checkpoint;
#[doc(hidden)]
pub mod audit;
mod graph;
mod history;
mod memory;
pub use memory::{give_back_blocks_over, is_plentiful as memory_is_plentiful, is_short as memory_is_short};
mod order;
pub mod ops;
mod symmetry;
pub mod within;
use graph::{Flags, GoalCuts, Graph};
#[doc(hidden)]
pub mod erased;
pub mod packed;
pub mod rows;
mod shard;
mod tree;
mod flow;
#[cfg(test)]
mod tests;
use history::History;
use symmetry::Symmetry;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use crate::claims::{bounds, listed, Answers, Claim, Growing, Kind, Scope, Status as Answer, ANSWERS};
use crate::oracle::{Oracle, STEP_FUEL};

thread_local! {
    /// What was printed since [`evidence`] began, which is the trace of the claim that broke.
    static SAID: RefCell<String> = const { RefCell::new(String::new()) };
}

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
    SAID.with_borrow_mut(|said| {
        said.push_str(&line);
        said.push('\n');
    });
}


pub(crate) mod words;
mod liveness;
mod options;
mod replay;

pub use options::{
    count_steps, fine, key_hasher, spec_domain, splits_locks, Options, ShardConfig, MOST_DOMAIN_VALUES,
};
use liveness::{bits, fair_cycle, keeps, ALONE};
use options::{fingerprint, fingerprint_pair, StateHash, SPLITS_LOCKS};
#[cfg(test)]
use options::reads_dominate;

fn evidence() -> String {
    SAID.take()
}

/// The name prefix of a `leads_to` that a used component guarantees, proved in the component's own
/// file: the search takes it of every run, and neither checks nor reports it.
pub const RELIED: &str = "__dgc_rely_";

/// A component's `leads_to`, taken of every run rather than checked.
pub fn relied(name: &str) -> bool {
    name.starts_with(RELIED)
}

/// Whether a component has promised to move on from `state`: the left side of one of its
/// `leads_to` guarantees holds, and the right side does not. No real run stops in such a state.
pub(super) fn promised<M: Model>(state: &M::State) -> bool {
    M::properties().iter().filter(|p| relied(&p.name)).any(|p| ask("property", &p.name, || (p.p)(state) && !(p.q)(state)).unwrap_or(false))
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
    /// Why the search may be of another program: a step did not always end the same.
    hidden: Option<String>,
    cut: u64,
    /// The built-in claims that a step broke by panicking. Its run was not followed further.
    crashed: BTreeSet<&'static str>,
    /// The processes whose steps panicked.
    crashers: BTreeSet<usize>,
    /// The invariants that no process in `crashers` could have changed had it gone on.
    apart: BTreeSet<String>,
    /// Invariants and the like that panicked, each with the built-in claim that this breaks.
    silent: Vec<(String, &'static str)>,
    /// How the search ended that went on past a failure.
    end: Option<Verdict>,
    growing: Vec<Growing>,
    /// Claims whose guard held in no explored state, with the guard.
    untriggered: Vec<(String, String)>,
}

/// What the search still asks of an invariant, transition or refinement.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Asked {
    All,
    /// It is broken, so what it answers no longer matters. It can still panic.
    Panics,
    /// It panicked.
    Nothing,
}

/// How many states the search may keep once something is broken, if that is more than twice what it
/// had by then.
const PAST_FAILURE: usize = 20_000;

/// How wide the search's levels are: the sets of states equally far from the initial one.
#[derive(Clone, Copy, Default)]
struct Widths {
    level_end: usize,
    widest: usize,
    /// How many states there were when a level last was the widest so far.
    widened_at: usize,
}

impl Widths {
    fn expand(&mut self, state: usize, states: usize) {
        if state == self.level_end {
            if states - state > self.widest {
                (self.widest, self.widened_at) = (states - state, states);
            }
            self.level_end = states;
        }
    }

    fn steady(&self, states: usize) -> bool {
        self.widened_at <= states / 2
    }
}

/// The words of a state, with their values.
type Words = Vec<(String, String)>;

/// How far one word came, at each point of each run.
struct Way {
    name: String,
    plain: bool,
    start: i128,
    moved: Vec<Vec<i128>>,
    up: Vec<i128>,
    down: Vec<i128>,
}

impl Way {
    /// None for a word whose values are of two kinds.
    fn of(runs: &[Vec<Words>], k: usize) -> Option<Way> {
        let measure = |text: &str| text.parse::<i128>().map_or((false, text.len() as i128), |n| (true, n));
        let at = runs.iter().map(|run| run.iter().map(|words| Some(measure(&words.get(k)?.1))).collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()?;
        let (numeric, start) = at[0][0];
        if at.iter().flatten().any(|(n, _)| *n != numeric) {
            return None;
        }
        let moved: Vec<Vec<i128>> = at.iter().map(|run| run.iter().map(|(_, v)| v - start).collect()).collect();
        // The furthest that any run had come by each point.
        let furthest = |sign: i128| (0..moved[0].len()).map(|p| moved.iter().map(|run| sign * run[p]).max().unwrap_or(0)).collect();
        let word = &runs[0][0][k].0;
        let name = word.strip_prefix("aux ").unwrap_or(word).to_owned();
        let plain = numeric && name.chars().all(|c| c.is_alphanumeric() || c == '_');
        Some(Way { name, plain, start, up: furthest(1), down: furthest(-1), moved })
    }

    /// Whether the word went on and on in one direction, and for sure. In a wide search each word may
    /// move on only a part of the way, so there it has to go far.
    fn goes(way: &[i128], steady: bool) -> Option<bool> {
        let last = *way.last()?;
        let each = way.windows(2).all(|w| w[1] > w[0]);
        let far = last >= 256 && way.windows(2).all(|w| w[1] >= w[0]);
        (steady && each || far).then_some(true).or((each && last >= 16).then_some(false))
    }
}

/// The words that keep a search from its end, as far as some of its runs show: those that go ever
/// further from each quarter of a run to the next. A run is given as the words of its first state,
/// three spaced evenly along it, and its last. `states` is how many the search saw.
fn growing(runs: &[Vec<Words>], steady: bool, states: usize) -> Vec<Growing> {
    let words = runs.first().and_then(|run| run.first()).map_or(0, Vec::len);
    let mut ways: Vec<Way> = (0..words).filter_map(|k| Way::of(runs, k)).collect();
    ways.retain(|w| Way::goes(&w.up, steady).max(Way::goes(&w.down, steady)).is_some());
    let (plain, others): (Vec<Way>, Vec<Way>) = ways.into_iter().partition(|w| w.plain);
    // What never gets ahead of the plain words, such as a process's copy of one, ends with them.
    let led = |w: &Way| {
        w.moved.iter().enumerate().all(|(run, at)| {
            at.iter().enumerate().all(|(p, far)| far.unsigned_abs() <= 2 * plain.iter().map(|w| w.moved[run][p].unsigned_abs()).sum::<u128>() + 8)
        })
    };
    let independent = others.iter().filter(|w| plain.is_empty() || !led(w));
    // Bounds within which so many words together have about as many states as were seen.
    let most = (states as f64).powf(1.0 / plain.len().max(1) as f64).clamp(2.0, 100.0) as i128;
    let step = |way: &[i128]| if way[way.len() - 1] >= 256 { most } else { way[1].clamp(1, most) };
    plain
        .iter()
        .chain(independent)
        .take(8)
        .map(|w| {
            let (rises, falls) = (Way::goes(&w.up, steady), Way::goes(&w.down, steady));
            let above = rises.map(|_| format!("{} < {}", w.name, w.start + step(&w.up)));
            let below = falls.map(|_| format!("{} > {}", w.name, w.start - step(&w.down)));
            let last = if rises >= falls { w.up.last() } else { w.down.last() }.copied().unwrap_or(0);
            Growing {
                word: w.name.clone(),
                to: if w.plain { (if rises >= falls { w.start + last } else { w.start - last }).to_string() } else { String::new() },
                constraint: w.plain.then(|| above.into_iter().chain(below).collect::<Vec<_>>().join(" && ")),
                sure: rises.max(falls) == Some(true),
            }
        })
        .collect()
}

impl Found {
    /// A step broke this by panicking.
    #[inline(never)]
    fn crash(&mut self, kind: Kind) {
        self.crashed.insert(kind.slug());
    }

    #[inline(never)]
    fn panicked(&mut self, name: &str, kind: Kind) {
        self.silent.push((name.to_owned(), kind.slug()));
    }

    #[inline(never)]
    fn has(&self, id: &str) -> bool {
        self.broken.iter().any(|c| c.id == id)
    }

    #[inline(never)]
    fn broke(&mut self, kind: Kind, id: &str, line: Option<u32>, reason: String) {
        let trace = Some(evidence().trim_matches('\n').to_owned());
        let status = Answer::Broken { trace };
        self.broken.push(Claim { kind, id: id.to_owned(), line, status, reason, cause: None, next: String::new(), accepted: None });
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
    /// `within K`: `q` holds at most this many steps after `p`, on every run, fair or not.
    pub within: Option<usize>,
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

/// A fixed linearization point must take the specified action even when its
/// result equals the old state. Every other edge must leave the projection alone.
pub struct Linearization<S, A> {
    pub name: String,
    pub map: fn(&S) -> A,
    pub init: fn(&A) -> bool,
    pub next: fn(&S, &S, &A, &A) -> Result<(), String>,
}

impl<S, A: Debug> Refinement<S> for Linearization<S, A> {
    fn name(&self) -> &str {
        &self.name
    }

    fn check_init(&self, s: &S) -> Result<(), String> {
        let a = (self.map)(s);
        if !(self.init)(&a) {
            return Err(format!("the initial state maps to {a:?}, which the abstract Init rejects"));
        }
        Ok(())
    }

    fn check_step(&self, from: &S, to: &S) -> Result<(), String> {
        (self.next)(from, to, &(self.map)(from), &(self.map)(to))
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

/// Asks a predicate from the model, which is user code and may fault. A fault is the answer;
/// what still really panics — a verbatim `fn` item, a shift written as it is — is caught as it
/// was, with the hook's message. Under Rattle the catch is the abort meaning: the panic aborts
/// the checker and the search answers from the interpreter, as it does for any death.
fn ask<T>(kind: &'static str, name: &str, predicate: impl FnOnce() -> T) -> Result<T, Unanswered> {
    let unanswered = |message: String| Unanswered { kind, name: name.to_string(), message };
    let answered = std::panic::catch_unwind(std::panic::AssertUnwindSafe(predicate));
    if faulted() {
        return Err(unanswered(take_fault().unwrap_or_default()));
    }
    answered.map_err(|_| unanswered(PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default()))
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

/// Zero-cost witness that a model's state is `Send`, allowing worker threads to expand it without a row tree.
pub struct SendState<S>(std::marker::PhantomData<fn() -> S>);

impl<S: Send> SendState<S> {
    pub fn of() -> Self {
        SendState(std::marker::PhantomData)
    }
}

impl<S> SendState<S> {
    pub(crate) fn erased() -> Self {
        SendState(std::marker::PhantomData)
    }
}

pub struct MaybeSend<S>(std::marker::PhantomData<fn() -> S>);

impl<S> Default for MaybeSend<S> {
    fn default() -> Self {
        MaybeSend(std::marker::PhantomData)
    }
}

impl<S> MaybeSend<S> {
    pub const fn new() -> Self {
        MaybeSend(std::marker::PhantomData)
    }
}

pub trait IsSend<S> {
    fn token(self) -> Option<SendState<S>>;
}

impl<S: Send> IsSend<S> for &&MaybeSend<S> {
    fn token(self) -> Option<SendState<S>> {
        Some(SendState::of())
    }
}

impl<S> IsSend<S> for &MaybeSend<S> {
    fn token(self) -> Option<SendState<S>> {
        None
    }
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
    /// An `idle` process, such as the model clock: it moves only in a state in which no fair
    /// process that is not idle can move, so its steps take the time in which everyone else waits.
    fn is_idle(_pid: usize) -> bool {
        false
    }
    /// `P leads_to Q within K ticks`: the name of each such property and its `K`. A tick is a step
    /// of an idle process, and the property is also one of [`Model::properties`], so that whether
    /// `Q` comes at all is decided as for any `leads_to`.
    fn tick_bounds() -> Vec<(String, usize)> {
        Vec::new()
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
    /// The guard of each claim that is an implication: the claim is put to the test only in a
    /// state where its guard holds. Each is named `CLAIM\u{1f}GUARD`, with the guard's text.
    fn antecedents() -> Vec<Invariant<Self::State>> {
        Vec::new()
    }
    /// The guard of each `transition` that is an implication, checked over each explored edge.
    fn transition_antecedents() -> Vec<Transition<Self::State>> {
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
    /// Whether no step of process `pid` can change what the invariant says, now or later.
    fn stands_apart(_invariant: &str, _pid: usize) -> bool {
        false
    }
    /// Whether some access is weaker than `seqcst`, so a pass needs the robustness test.
    fn weak_orderings() -> bool {
        false
    }
    /// How to write the state as a row of words and read it back, if the model can: see [`rows`].
    fn rows() -> Option<rows::Rows<Self::State>> {
        None
    }
    fn has_normal() -> bool {
        false
    }
    fn normalize(state: Self::State) -> Self::State {
        state
    }
    fn stubborn_table() -> Option<PorTable> {
        None
    }
    /// Returns `Some` when `Self::State: Send`, enabling multi-threaded expansion even without a row tree.
    fn send_state() -> Option<SendState<Self::State>> {
        None
    }
    /// Every step of a process at once, in the order of its choices, for a model whose `step`
    /// makes them all and picks one (a spec). The search then makes them once a state, not once
    /// each. None when the model steps one at a time.
    fn steps(_: &Self::State, _: usize) -> Option<Vec<Self::State>> {
        None
    }
    /// The parameters (name, value) with which process `pid` steps from `s` to `next`, for a
    /// spec action that has parameters; a trace prints them, and writes them for `danger replay`.
    fn step_args(_: &Self::State, _: usize, _: &Self::State) -> Option<Vec<(String, String)>> {
        None
    }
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
    /// The properties that are known to hold.
    kept: Vec<bool>,
    persistent_at_rest: Vec<bool>,
    fair: u64,
}

impl Liveness {
    /// Whether a run can neither stop nor go round without reaching the goal, as the order in which
    /// the states were found tells.
    fn returns_at_goals(&self, k: usize) -> bool {
        self.goals_at_rest[k] && self.cuts.covers_returns(k)
    }
}


thread_local! {
    static PANIC_MESSAGE: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Set when model code faulted: a failed assert, an overflow, an index out of range. The
    /// step or predicate that faulted is reported as a panic of it was, without unwinding.
    static FAULTED: Cell<bool> = const { Cell::new(false) };
}

/// Records a fault of model code, with the message a panic of it would have carried. Generated
/// checkers call this where a build that unwinds would panic: the search reports the fault the
/// same way, and nothing unwinds.
pub fn fault(message: std::fmt::Arguments<'_>) {
    // The first fault of a step is its answer, as the first panic was the payload. What a panic
    // the model caught itself left in the hook is not the step's answer, and gives way to it.
    let first = !FAULTED.with(|f| f.replace(true));
    PANIC_MESSAGE.with(|m| {
        if first || m.borrow().is_none() {
            *m.borrow_mut() = Some(message.to_string());
        }
    });
}

/// Whether model code faulted since the fault was last taken.
pub(crate) fn faulted() -> bool {
    FAULTED.with(|f| f.get())
}

/// The message of the fault, if one was recorded, and a clean slate for the next ask or step.
/// What only the hook recorded — a panic the model caught itself — is not a fault, and goes.
pub(crate) fn take_fault() -> Option<String> {
    let faulted = FAULTED.with(|f| f.replace(false));
    let message = PANIC_MESSAGE.with(|m| m.borrow_mut().take());
    faulted.then(|| message.unwrap_or_default())
}

fn silence_panics() {
    std::panic::set_hook(Box::new(note_panic));
}

fn note_panic(info: &std::panic::PanicHookInfo<'_>) {
    if std::env::var_os("DANGER_DEBUG_PANIC").is_some() {
        eprintln!("PANIC: {info}");
        eprintln!("{}", std::backtrace::Backtrace::force_capture());
    }
    let payload = info.payload();
    let message = payload
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "panic".to_string());
    // A panic after a fault of the same step (a failed assert! records its fault and the step goes on, so a later
    // index past the end panics) is not the step's answer: the first fault is, as `fault` keeps it.
    if faulted() {
        return;
    }
    PANIC_MESSAGE.with(|m| *m.borrow_mut() = Some(message));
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
    /// The search spilled its cap on disk: `DANGER_STATE_DISK_MB`, or a share of the free disk.
    SpillCap,
    NotRobust,
    /// A step depends on something that is not in the model's state.
    Hidden,
    SlowStorage,
}

/// One successor of a step: the state, the sender it received from, and whether a `cas_weak`
/// failed spuriously on the way.
pub(crate) struct Successor<S> {
    pub(crate) state: Box<S>,
    sender: u16,
    spurious: bool,
}

pub fn check<M: Model>(name: &str, options: Options) {
    silence_panics();
    if let Some(config) = options.simulation {
        sim::run::<M>(name, config);
    }
    let started = Instant::now();
    let (verdict, why) = match &options.trace {
        Some(path) => crate::trace::replay_trace::<M>(name, path, &options),
        None => {
            let unavailable = |error: io::Error| storage_verdict(&error);
            let (verdict, found, states) = match History::new() {
                Err(error) => (unavailable(error), Found::default(), 0),
                Ok(history) => {
                    let mut explorer = Explorer::<M>::new(name, &options, history);
                    let bound = options.within.filter(|_| options.max_states == usize::MAX);
                    if bound.is_some() && options.shard.is_none() {
                        explorer.limit = within::FREE;
                    }
                    let mut verdict = if options.shard.is_some() {
                        if !explorer.properties.is_empty() || !explorer.persistence.is_empty() {
                            let why = "sharded checking currently checks safety claims only; pass --no-liveness for models with liveness properties".to_owned();
                            say!("\nerror: {why}");
                            leave(&Answers { refused: Some(why.clone()), ..Answers::default() });
                            conclude(&Verdict::Hidden, Some(why), started);
                        }
                        if explorer.rows.is_none() {
                            let why = "sharded checking requires row-serializable model state".to_owned();
                            say!("\nerror: {why}");
                            leave(&Answers { refused: Some(why.clone()), ..Answers::default() });
                            conclude(&Verdict::Hidden, Some(why), started);
                        }
                        shard::run(&mut explorer, &options).unwrap_or_else(|error| {
                            if error.to_string().starts_with(history::SPILL_CAP) {
                                return storage_verdict(&error);
                            }
                            say!("\nerror: sharded check failed: {error}");
                            Verdict::Storage
                        })
                    } else {
                        explorer.run(&options).unwrap_or_else(unavailable)
                    };
                    if let (Some(bound), Verdict::Incomplete) = (bound.filter(|_| options.shard.is_none()), &verdict) {
                        let (states, all) = bound();
                        within::say(name, states, all);
                        (verdict, explorer) = match History::new() {
                            Err(error) => (unavailable(error), explorer),
                            Ok(history) => {
                                let mut explorer = Explorer::<M>::new(name, &options, history);
                                (explorer.run(&options).unwrap_or_else(unavailable), explorer)
                            }
                        };
                    }
                    let total_states = explorer.total_states();
                    let mut found = explorer.found.take();
                    let (goals, guards): (Vec<_>, Vec<_>) = explorer
                        .witnessed
                        .all(&explorer.antecedents)
                        .chain(explorer.witnessed.all_transitions(explorer.antecedents.len(), &explorer.transition_antecedents))
                        .partition(|(name, _, _)| name.starts_with('\u{1e}'));
                    found.untriggered = guards.into_iter().filter(|(_, _, seen)| !seen).map(|(claim, guard, _)| (claim, guard)).collect();
                    words::untriggered(&found.untriggered, total_states, found.finished, options.strict_vacuity);
                    words::goals(&goals, total_states, found.finished);
                    (verdict, found, total_states)
                }
            };
            leave(&answers::<M>(&verdict, found, states, &options));
            (verdict, None)
        }
    };
    conclude(&verdict, why, started)
}

/// The verdict of a search that stopped on an error of its state storage.
fn storage_verdict(error: &io::Error) -> Verdict {
    if error.to_string().starts_with(history::SPILL_CAP) {
        println!("Spill cap reached: {error}");
        Verdict::SpillCap
    } else {
        println!("State storage unavailable: {error}");
        Verdict::Storage
    }
}

/// Prints the verdict and ends the process with its code.
#[inline(never)]
fn conclude(verdict: &Verdict, why: Option<String>, started: Instant) -> ! {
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
            "Each trace above shows a shortest schedule that reaches its failure.",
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
            "INCOMPLETE, reading older states back from disk took most of the time",
            2,
            "No verdict. Raise DANGER_STATE_MEMORY_MB, shrink the model's bounds, or pass --allow-slow-storage.",
        ),
        Verdict::Storage => (
            "INCOMPLETE, state storage unavailable",
            2,
            "No verdict. Check free space or set DANGER_STATE_DIR to a larger scratch volume. DANGER_STATE_MEMORY_MB controls the in-memory index.",
        ),
        Verdict::SpillCap => (
            "INCOMPLETE, the search spilled its cap on disk",
            2,
            "No verdict. Set DANGER_STATE_DISK_MB to a larger cap, split the search over machines with `--shard K/M`, or shrink the values in the file's `model { .. }` block.",
        ),
        Verdict::NotRobust => (
            "REFUSED, the program may have behaviors that are not sequentially consistent",
            3,
            "The checker explores sequentially consistent runs only, so it gives no verdict on a program whose weak accesses race.",
        ),
        Verdict::Hidden => (
            "REFUSED, the program keeps state that the checker does not see",
            3,
            "The states and traces above rest on values that the checker did not follow, so they give no verdict.",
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
    let mut properties: Vec<String> = M::properties().into_iter().map(|p| p.name).filter(|n| !relied(n)).collect();
    properties.extend(M::persistence().into_iter().map(|p| p.name));
    settle(named, &properties, M::mir_decides(), verdict, found, states, options)
}

fn settle(
    mut named: Vec<(Kind, String)>, properties: &[String], mir_decides: bool, verdict: &Verdict, mut found: Found, states: usize,
    options: &Options,
) -> Answers {
    let fix = || format!("fix {}, then check again", found.broken.iter().map(|c| format!("`{}`", c.id)).collect::<Vec<_>>().join(", "));
    let first = found.broken.first().map_or("a failure", |c| c.id.as_str());
    let (mut stopped, mut resume) = match found.end.as_ref().unwrap_or(verdict) {
        Verdict::Hidden => (found.hidden.clone().unwrap_or_default(), HIDDEN_NEXT.to_owned()),
        Verdict::Fail => (format!("the search stopped at the run that breaks `{first}`, before it saw every state"), String::new()),
        Verdict::Incomplete if found.end.is_some() => {
            (format!("the search went on past the run that breaks `{first}`, and stopped after {states} states without seeing them all"), String::new())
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
            format!("the search stopped after {states} states, when reading older ones back from disk had taken over a minute and most of the time"),
            "lower the values in the `model { .. }` block, or check again with --allow-slow-storage".to_owned(),
        ),
        Verdict::SpillCap => (
            format!("the search stopped after {states} states, when what it spilled to disk reached its cap (DANGER_STATE_DISK_MB, by default an eighth of the free disk when the search began)"),
            "check again with DANGER_STATE_DISK_MB set to a larger cap in MiB, or with the search split over machines by --shard K/M".to_owned(),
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
    if !found.broken.is_empty() {
        resume = fix();
    } else if !found.growing.is_empty() {
        let all = &found.growing;
        let names: Vec<String> = all.iter().map(|g| format!("`{}`", g.word)).collect();
        let moved = if all.iter().all(|g| g.constraint.as_ref().is_some_and(|c| c.contains('>') && !c.contains('<'))) { "falling" } else { "growing" };
        let to = if all.iter().any(|g| g.to.is_empty()) { String::new() } else { format!(", to {}", listed(&all.iter().map(|g| g.to.clone()).collect::<Vec<_>>())) };
        let (it, sure) = (if all.len() == 1 { "it" } else { "them" }, all.iter().any(|g| g.sure));
        let kept = if sure { "kept" } else if all.len() == 1 { "was still" } else { "were still" };
        stopped.push_str(&format!(". {} {kept} {moved}{to}: unless something bounds {it}, no larger bound on the states is enough", listed(&names)));
        resume = if sure { String::new() } else { format!("{}. If the program itself bounds {it}, {resume}", bounds(all)) };
    }
    let crashed: Vec<String> = found.crashed.iter().map(|id| format!("`{id}`")).collect();
    let scope = if found.cut > 0 { Scope::Constrained } else { Scope::Model };
    let race = found.race.take();
    let refused = race.clone().filter(|_| matches!(verdict, Verdict::NotRobust)).or(found.hidden.take());
    let (silent, growing) = (std::mem::take(&mut found.silent), std::mem::take(&mut found.growing));
    let fix = if found.broken.is_empty() { String::new() } else { resume.clone() };
    let families: BTreeSet<String> = properties.iter().map(|name| family(name).to_owned()).collect();
    named.extend(families.into_iter().map(|name| (Kind::LeadsTo, name)));
    named.extend([Kind::Panic, Kind::Overflow, Kind::Deadlock, Kind::Leak].map(|kind| (kind, kind.slug().to_owned())));
    let undecided = |reason: String, next: String| (Answer::Unchecked, reason, next);
    let claims = named.into_iter().map(|(kind, id)| {
        if let Some(at) = found.broken.iter().position(|c| c.id == id) {
            return found.broken.swap_remove(at);
        }
        let guard = found.untriggered.iter().find(|(claim, _)| matches!(kind, Kind::Invariant | Kind::Transition) && *claim == id).map(|(_, guard)| guard.clone());
        let (status, reason, next) = if let (Some(guard), true, true) = (&guard, options.strict_vacuity, found.finished) {
            undecided(
                format!("its guard `{guard}` held in no state, so it was never put to the test"),
                format!("change the `model {{ .. }}` values, or the program, so that a run reaches a state where `{guard}` holds"),
            )
        } else if kind == Kind::LeadsTo && !options.check_liveness {
            undecided("--no-liveness left it out".into(), "check again without --no-liveness".into())
        } else if let Some((_, by)) = silent.iter().find(|(name, _)| *name == id) {
            undecided(format!("it panicked instead of being true or false, which breaks `{by}`, and was not asked again"), fix.clone())
        } else if !found.finished {
            undecided(stopped.clone(), resume.clone())
        } else if !crashed.is_empty() && !(kind == Kind::Invariant && found.apart.contains(&id)) {
            let broken = crashed.join(" and ");
            let seen = if kind == Kind::LeadsTo { "it was not checked".to_owned() } else { format!("nothing broke it in the {states} states searched") };
            undecided(format!("{seen}, and no run was followed past a step that breaks {broken}"), fix.clone())
        } else if let (Kind::Panic | Kind::Overflow, Some((name, _))) = (kind, silent.first()) {
            undecided(format!("`{name}` was not asked again once it had panicked, so it may break this in another state"), fix.clone())
        } else if let Some(race) = &race {
            let next = if mir_decides {
                "check again with --explorer mir, which follows acquire and release accesses"
            } else {
                "give one of the two racing accesses a stronger ordering"
            };
            undecided(format!("the program may have runs that are not sequentially consistent: {race}"), next.into())
        } else if !crashed.is_empty() {
            let broken = crashed.join(" and ");
            let why = format!("it holds in all {states} states, and the processes that break {broken} cannot change what it reads");
            (Answer::Checked { scope }, why, String::new())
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
        let reason = match (&guard, &status) {
            (Some(guard), Answer::Checked { .. }) => format!("{reason}, but its guard `{guard}` held in none of them"),
            _ => reason,
        };
        Claim { kind, id, line: None, status, reason, cause: None, next, accepted: None }
    });
    Answers { claims: claims.collect(), refused, states: Some(states as u64), cut: found.cut, stopped: matches!(verdict, Verdict::Incomplete), growing }
}

/// Marks a search whose steps did not replay: what the durable store kept disagrees with taking
/// the steps again, so the model kept state the checker cannot see. Set, never cleared; the
/// verdict of such a search is Hidden, however it ends.
type Diverged = Arc<AtomicBool>;

fn diverged() -> Diverged {
    Arc::new(AtomicBool::new(false))
}

const HIDDEN_NEXT: &str = "declare what the step reads or changes `shared`, or make it a `param` if it never changes";

pub(crate) enum StepError {
    Panic { message: String, choices: Vec<usize> },
    StepLimit,
}

pub(crate) enum Step<S> {
    Ran(Successor<S>),
    Stopped(Status),
}

/// Produce a single successor at a time. Even the first step of a model
/// may branch more ways than can be kept in memory at once.
struct Successors<'a, M: Model + 'a> {
    state: &'a M::State,
    pid: usize,
    prefix: Option<Vec<usize>>,
    /// A state that nothing needs any more, for the next step to be taken in.
    spare: Option<Box<M::State>>,
}

impl<'a, M: Model + 'a> Iterator for Successors<'a, M> {
    type Item = Result<Step<M::State>, StepError>;

    fn next(&mut self) -> Option<Self::Item> {
        let prefix = self.prefix.take()?;
        let idle = M::is_idle(self.pid);
        // An idle process's first step only comes to its first statement, and every idle process
        // takes it before anyone else moves, so that it is never counted among the ticks.
        if !idle && prefix.is_empty() && (0..M::processes(self.state)).any(|q| M::is_idle(q) && M::location(self.state, q).ends_with(": start")) {
            return Some(Ok(Step::Stopped(Status::Blocked)));
        }
        if idle && !M::location(self.state, self.pid).ends_with(": start") {
            let (fair, any) = others_move::<M>(self.state, self.pid);
            if fair {
                return Some(Ok(Step::Stopped(Status::Blocked)));
            }
            QUIET.with(|quiet| quiet.set(!any));
        }
        let mut oracle = Oracle::new(prefix);
        let mut successor = match self.spare.take() {
            Some(mut spare) => {
                (*spare).clone_from(self.state);
                spare
            }
            None => Box::new(self.state.clone()),
        };
        let pid = self.pid;
        // The catch is a backstop for what faults do not cover (see `ask`): under Rattle it is
        // the abort meaning, and the search answers from the interpreter.
        let stepped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| M::step(&mut successor, pid, &mut oracle)));
        if idle {
            QUIET.with(|quiet| quiet.set(false));
        }
        let status = match stepped {
            Ok(status) => status,
            Err(_) => {
                let message = if faulted() { take_fault().unwrap_or_default() } else { PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default() };
                self.prefix = oracle.next_prefix();
                return Some(Err(StepError::Panic { message, choices: oracle.choices_made().to_vec() }));
            }
        };
        Some(if oracle.invalid_choice() {
            // As the injected invalid-choice panic was read: a panic with no message.
            let _ = take_fault();
            self.prefix = oracle.next_prefix();
            Err(StepError::Panic { message: String::new(), choices: oracle.choices_made().to_vec() })
        } else if faulted() {
            let message = take_fault().unwrap_or_default();
            self.prefix = oracle.next_prefix();
            Err(StepError::Panic { message, choices: oracle.choices_made().to_vec() })
        } else if oracle.ran_out() {
            Err(StepError::StepLimit)
        } else {
            match status {
                Status::Ran => {
                    let sender = match oracle.received_from {
                        Some(sender) => sender as u16,
                        None if M::is_strong(pid) => STRONG_PROCESS,
                        None => NO_SENDER,
                    };
                    self.prefix = oracle.next_prefix();
                    Ok(Step::Ran(Successor { state: successor, sender, spurious: oracle.spurious }))
                }
                other => {
                    // This leaf consumed a choice too. Keep its replay ordinal
                    // and try the next prefix from the original state.
                    self.prefix = oracle.next_prefix();
                    self.spare = Some(successor);
                    Ok(Step::Stopped(other))
                }
            }
        })
    }
}

/// Whether a fair process that is not idle can move from `state`, and whether any process that is
/// not idle can: in the first case the idle process `pid` waits. A step that panics or runs out of
/// fuel counts as a move, as the search will report it.
fn others_move<M: Model>(state: &M::State, pid: usize) -> (bool, bool) {
    let moves = |q: usize| {
        let mut probe = Successors::<M> { state, pid: q, prefix: Some(Vec::new()), spare: None };
        std::iter::from_fn(|| probe.next()).any(|step| !matches!(step, Ok(Step::Stopped(_))))
    };
    let others: Vec<usize> = (0..M::processes(state)).filter(|&q| q != pid && !M::is_idle(q) && !M::is_done(state, q)).collect();
    let fair = others.iter().any(|&q| M::is_fair(q) && moves(q));
    let any = fair || others.iter().any(|&q| !M::is_fair(q) && moves(q));
    // The probe's accesses are not the idle process's.
    crate::hb::take();
    take_fault();
    (fair, any)
}

thread_local! {
    static QUIET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// In a step of an `idle` process: whether no other process can move, fair or not, so that nothing
/// but time passing can change the state. False everywhere else, and in a native build.
pub fn quiet() -> bool {
    QUIET.with(std::cell::Cell::get)
}

/// How many states one thread takes at a time, at least once there are that many and at most, and
/// how many for each thread are expanded ahead of the one that the search decides. The search asks
/// for more once half of those are left.
const SHARE: usize = 64;
const MOST: usize = 128;
const AHEAD: usize = 1024;

/// How many states the search has when it learns an order of a row's words, and from how many of the first.
const LEARN_AT: usize = if cfg!(test) { 600 } else { 1 << 17 };
const LEARN_FROM: usize = if cfg!(test) { 500 } else { 1 << 16 };

/// Whether the search has learned an order of a row's words yet. A thread does while the search goes on.
enum Learning {
    Waits,
    Runs(std::thread::JoinHandle<Option<order::Order>>),
    Over,
}

/// The bytes that `DANGER_STATE_MEMORY_MB` sets aside for the states kept, when it is set.
fn tree_budget() -> Option<u64> {
    let mb: u64 = std::env::var("DANGER_STATE_MEMORY_MB").ok()?.trim().parse().ok()?;
    Some(mb.saturating_mul(1 << 20))
}

/// The threads that expand states: `DANGER_CHECK_THREADS`, or one for each core.
pub(super) fn threads() -> usize {
    std::env::var("DANGER_CHECK_THREADS").ok().and_then(|n| n.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
        .clamp(1, 256)
}

/// States to expand, one after the other from `first`, as they were kept when the search asked, and
/// then what came of them. The search hands out the same few again and again, so that no thread frees
/// what another allocated: the threads would wait for each other's allocators.
struct Share<S> {
    first: usize,
    /// The tree that these and the roots of the steps are of.
    tree: Option<Arc<tree::Shared>>,
    /// How many admitted states starting at `first` are read directly from `tree`.
    root_count: usize,
    raw_states: Vec<Box<S>>,
    states: Vec<Expansion<S>>,
    steps: Steps<S>,
}

impl<S> Share<S> {
    fn len(&self) -> usize {
        self.root_count.max(self.raw_states.len())
    }
}

impl<S> Default for Share<S> {
    fn default() -> Self {
        Share { first: 0, tree: None, root_count: 0, raw_states: Vec::new(), states: Vec::new(), steps: Steps::default() }
    }
}

/// The shares that are out, and what expands one.
type Shares<S> = flow::Flow<Sent<Share<S>>, Sent<Share<S>>>;
type Expand<'a, S> = dyn FnMut(Sent<Share<S>>) -> Sent<Share<S>> + 'a;

/// What the steps of some states did, in the order of the states, of processes and of their choices.
pub(crate) struct Steps<S> {
    /// Each is taken out as the search comes to it.
    events: Vec<Option<Event<S>>>,
    /// The guards that some step made true, of those that the search had not seen.
    saw: Vec<usize>,
    /// Room for the row of a step, and for its state.
    words: Vec<u64>,
    spare: Option<Box<S>>,
}

impl<S> Default for Steps<S> {
    fn default() -> Self {
        Steps { events: Vec::new(), saw: Vec::new(), words: Vec::new(), spare: None }
    }
}

impl<S> Steps<S> {
    fn clear(&mut self) {
        self.events.clear();
        self.saw.clear();
    }
}

#[derive(Clone, Debug)]
pub struct PorTable {
    pub conflicts: Vec<u64>,
    pub enablers: Vec<u64>,
    pub visible: u64,
}

/// What the threads that expand states all read. The search adds to the tree at the same time.
struct Common<S> {
    rows: Option<rows::Rows<S>>,
    symmetry: Symmetry,
    por: Option<PorTable>,
    processes: usize,
    raw: bool,
    states: bool,
    here: bool,
    live: bool,
    witnessed: Arc<Witnessed>,
    diverged: Diverged,
}

/// The claims that a thread asks of each step. Each thread has its own.
struct Claims<S> {
    invariants: Vec<Invariant<S>>,
    refinements: Vec<Box<dyn Refinement<S>>>,
    properties: Vec<LeadsTo<S>>,
    persistence: Vec<Invariant<S>>,
    antecedents: Vec<Invariant<S>>,
    transition_antecedents: Vec<Transition<S>>,
    constraints: Vec<Invariant<S>>,
}

impl<S> Claims<S> {
    /// What a thread asks of each step, borrowed from these claims. Under `--symmetry` the asking
    /// stays with the threads: a claim that a relabeling can break is asked of every relabeling.
    fn ask<'a>(&'a self, witnessed: &'a Witnessed) -> Ask<'a, S> {
        Ask {
            invariants: &self.invariants,
            refinements: &self.refinements,
            properties: &self.properties,
            persistence: &self.persistence,
            antecedents: &self.antecedents,
            transition_antecedents: &self.transition_antecedents,
            witnessed,
        }
    }
}

impl<S> Common<S> {
    /// The claims each expanding thread settles about the states it makes, however many there are.
    fn claims<M: Model<State = S>>(&self) -> Option<Claims<S>> {
        let (properties, persistence) = if self.live { (M::properties(), M::persistence()) } else { Default::default() };
        Some(Claims {
            invariants: M::invariants(),
            refinements: M::refinements(),
            properties,
            persistence,
            antecedents: M::antecedents(),
            transition_antecedents: M::transition_antecedents(),
            constraints: M::constraints(),
        })
    }

    fn expand<M: Model<State = S>>(&self, claims: Option<&Claims<S>>, room: &mut tree::Room, Sent(mut share): Sent<Share<S>>) -> Sent<Share<S>> {
        let ask = claims.map(|all| all.ask(&self.witnessed));
        share.states.clear();
        share.steps.clear();
        if share.root_count > 0 {
            let rows = self.rows.as_ref().expect("a share with roots is of states with rows");
            let mut tree = share.tree.as_ref().expect("a share is of states with roots").reading(room);
            let hand = Hand { rows: Some(rows), symmetry: &self.symmetry, por: self.por.as_ref(), processes: self.processes, raw: self.raw, states: self.states };
            let mut read = tree::Read::default();
            let mut lost = false;
            for id in share.first..share.first + share.root_count {
                tree.yield_if_writer_waiting();
                let state = tree.tree().read_state_over(id as u32, &mut read).and_then(|()| rows.decode(read.words()));
                let Some(state) = state else {
                    lost = true;
                    break;
                };
                let within = claims.and_then(|all| first_broken("constraint", &all.constraints, &state).ok()).map(|broken| broken.is_none());
                if within == Some(false) && id != 0 {
                    share.states.push(Expansion { state: None, within, rest: None, reduced: 0, events: share.steps.events.len(), saw: share.steps.saw.len() });
                    continue;
                }
                let (rest, reduced) = expand::<M>(&state, Some(&read), &hand, (ask, Some(&mut tree)), None, u64::MAX, &mut share.steps);
                let state = (self.here || rest.is_some() || reduced != 0).then(|| Box::new(state));
                share.states.push(Expansion { state, within, rest, reduced, events: share.steps.events.len(), saw: share.steps.saw.len() });
            }
            drop(tree);
            if lost {
                self.diverged.store(true, Ordering::Relaxed);
                return Sent(share);
            }
        } else {
            // The log finds a state by the fingerprints of its row, whether or not the tree has it.
            let hand = Hand { rows: self.rows.as_ref(), symmetry: &self.symmetry, por: self.por.as_ref(), processes: self.processes, raw: self.raw, states: self.states };
            for (id, state) in (share.first..).zip(share.raw_states.drain(..)) {
                let within = claims.and_then(|all| first_broken("constraint", &all.constraints, &state).ok()).map(|broken| broken.is_none());
                if within == Some(false) && id != 0 {
                    share.states.push(Expansion { state: None, within, rest: None, reduced: 0, events: share.steps.events.len(), saw: share.steps.saw.len() });
                    continue;
                }
                let (rest, reduced) = expand::<M>(&state, None, &hand, (ask, None), None, u64::MAX, &mut share.steps);
                let state = (self.here || rest.is_some() || reduced != 0).then_some(state);
                share.states.push(Expansion { state, within, rest, reduced, events: share.steps.events.len(), saw: share.steps.saw.len() });
            }
        }
        Sent(share)
    }
}

/// Moves what a thread made to the thread that waits for it. `Rows` is only made for a `Send` state,
/// see `rows::Rows::of`, and a share holds nothing but states, strings and numbers.
struct Sent<T>(T);
unsafe impl<T> Send for Sent<T> {}

/// A model's rows and the tree of every state kept, indexed directly by sequential state ID.
struct Kept<S> {
    rows: rows::Rows<S>,
    tree: Arc<tree::Shared>,
}

/// A state, when the search needs more of it than its row, and where what its steps did ends among
/// the [`Steps`].
pub(crate) struct Expansion<S> {
    state: Option<Box<S>>,
    /// Whether every constraint holds in the state, if its thread knows.
    within: Option<bool>,
    events: usize,
    saw: usize,
    /// Where the steps go on, when the state had more than `WIDE`.
    rest: Option<Rest>,
    /// Bitmask of pids expanded under stubborn-set POR, or 0 when all processes were expanded.
    reduced: u64,
}

/// The most steps of one state that a thread takes before it hands them on. A wider state, such
/// as one that chooses among 2^64 values, goes on in this thread, `WIDE` steps at a time, so the
/// search can stop at its bound or its first failure as it would with one step at a time.
const WIDE: usize = 4096;

/// Where the steps of a wide state go on: the process, the ordinal of its next step, and its
/// choices.
pub(crate) struct Rest {
    pid: usize,
    choice: usize,
    prefix: Vec<usize>,
}

/// What the thread that expands a state hands on with it.
struct Hand<'a, S> {
    rows: Option<&'a rows::Rows<S>>,
    symmetry: &'a Symmetry,
    por: Option<&'a PorTable>,
    processes: usize,
    /// Whether the state before relabeling goes with each step.
    raw: bool,
    /// Whether the state of each step that may be new goes with it, and the state expanded.
    states: bool,
}

/// Which guards of claims (see [`Model::antecedents`]) some explored state has made true. The
/// threads that expand states ask only of those that are left, and the search notes what each state's
/// steps made true when it comes to that state, so it is the same for any number of threads.
pub(crate) struct Witnessed {
    seen: Vec<std::sync::atomic::AtomicBool>,
    left: std::sync::atomic::AtomicUsize,
}

impl Witnessed {
    fn new(count: usize) -> Self {
        Witnessed { seen: (0..count).map(|_| std::sync::atomic::AtomicBool::new(false)).collect(), left: std::sync::atomic::AtomicUsize::new(count) }
    }

    /// Asks each guard not yet seen about a state, and adds those that hold to `saw`. Once all are
    /// seen, this costs one load.
    fn ask<S>(&self, antecedents: &[Invariant<S>], state: &S, saw: &mut Vec<usize>) {
        use std::sync::atomic::Ordering::Relaxed;
        if self.left.load(Relaxed) == 0 {
            return;
        }
        for (k, guard) in antecedents.iter().enumerate() {
            if !self.seen[k].load(Relaxed) && !saw.contains(&k) && matches!(ask("", "", || (guard.holds)(state)), Ok(true)) {
                saw.push(k);
            }
        }
    }

    fn ask_sym<M: Model>(&self, antecedents: &[Invariant<M::State>], state: &M::State, symmetry: &Symmetry, saw: &mut Vec<usize>) {
        use std::sync::atomic::Ordering::Relaxed;
        if self.left.load(Relaxed) == 0 {
            return;
        }
        for (k, guard) in antecedents.iter().enumerate() {
            if self.seen[k].load(Relaxed) || saw.contains(&k) {
                continue;
            }
            let claim = guard.name.split_once('\u{1f}').map_or(guard.name.as_str(), |(c, _)| c);
            let hit = if symmetry.is_none() || !M::tells_apart(claim) {
                matches!(ask("", "", || (guard.holds)(state)), Ok(true))
            } else {
                symmetry
                    .relabelings::<M, _>(&[state], |to| {
                        let ok = if symmetry::is_identity(to) {
                            matches!(ask("", "", || (guard.holds)(state)), Ok(true))
                        } else {
                            matches!(ask("", "", || (guard.holds)(&M::permute(state, to))), Ok(true))
                        };
                        ok.then_some(true)
                    })
                    .unwrap_or(false)
            };
            if hit {
                saw.push(k);
            }
        }
    }

    fn ask_transition<S>(&self, offset: usize, transitions: &[Transition<S>], from: &S, to: &S, saw: &mut Vec<usize>) {
        use std::sync::atomic::Ordering::Relaxed;
        if self.left.load(Relaxed) == 0 {
            return;
        }
        for (k, guard) in transitions.iter().enumerate() {
            let idx = offset + k;
            if !self.seen[idx].load(Relaxed) && !saw.contains(&idx) && matches!(ask("", "", || (guard.holds)(from, to)), Ok(true)) {
                saw.push(idx);
            }
        }
    }

    fn note(&self, saw: &[usize]) {
        use std::sync::atomic::Ordering::Relaxed;
        for &k in saw {
            if !self.seen[k].swap(true, Relaxed) {
                self.left.fetch_sub(1, Relaxed);
            }
        }
    }

    /// Each guard or goal: the claim's name, the guard's text, and whether a state made it true.
    fn all<'a, S>(&'a self, antecedents: &'a [Invariant<S>]) -> impl Iterator<Item = (String, String, bool)> + 'a {
        antecedents.iter().zip(&self.seen).map(|(guard, seen)| {
            let (claim, text) = guard.name.split_once('\u{1f}').unwrap_or((&guard.name, ""));
            (claim.to_owned(), text.to_owned(), seen.load(std::sync::atomic::Ordering::Relaxed))
        })
    }

    fn len(&self) -> usize {
        self.seen.len()
    }

    fn snapshot(&self) -> Vec<bool> {
        use std::sync::atomic::Ordering::Relaxed;
        self.seen.iter().map(|flag| flag.load(Relaxed)).collect()
    }

    fn restore(&self, bits: &[bool]) {
        use std::sync::atomic::Ordering::Relaxed;
        let mut left = 0;
        for (flag, &seen) in self.seen.iter().zip(bits) {
            flag.store(seen, Relaxed);
            if !seen {
                left += 1;
            }
        }
        self.left.store(left, Relaxed);
    }

    fn all_transitions<'a, S>(&'a self, offset: usize, transitions: &'a [Transition<S>]) -> impl Iterator<Item = (String, String, bool)> + 'a {
        transitions.iter().zip(&self.seen[offset..]).map(|(guard, seen)| {
            let (claim, text) = guard.name.split_once('\u{1f}').unwrap_or((&guard.name, ""));
            (claim.to_owned(), text.to_owned(), seen.load(std::sync::atomic::Ordering::Relaxed))
        })
    }
}

/// What a thread asks of each step: the invariants, the guards not yet seen and the two sides of the
/// liveness properties of its state, and the refinements and transitions of both its states.
pub(crate) struct Ask<'a, S> {
    invariants: &'a [Invariant<S>],
    refinements: &'a [Box<dyn Refinement<S>>],
    properties: &'a [LeadsTo<S>],
    persistence: &'a [Invariant<S>],
    antecedents: &'a [Invariant<S>],
    transition_antecedents: &'a [Transition<S>],
    witnessed: &'a Witnessed,
}

impl<S> Clone for Ask<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for Ask<'_, S> {}

/// A bitmap of as many claims as a model makes: one word while they fit, more on the heap past
/// sixty-four, so no number of invariants or property sides keeps a claim off the shares.
#[derive(Clone)]
pub(crate) enum Bits {
    One(u64),
    Many(Box<[u64]>),
}

impl Bits {
    /// Zero bits, wide enough for the `count` of them.
    fn zero(count: usize) -> Self {
        if count <= 64 { Bits::One(0) } else { Bits::Many(vec![0; count.div_ceil(64)].into_boxed_slice()) }
    }

    /// Sets bit `k`, which the `count` given to `zero` covers.
    #[inline]
    fn set(&mut self, k: usize) {
        match self {
            Bits::One(word) => *word |= 1 << k,
            Bits::Many(words) => words[k / 64] |= 1 << (k % 64),
        }
    }

    #[inline]
    fn get(&self, k: usize) -> bool {
        match self {
            Bits::One(word) => word >> k & 1 == 1,
            Bits::Many(words) => words[k / 64] >> (k % 64) & 1 == 1,
        }
    }
}

/// What the invariants say of a state: which hold, and which answered instead of panicking. And
/// whether every refinement and transition allows the step to it.
#[derive(Clone)]
pub(crate) struct Judged {
    allowed: bool,
    /// What `sides` gives for a state that may be new.
    sides: Option<Bits>,
    holds: Bits,
    answered: Bits,
}

impl Judged {
    /// Whether asking the invariants again, as the search does, would find nothing.
    fn clean(&self, asked: &[Asked]) -> bool {
        asked.iter().enumerate().all(|(k, asked)| match asked {
            Asked::Nothing => true,
            Asked::Panics => self.answered.get(k),
            Asked::All => self.holds.get(k),
        })
    }
}

fn check_refinements<M: Model>(refinements: &[Box<dyn Refinement<M::State>>], symmetry: &Symmetry, from: &M::State, to: &M::State) -> bool {
    refinements.iter().all(|r| {
        if symmetry.is_none() || !M::tells_apart(r.name()) {
            matches!(ask(r.noun(), r.name(), || r.check_step(from, to)), Ok(Ok(())))
        } else {
            symmetry
                .relabelings::<M, _>(&[from, to], |perm| {
                    let res = ask(r.noun(), r.name(), || r.check_step(&M::permute(from, perm), &M::permute(to, perm)));
                    (!matches!(res, Ok(Ok(())))).then_some(false)
                })
                .unwrap_or(true)
        }
    })
}

fn judge<M: Model>(claims: Ask<'_, M::State>, symmetry: &Symmetry, state: &M::State, may_be_new: bool, allowed: bool) -> Judged {
    let sides = if may_be_new { sides(claims.properties, claims.persistence, state) } else { None };
    let mut judged = Judged { allowed, sides, holds: Bits::zero(claims.invariants.len()), answered: Bits::zero(claims.invariants.len()) };
    for (k, invariant) in claims.invariants.iter().enumerate() {
        if symmetry.is_none() || !M::tells_apart(&invariant.name) {
            if let Ok(holds) = ask("invariant", &invariant.name, || (invariant.holds)(state)) {
                judged.answered.set(k);
                if holds {
                    judged.holds.set(k);
                }
            }
        } else {
            let res = symmetry.relabelings::<M, _>(&[state], |perm| {
                let r = if symmetry::is_identity(perm) {
                    ask("invariant", &invariant.name, || (invariant.holds)(state))
                } else {
                    ask("invariant", &invariant.name, || (invariant.holds)(&M::permute(state, perm)))
                };
                (!matches!(r, Ok(true))).then_some(r)
            });
            match res {
                None => {
                    judged.answered.set(k);
                    judged.holds.set(k);
                }
                Some(Ok(false)) => {
                    judged.answered.set(k);
                }
                Some(Err(_)) | Some(Ok(true)) => {}
            }
        }
    }
    judged
}

/// Both sides of each property in a state, and then what is to hold for ever, from the low bit up.
/// None if one of them panics.
fn sides<S>(properties: &[LeadsTo<S>], persistence: &[Invariant<S>], state: &S) -> Option<Bits> {
    let both = properties.iter().flat_map(|property| [(&property.name, &property.p), (&property.name, &property.q)]);
    let all = both.chain(persistence.iter().map(|property| (&property.name, &property.holds)));
    let mut words = Bits::zero(2 * properties.len() + persistence.len());
    for (k, (name, holds)) in all.enumerate() {
        if ask("property", name, || holds(state)).ok()? {
            words.set(k);
        }
    }
    Some(words)
}

pub(crate) struct Event<S> {
    pid: usize,
    choice: usize,
    /// The first race on a weak access that the step made.
    race: Option<String>,
    what: What<S>,
}

pub(crate) enum What<S> {
    Ran(Ran<S>),
    Stopped(Status),
    StepLimit,
    Panic { message: String, choices: Vec<usize> },
}

/// A step's state as kept, its state before relabeling when a refinement needs it, its
/// fingerprints and packed row, and what fairness reads.
pub(crate) struct Ran<S> {
    /// Only when the search needs it: else the packed row says it all.
    next: Option<Box<S>>,
    raw: Option<Box<S>>,
    /// What the invariants say of it, asked by the thread that took the step.
    judged: Option<Judged>,
    /// None if the state has a root, as its tree then says them.
    prints: Option<(u64, u64)>,
    /// The state's root, for a model that writes rows and a row that fits, and its number if the search
    /// had come to it.
    root: Option<tree::Root>,
    known: Option<u32>,
    sender: u16,
    spurious: bool,
}

/// Takes steps of processes in `mask` from `state`, up to `WIDE`, and adds what they did to `steps`.
/// Returns `(rest, reduced_mask)` where `reduced_mask` is non-zero when stubborn-set POR skipped actions.
fn expand<M: Model>(
    state: &M::State, from: Option<&tree::Read>, hand: &Hand<'_, M::State>, (claims, mut tree): (Option<Ask<'_, M::State>>, Option<&mut tree::Reading<'_>>),
    start: Option<Rest>, mask: u64, steps: &mut Steps<M::State>,
) -> (Option<Rest>, u64) {
    let Steps { events, saw, words, spare } = steps;
    let wide = events.len() + WIDE;
    let n = hand.processes;
    let all_mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut memo: Vec<Option<Result<Vec<M::State>, String>>> = Vec::new();
    // All next states where the model makes them at once, or the message of the panic.
    let compute_steps = |pid: usize| -> Result<Option<Vec<M::State>>, String> {
        // As `ask`: a fault is the answer, and a backstop catch reads a real panic's message.
        let all = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| M::steps(state, pid)));
        if faulted() {
            return Err(take_fault().unwrap_or_default());
        }
        match all {
            Ok(all) => Ok(all),
            Err(_) => Err(PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default()),
        }
    };
    let mut selected = mask & all_mask;
    let mut reduced = 0u64;
    if start.is_none() && mask == u64::MAX && (2..=64).contains(&n) {
        if let Some(por) = hand.por {
            memo.resize_with(n, || None);
            let mut best: Option<u64> = None;
            let mut aborted = false;
            'seeds: for seed in 0..n {
                if (por.visible >> seed) & 1 != 0 || (por.conflicts[seed] & all_mask) == all_mask {
                    continue;
                }
                let mut in_s = 1u64 << seed;
                let mut queue = in_s;
                let mut has_enabled = false;
                let mut valid = true;
                while queue != 0 {
                    let pid = queue.trailing_zeros() as usize;
                    queue &= queue - 1;
                    if memo[pid].is_none() {
                        match compute_steps(pid) {
                            Ok(Some(all)) => memo[pid] = Some(Ok(all)),
                            Ok(None) => {
                                aborted = true;
                                break 'seeds;
                            }
                            Err(e) => {
                                memo[pid] = Some(Err(e));
                                aborted = true;
                                break 'seeds;
                            }
                        }
                    }
                    let enabled = match memo[pid].as_ref().unwrap() {
                        Ok(all) => !all.is_empty(),
                        Err(_) => {
                            aborted = true;
                            break 'seeds;
                        }
                    };
                    let add = if enabled {
                        has_enabled = true;
                        if (por.visible >> pid) & 1 != 0 {
                            valid = false;
                            break;
                        }
                        por.conflicts[pid] & all_mask
                    } else {
                        por.enablers[pid] & all_mask
                    };
                    let fresh = add & !in_s;
                    in_s |= fresh;
                    queue |= fresh;
                    if in_s == all_mask {
                        valid = false;
                        break;
                    }
                }
                if valid && has_enabled && best.is_none_or(|b| in_s.count_ones() < b.count_ones()) {
                    best = Some(in_s);
                }
            }
            if !aborted {
                if let Some(ample) = best {
                    selected = ample;
                    reduced = ample;
                }
            }
        }
    }
    let (first, mut start) = match start {
        Some(Rest { pid, choice, prefix }) => (pid, Some((choice, prefix))),
        None => (0, None),
    };
    for pid in first..n {
        if (selected >> pid) & 1 == 0 {
            continue;
        }
        let (mut choice, prefix) = start.take().unwrap_or((0, Vec::new()));
        // A spec makes every step of an action at once. They are read where they lie, as a step
        // whose tree the tree already has, and whose invariants hold, needs no state of its own.
        let all = if let Some(cached) = memo.get_mut(pid).and_then(Option::take) {
            cached.map(Some)
        } else {
            compute_steps(pid)
        };
        match all {
            Ok(Some(all)) => {
                let sender = if M::is_strong(pid) { STRONG_PROCESS } else { NO_SENDER };
                if all.is_empty() && choice == 0 {
                    if events.len() >= wide {
                        return (Some(Rest { pid, choice, prefix: Vec::new() }), reduced);
                    }
                    events.push(Some(Event { pid, choice, race: crate::hb::take(), what: What::Stopped(Status::Blocked) }));
                }
                for next in all.iter().skip(choice) {
                    if events.len() >= wide {
                        return (Some(Rest { pid, choice, prefix: Vec::new() }), reduced);
                    }
                    let race = crate::hb::take();
                    let what = What::Ran(ran::<M>(state, Stepped::Lent(next), (sender, false), from, hand, claims, (words, tree.as_deref_mut(), saw)).0);
                    events.push(Some(Event { pid, choice, race, what }));
                    choice += 1;
                }
            }
            Err(message) => {
                if choice == 0 {
                    let what = What::Panic { message, choices: Vec::new() };
                    events.push(Some(Event { pid, choice, race: crate::hb::take(), what }));
                }
            }
            Ok(None) => {
                let mut steps = Successors::<M> { state, pid, prefix: Some(prefix), spare: spare.take() };
                loop {
                    if events.len() >= wide {
                        match steps.prefix.take() {
                            Some(prefix) => return (Some(Rest { pid, choice, prefix }), reduced),
                            None => break,
                        }
                    }
                    let Some(stepped) = steps.next() else { break };
                    let race = crate::hb::take();
                    let what = match stepped {
                        Ok(Step::Ran(Successor { state: next, sender, spurious })) => {
                            let (ran, done) = ran::<M>(state, Stepped::Own(next), (sender, spurious), from, hand, claims, (words, tree.as_deref_mut(), saw));
                            steps.spare = done;
                            What::Ran(ran)
                        }
                        Ok(Step::Stopped(status)) => What::Stopped(status),
                        Err(StepError::StepLimit) => What::StepLimit,
                        Err(StepError::Panic { message, choices }) => What::Panic { message, choices },
                    };
                    events.push(Some(Event { pid, choice, race, what }));
                    choice += 1;
                }
                *spare = steps.spare;
            }
        }
    }
    (None, reduced)
}

/// The state after a step. A spec keeps its own.
enum Stepped<'a, S> {
    Lent(&'a S),
    Own(Box<S>),
}

impl<S> std::ops::Deref for Stepped<'_, S> {
    type Target = S;
    fn deref(&self) -> &S {
        match self {
            Stepped::Lent(state) => state,
            Stepped::Own(state) => state,
        }
    }
}

impl<S: Clone> Stepped<'_, S> {
    fn into_box(self) -> Box<S> {
        match self {
            Stepped::Lent(state) => Box::new(state.clone()),
            Stepped::Own(state) => state,
        }
    }
}

/// What a step that ran hands on: its tree as far as the tree has it, its fingerprints, what the
/// claims say of it, and its state only where the search will need it. Else the state is given back.
fn ran<M: Model>(
    state: &M::State, next: Stepped<'_, M::State>, (sender, spurious): (u16, bool), from: Option<&tree::Read>, hand: &Hand<'_, M::State>,
    claims: Option<Ask<'_, M::State>>, (words, tree, saw): (&mut Vec<u64>, Option<&mut tree::Reading<'_>>, &mut Vec<usize>),
) -> (Ran<M::State>, Option<Box<M::State>>) {
    let (allowed, raw) = match claims {
        Some(claims) => {
            let allowed = check_refinements::<M>(claims.refinements, hand.symmetry, state, &*next);
            let raw = (hand.raw && !allowed).then(|| Box::new((*next).clone()));
            (Some(allowed), raw)
        }
        None => (None, hand.raw.then(|| Box::new((*next).clone()))),
    };
    let next = if M::has_normal() {
        Stepped::Own(Box::new(M::normalize(*next.into_box())))
    } else {
        next
    };
    let next = if hand.symmetry.is_none() { next } else { Stepped::Own(Box::new(hand.symmetry.canonical::<M>(*next.into_box()).0)) };
    let (root, known, prints) = match hand.rows {
        None => (None, None, Some(fingerprint_pair(&*next))),
        Some(rows) => {
            words.clear();
            rows.encode(&next, words);
            match tree.and_then(|tree| tree.add(words, from)) {
                Some(tree::Added { root, known, exact }) => (Some(root), known, (!exact && known.is_none()).then(|| tree::prints(words))),
                None => (None, None, Some(tree::prints(words))),
            }
        }
    };
    let judged = claims.map(|claims| {
        claims.witnessed.ask_sym::<M>(claims.antecedents, &*next, hand.symmetry, saw);
        claims.witnessed.ask_transition(claims.antecedents.len(), claims.transition_antecedents, state, &*next, saw);
        judge::<M>(claims, hand.symmetry, &next, known.is_none(), allowed.unwrap())
    });
    let (next, done) = match next {
        next if hand.states && known.is_none() || judged.is_none() || root.is_none() => (Some(next.into_box()), None),
        Stepped::Own(next) => (None, Some(next)),
        Stepped::Lent(_) => (None, None),
    };
    (Ran { next, raw, judged, prints, root, known, sender, spurious }, done)
}

pub(crate) fn successors<'a, M: Model + 'a>(
    state: &'a M::State, pid: usize,
) -> impl Iterator<Item = Result<Step<M::State>, StepError>> + 'a {
    Successors::<M> { state, pid, prefix: Some(Vec::new()), spare: None }
}

// Approximate the space for a full snapshot, including heap-backed data.
// This controls eviction only. It never participates in state equality.
#[derive(Default)]
struct StateSize(usize);

impl Hasher for StateSize {
    fn finish(&self) -> u64 { self.0 as u64 }
    fn write(&mut self, bytes: &[u8]) { self.0 = self.0.saturating_add(bytes.len()); }
}

/// The state the recorded `choice` of `pid` reaches from `state`, or None when the steps do not
/// replay from what the search kept: the model kept state the checker cannot see.
fn replay_choice<M: Model>(state: &M::State, pid: usize, choice: usize) -> Option<M::State> {
    let step = successors::<M>(state, pid).nth(choice);
    // Replay must not report a race on the next real edge.
    crate::hb::take();
    let Some(Ok(Step::Ran(next))) = step else { return None };
    Some(*next.state)
}

struct Explorer<M: Model> {
    name: String,
    processes: usize,
    invariants: Vec<Invariant<M::State>>,
    antecedents: Vec<Invariant<M::State>>,
    transition_antecedents: Vec<Transition<M::State>>,
    witnessed: Arc<Witnessed>,
    properties: Vec<LeadsTo<M::State>>,
    refinements: Vec<Box<dyn Refinement<M::State>>>,
    persistence: Vec<Invariant<M::State>>,
    constraints: Vec<Invariant<M::State>>,
    until: Option<Vec<String>>,
    every_failure: bool,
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
    por: Option<PorTable>,
    found: RefCell<Found>,
    /// Set when the steps the search took do not replay from what it kept: the model kept state
    /// the checker cannot see. Shared with the threads that expand states.
    diverged: Diverged,
    asked_invariants: Vec<Asked>,
    asked_refinements: Vec<Asked>,
    again: again::Again<M::State>,
    /// The search ends at this many states.
    limit: usize,
    widths: Widths,
    /// The packed row of each state, for a model that writes rows. Its fingerprints are then those
    /// of the packed row.
    rows: Option<Kept<M::State>>,
    /// Global state count populated after a sharded run completes.
    sharded_states: Option<usize>,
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
        // A component's `leads_to` alone asks for no graph: it is only taken, of the runs that others judge.
        let checks_liveness = properties.iter().any(|p| !relied(&p.name)) || !persistence.is_empty();
        SPLITS_LOCKS.store(checks_liveness, std::sync::atomic::Ordering::Relaxed);
        let liveness = checks_liveness.then(|| Liveness {
            edges: Graph::default(),
            p: vec![Flags::default(); properties.len()],
            q: vec![Flags::default(); properties.len()],
            persistent: vec![Flags::default(); persistence.len()],
            goals_at_rest: vec![true; properties.len()],
            cuts: GoalCuts::new(properties.len()),
            kept: vec![false; properties.len()],
            persistent_at_rest: vec![true; persistence.len()],
            fair: (0..processes).filter(|&p| M::is_fair(p)).fold(0, |mask, p| mask | 1 << p),
        });
        let spill_budget = history.spill_budget();
        Explorer {
            name: name.to_string(),
            processes,
            asked_invariants: Vec::new(),
            asked_refinements: Vec::new(),
            diverged: diverged(),
            again: again::Again::new(),
            limit: options.max_states,
            until: options.until.clone(),
            every_failure: options.every_failure,
            widths: Widths::default(),
            invariants: M::invariants(),
            antecedents: M::antecedents(),
            transition_antecedents: M::transition_antecedents(),
            witnessed: Arc::new(Witnessed::new(M::antecedents().len() + M::transition_antecedents().len())),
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
            por: if options.por && options.shard.is_none() && !checks_liveness && M::refinements().is_empty() { M::stubborn_table() } else { None },
            found: RefCell::default(),
            sharded_states: None,
            rows: Self::writes_rows().map(|(rows, width)| {
                // A budget of its own bounds the tree too: half of it, so that the tree and the
                // discovery log that takes over once the tree is full stay within one and a half
                // budgets. Without the tree, states are replayed in this thread alone.
                let (may_take, give_back_fn) = match tree_budget() {
                    None => (memory::has_room_for as fn(u64) -> bool, (|_| {}) as fn(u64)),
                    Some(bytes) => {
                        memory::budget_tree(bytes / 2);
                        (memory::tree_may_take as fn(u64) -> bool, memory::tree_gave_back as fn(u64))
                    }
                };
                let tree = match spill_budget {
                    Some(budget) => tree::Tree::with_spill(width, may_take, give_back_fn, budget),
                    None => tree::Tree::new(width, may_take),
                };
                Kept { rows, tree: Arc::new(tree::Shared::new(tree)) }
            }),
        }
    }

    fn total_states(&self) -> usize {
        self.sharded_states.unwrap_or_else(|| self.history.len())
    }

    /// Whether the model writes its states as rows that read back the same, which the initial state
    /// is asked to show. `DANGER_STATE_ROWS=0` turns rows off.
    fn writes_rows() -> Option<(rows::Rows<M::State>, usize)> {
        if std::env::var_os("DANGER_STATE_ROWS").is_some_and(|v| v == "0") {
            return None;
        }
        let rows = M::rows()?;
        let init = if M::has_normal() { M::normalize(M::init()) } else { M::init() };
        let mut words = Vec::new();
        rows.encode(&init, &mut words);
        let width = words.len();
        rows.decode(&words).is_some_and(|back| back == init).then_some((rows, width))
    }

    /// The fingerprints of a state.
    fn fingerprints(&self, state: &M::State) -> (u64, u64) {
        match &self.rows {
            None => fingerprint_pair(state),
            Some(kept) => {
                let mut words = Vec::new();
                kept.rows.encode(state, &mut words);
                tree::prints(&words)
            }
        }
    }

    /// Keeps the packed row of the state just admitted, or else the state itself among the recent ones.
    fn keep(&mut self, state: Option<Box<M::State>>, root: Option<tree::Root>, step: (usize, usize, usize), prints: (u64, u64), cursor: usize) -> io::Result<()> {
        if let (Some(kept), Some(root)) = (&mut self.rows, root) {
            if u32::try_from(self.history.len() - 1).ok().is_some_and(|id| kept.tree.admit_root(id, root)) {
                return Ok(());
            }
        }
        self.keep_fallback(state, root, step, prints, cursor)
    }

    fn keep_fallback(&mut self, state: Option<Box<M::State>>, root: Option<tree::Root>, step: (usize, usize, usize), prints: (u64, u64), cursor: usize) -> io::Result<()> {
        if let Some(err) = self.rows.as_ref().and_then(|kept| kept.tree.read().spill_error()) {
            return Err(io::Error::other(err));
        }
        // From here on the log finds states by their fingerprints.
        let prints = root.and_then(|root| self.prints_of(root)).unwrap_or(prints);
        self.fatten(Some(prints))?;
        let state = match state {
            Some(state) => state,
            None => self.stepped(step.0, step.1, step.2)?,
        };
        self.remember(*state, cursor)
    }

    /// The fingerprints of the state whose tree has this root.
    fn prints_of(&self, root: tree::Root) -> Option<(u64, u64)> {
        let kept = self.rows.as_ref()?;
        let read = kept.tree.read().read_root(root);
        if read.is_none() {
            self.diverged.store(true, Ordering::Relaxed);
        }
        Some(read?.prints())
    }

    /// Goes on with a tree that shares more nodes, once the search has many states and has learned from the
    /// first of them which words of a row change together. It gives every state a root in the new tree. States
    /// keep their numbers, so nothing else of the search changes. True if there is a new tree.
    fn reorder(&mut self, learning: &mut Learning, threads: usize) -> bool {
        let Some(kept) = self.rows.as_mut() else { return false };
        let (count, stopped) = {
            let tree = kept.tree.read();
            (tree.root_count(), tree.has_spilled() || !tree.is_exact())
        };
        if stopped {
            *learning = Learning::Over;
            return false;
        }
        if count != self.history.len() {
            return false;
        }
        let order = match std::mem::replace(learning, Learning::Over) {
            Learning::Waits if count < LEARN_AT => {
                *learning = Learning::Waits;
                return false;
            }
            Learning::Waits => {
                let tree = Arc::clone(&kept.tree);
                let sample = count.min(LEARN_FROM);
                let learn = move || tree.better_order(sample);
                if threads > 1 {
                    *learning = std::thread::Builder::new().spawn(learn).map_or(Learning::Over, Learning::Runs);
                    return false;
                }
                learn()
            }
            Learning::Runs(thread) if !thread.is_finished() => {
                *learning = Learning::Runs(thread);
                return false;
            }
            Learning::Runs(thread) => thread.join().ok().flatten(),
            Learning::Over => return false,
        };
        let Some(tree) = order.and_then(|order| kept.tree.reordered(order, threads)) else { return false };
        let old = std::mem::replace(&mut kept.tree, Arc::new(tree));
        old.read().give_back();
        true
    }

    /// Gives the steps of a share that was out while the tree changed their roots in the new one.
    fn adopt(&self, share: &mut Share<M::State>) {
        let (Some(old), Some(kept)) = (share.tree.take(), &self.rows) else { return };
        if Arc::ptr_eq(&old, &kept.tree) {
            return;
        }
        let old = old.read();
        let mut room = tree::Room::default();
        let mut new = kept.tree.reading(&mut room);
        for event in share.steps.events.iter_mut().flatten() {
            let What::Ran(ran) = &mut event.what else { continue };
            // A state that the search had come to has the same number as before.
            let Some(root) = ran.root.filter(|_| ran.known.is_none()) else { continue };
            let Some(read) = old.read_root(root) else {
                self.diverged.store(true, Ordering::Relaxed);
                break;
            };
            match new.add(read.words(), None) {
                Some(added) => (ran.root, ran.known) = (Some(added.root), added.known),
                None => (ran.root, ran.prints) = (None, Some(read.prints())),
            }
        }
    }

    /// Gives a lean discovery log the fingerprints of each state, summed from its tree, once a state
    /// has no tree; `last` is the fingerprints of the newest state when it has none.
    #[inline(never)]
    fn fatten(&mut self, last: Option<(u64, u64)>) -> io::Result<()> {
        let (Some(kept), true) = (&self.rows, self.history.is_lean()) else { return Ok(()) };
        self.history.fatten(|id| match u32::try_from(id).ok().and_then(|id| kept.tree.read().read_state(id)) {
            Some(read) => read.prints(),
            None => last.expect("only the newest state has no tree"),
        })
    }

    fn common(&self) -> Common<M::State> {
        Common {
            rows: self.rows.as_ref().map(|kept| kept.rows.clone()),
            symmetry: self.symmetry.clone(),
            por: self.por.clone(),
            processes: self.processes,
            raw: (!self.symmetry.is_none() || M::has_normal()) && !self.refinements.is_empty(),
            // The sides of every property fit a bitmap of any width, so the shares need no states
            // for them, and the states themselves stay where the tree and the log have them: the
            // thread that decides reads one only where a claim of it needs one.
            states: false,
            here: false,
            live: self.liveness.is_some(),
            witnessed: Arc::clone(&self.witnessed),
            diverged: Arc::clone(&self.diverged),
        }
    }

    /// The steps of a state without a tree, or the next steps of one wider than `WIDE`, taken in this
    /// thread. The claims the shares settle are settled here too, so a state admitted from these
    /// steps needs no claim asked again; the sharded search, which asks its claims itself, passes None.
    fn expand_here(&self, state: &M::State, from: Option<Rest>, steps: &mut Steps<M::State>, claims: Option<Ask<'_, M::State>>) -> (Option<Rest>, u64) {
        let mut room = tree::Room::default();
        let mut tree = self.rows.as_ref().map(|kept| kept.tree.reading(&mut room));
        let hand = Hand {
            rows: self.rows.as_ref().map(|kept| &kept.rows),
            symmetry: &self.symmetry,
            por: self.por.as_ref(),
            processes: self.processes,
            raw: (!self.symmetry.is_none() || M::has_normal()) && !self.refinements.is_empty(),
            states: false,
        };
        expand::<M>(state, None, &hand, (claims, tree.as_mut()), from, u64::MAX, steps)
    }

    /// Expands the processes omitted by a reduced stubborn set when the cycle proviso triggers.
    fn expand_remaining(&self, state: &M::State, skip_mask: u64, steps: &mut Steps<M::State>, claims: Option<Ask<'_, M::State>>) -> Option<Rest> {
        let mut room = tree::Room::default();
        let mut tree = self.rows.as_ref().map(|kept| kept.tree.reading(&mut room));
        let hand = Hand {
            rows: self.rows.as_ref().map(|kept| &kept.rows),
            symmetry: &self.symmetry,
            por: None,
            processes: self.processes,
            raw: (!self.symmetry.is_none() || M::has_normal()) && !self.refinements.is_empty(),
            states: false,
        };
        expand::<M>(state, None, &hand, (claims, tree.as_mut()), None, !skip_mask, steps).0
    }

    /// The next states to hand out, from `first` on: from the row tree while available, or else as cloned
    /// `Send` states when `M::send_state()` is `Some` (or the row tree is full).
    fn share(&mut self, first: usize, current: usize, threads: usize, share: &mut Share<M::State>) -> io::Result<bool> {
        if let Some(kept) = &self.rows {
            let root_len = kept.tree.read().root_count();
            if root_len > first {
                let left = root_len.min(self.history.len()).min(current + AHEAD * threads).saturating_sub(first);
                let count = left.min(if left >= threads * MOST { MOST } else { SHARE });
                if count == 0 || count < SHARE && first > current {
                    return Ok(false);
                }
                for id in first..first + count {
                    if self.again.wants(id) {
                        let state = self.state(id)?;
                        if id == 0 || matches!(first_broken("constraint", &self.constraints, &state), Ok(None)) {
                            self.again.note::<M>(&state, id, self.processes, &self.invariants);
                        }
                    }
                }
                let kept = self.rows.as_ref().expect("the rows are still there");
                share.first = first;
                share.tree = Some(Arc::clone(&kept.tree));
                share.root_count = count;
                share.raw_states.clear();
                return Ok(true);
            }
        }
        if M::send_state().is_none() && self.rows.is_none() {
            return Ok(false);
        }
        let left = self.history.len().min(current + AHEAD * threads).saturating_sub(first);
        let count = left.min(if left >= threads * MOST { MOST } else { SHARE });
        if count == 0 || count < SHARE && first > current {
            return Ok(false);
        }
        share.first = first;
        share.tree = None;
        share.root_count = 0;
        share.raw_states.clear();
        for id in first..first + count {
            let state = self.state(id)?;
            if self.again.wants(id)
                && (id == 0 || matches!(first_broken("constraint", &self.constraints, &state), Ok(None)))
            {
                self.again.note::<M>(&state, id, self.processes, &self.invariants);
            }
            share.raw_states.push(Box::new((*state).clone()));
        }
        Ok(true)
    }

    /// The memory that the search keeps of the states it has seen: the discovery log, the tree, and
    /// the roots with their index.
    fn kept_bytes(&self) -> (usize, usize, usize) {
        let (tree, index) = self.rows.as_ref().map_or((0, 0), |kept| {
            let tree = kept.tree.read();
            (tree.bytes(), tree.root_bytes())
        });
        (self.history.bytes(), tree, index)
    }

    /// The state of a step that the search kept only as its tree.
    fn stepped(&self, current: usize, pid: usize, choice: usize) -> io::Result<Box<M::State>> {
        let from = match self.state(current) {
            Ok(from) => from,
            Err(why) => {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(why);
            }
        };
        let Some(next) = replay_choice::<M>(&from, pid, choice) else {
            self.diverged.store(true, Ordering::Relaxed);
            return Err(io::Error::other("the same steps from the same states do not always end the same"));
        };
        Ok(Box::new(self.canonical(next).0))
    }

    /// Records the claim that the lines just printed show to be broken.
    fn broke(&mut self, kind: Kind, id: &str, line: Option<u32>, reason: String) {
        let found = self.found.get_mut();
        // `--until` too: a claim it names that the search cannot reach, such as a liveness property
        // of a state space without end, must not keep the search going for ever. The claims it
        // names are what the caller came for, so it searches ten times as far for them.
        if found.broken.is_empty() && !self.every_failure {
            let past = if self.until.is_some() {
                self.history.len().saturating_mul(4).max(PAST_FAILURE * 10)
            } else {
                self.history.len().saturating_mul(2).max(PAST_FAILURE)
            };
            self.limit = self.limit.min(past);
        }
        found.broke(kind, id, line, reason);
    }

    /// Whether the search has found what `--until` asked of it.
    fn found_enough(&self) -> bool {
        let Some(sought) = &self.until else { return false };
        let found = self.found.borrow();
        if self.every_failure {
            return !sought.is_empty() && sought.iter().all(|id| found.has(id));
        }
        found.broken.first().is_some_and(|first| !sought.contains(&first.id) || sought.iter().all(|id| found.has(id)))
    }

    fn knows(&self, id: &str) -> bool {
        self.found.borrow().has(id)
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

    /// The same, from what a thread found with [`sides`].
    fn record_sides(&mut self, sides: &Bits) {
        let Some(live) = &mut self.liveness else { return };
        let n = live.p.len();
        for k in 0..n {
            live.p[k].push(sides.get(2 * k));
            live.q[k].push(sides.get(2 * k + 1));
        }
        for (k, flags) in live.persistent.iter_mut().enumerate() {
            flags.push(sides.get(2 * n + k));
        }
    }

    fn unanswered(&mut self, why: &Unanswered, at: usize, last: Option<LastStep>) -> io::Result<()> {
        let kind = if is_overflow(&why.message) { Kind::Overflow } else { Kind::Panic };
        self.found.get_mut().panicked(&why.name, kind);
        if self.knows(kind.slug()) {
            return Ok(());
        }
        why.print();
        self.print_shown(at, last, &|a, b| {
            let on_state = self.invariants.iter().filter(|i| i.name == why.name && why.kind == "invariant")
                .any(|i| ask("", "", || (i.holds)(b)).is_err());
            on_state || !["invariant", "transition", "refinement"].contains(&why.kind)
                || self.refinements.iter().filter(|r| r.name() == why.name).any(|r| ask("", "", || r.check_step(a, b)).is_err())
        })?;
        self.broke(kind, kind.slug(), None, format!("{} `{}` panicked instead of being true or false: {}", why.kind, why.name, why.message));
        Ok(())
    }

    /// Asks every invariant about a state that was just admitted.
    fn ask_invariants(&mut self, state: &M::State, id: usize, transitions: u64) -> io::Result<()> {
        let mut saw = Vec::new();
        self.witnessed.ask(&self.antecedents, state, &mut saw);
        self.witnessed.note(&saw);
        for k in 0..self.invariants.len() {
            while self.asked_invariants[k] != Asked::Nothing {
                match self.breaks(k, state) {
                    Ok(false) => break,
                    Ok(true) => {
                        self.asked_invariants[k] = Asked::Panics;
                        let broken = &self.invariants[k];
                        let name = broken.name.clone();
                        if self.knows(&name) {
                            continue;
                        }
                        if id == 0 {
                            words::false_at_first(&name);
                        } else {
                            words::invariant(&name, self.history.len(), transitions);
                        }
                        self.print_shown(id, None, &|_, s| !matches!(ask("", "", || (broken.holds)(s)), Ok(true)))?;
                        let why = if id == 0 {
                            "it is false before any process moves"
                        } else {
                            words::invariant_end(&name);
                            "a run reaches a state in which it is false"
                        };
                        self.broke(Kind::Invariant, &name, None, why.into());
                    }
                    Err(why) => {
                        self.asked_invariants[k] = Asked::Nothing;
                        self.unanswered(&why, id, None)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Asks every refinement and transition about a step.
    fn ask_refinements(&mut self, state: &M::State, next: &M::State, current: usize, last: LastStep) -> io::Result<()> {
        let mut saw = Vec::new();
        self.witnessed.ask_transition(self.antecedents.len(), &self.transition_antecedents, state, next, &mut saw);
        self.witnessed.note(&saw);
        for k in 0..self.refinements.len() {
            while self.asked_refinements[k] != Asked::Nothing {
                match self.refined(k, state, next) {
                    Ok(Ok(())) => break,
                    Ok(Err(why)) => {
                        self.asked_refinements[k] = Asked::Panics;
                        let refinement = &self.refinements[k];
                        let (name, claim) = (refinement.name().to_owned(), refinement.claim());
                        if self.knows(&name) {
                            continue;
                        }
                        let rejects = |a: &M::State, b: &M::State| !matches!(ask("", "", || refinement.check_step(a, b)), Ok(Ok(())));
                        let from = M::location(state, last.0);
                        words::step(refinement.kind(), &name, &why, &self.shown_name(current, Some(last), last.0, &rejects)?, &from);
                        self.print_shown(current, Some(last), &rejects)?;
                        words::step_end(&name);
                        self.broke(claim, &name, line_of(&from), why);
                    }
                    Err(why) => {
                        self.asked_refinements[k] = Asked::Nothing;
                        self.unanswered(&why, current, Some(last))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The words that keep growing along the deepest runs that the search has come to.
    fn growing(&self) -> io::Result<Vec<Growing>> {
        const DEEPEST: usize = 1 << 20;
        const SHORTEST: usize = 24;
        let last = (self.history.len() - 1).min(DEEPEST);
        let deepest = self.history.moves(last)?;
        if deepest.len() < SHORTEST {
            return Ok(Vec::new());
        }
        // Of words that grow side by side each leads in other runs. All of these together take about
        // as many steps as one run may.
        let more = (DEEPEST / 16 / deepest.len()).min(48);
        let mut runs = Vec::new();
        for k in 0..=more {
            let path = if k == 0 { deepest.clone() } else { self.history.moves(last - last / 4 * k / more)? };
            let mut points = vec![M::describe(&M::init())];
            self.replay(&path, &mut |number, state| {
                while points.len() < 5 && number == path.len() * points.len() / 4 {
                    points.push(M::describe(state));
                }
            });
            if points.len() == 5 {
                runs.push(points);
            }
        }
        // A short run may go one way by chance.
        let steady = deepest.len() >= 64 && self.widths.steady(self.history.len());
        Ok(growing(&runs, steady, self.history.len()))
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
        let state = if M::has_normal() { M::normalize(state) } else { state };
        if self.symmetry.is_none() { (state, Vec::new()) } else { self.symmetry.canonical::<M>(state) }
    }

    /// Whether the invariant is false, and was not before, in the state or in one that relabels it.
    fn breaks(&self, k: usize, state: &M::State) -> Result<bool, Unanswered> {
        let invariant = &self.invariants[k];
        let matters = self.asked_invariants[k] == Asked::All;
        let fails = |s: &M::State| Ok(!ask("invariant", &invariant.name, || (invariant.holds)(s))? && matters);
        if self.symmetry.is_none() || !M::tells_apart(&invariant.name) {
            return fails(state);
        }
        let answer = self.symmetry.relabelings::<M, _>(&[state], |to| {
            let answer = if symmetry::is_identity(to) { fails(state) } else { fails(&M::permute(state, to)) };
            (!matches!(answer, Ok(false))).then_some(answer)
        });
        answer.unwrap_or(Ok(false))
    }

    /// What a refinement or `transition` says about a step, in each way to relabel it.
    fn refined(&self, k: usize, from: &M::State, to_state: &M::State) -> Result<Result<(), String>, Unanswered> {
        let refinement = &*self.refinements[k];
        let matters = self.asked_refinements[k] == Asked::All;
        let check = |a: &M::State, b: &M::State| {
            let answer = ask(refinement.noun(), refinement.name(), || refinement.check_step(a, b))?;
            Ok(if matters { answer } else { Ok(()) })
        };
        if self.symmetry.is_none() || !M::tells_apart(refinement.name()) {
            return check(from, to_state);
        }
        let answer = self.symmetry.relabelings::<M, _>(&[from, to_state], |to| {
            let answer = check(&M::permute(from, to), &M::permute(to_state, to));
            (!matches!(answer, Ok(Ok(())))).then_some(answer)
        });
        answer.unwrap_or(Ok(Ok(())))
    }

    /// Takes the steps again, and shows each state with the number of steps to it.
    fn replay(&self, path: &[(usize, usize)], show: &mut dyn FnMut(usize, &M::State)) -> M::State {
        let mut state = self.canonical(M::init()).0;
        for (number, &(pid, choice)) in path.iter().enumerate() {
            if choice == 0 {
                // No previous alternatives to enumerate. The intermediate
                // state is private to this replay, so step it in place.
                let mut oracle = Oracle::new(Vec::new());
                let ran = M::step(&mut state, pid, &mut oracle);
                crate::hb::take();
                if take_fault().is_some() || oracle.invalid_choice() || oracle.ran_out() || !matches!(ran, Status::Ran) {
                    self.diverged.store(true, Ordering::Relaxed);
                    return state;
                }
            } else {
                let Some(next) = replay_choice::<M>(&state, pid, choice) else {
                    self.diverged.store(true, Ordering::Relaxed);
                    return state;
                };
                state = next;
            }
            state = self.canonical(state).0;
            show(number + 1, &state);
        }
        state
    }

    fn state(&self, id: usize) -> io::Result<Rc<M::State>> {
        if let Some(read) = self.rows.as_ref().and_then(|kept| u32::try_from(id).ok().and_then(|id| kept.tree.read().read_state(id))) {
            let kept = self.rows.as_ref().expect("just read");
            let Some(state) = kept.rows.decode(read.words()) else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            return Ok(Rc::new(state));
        }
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
        let state = self.replay(&self.history.moves(id)?, &mut |_, _| {});
        if self.fingerprints(&state).0 != self.history.record(id)?.hash {
            self.diverged.store(true, Ordering::Relaxed);
            return Err(io::Error::other("the same steps from the same states do not always end the same"));
        }
        Ok(Rc::new(state))
    }

    fn run(&mut self, options: &Options) -> io::Result<Verdict> {
        let end = {
            let end = self.search(options);
            if !self.failed() && matches!(end, Ok(Verdict::Incomplete | Verdict::SlowStorage)) {
                self.found.get_mut().growing = self.growing()?;
            }
            end
        };
        let hidden = if self.diverged.load(Ordering::Relaxed) {
            Some("the same steps from the same states do not always end the same".to_owned())
        } else {
            self.again.differs::<M>(&self.invariants).map(|(who, at)| format!("the step of {who} from {at} does not always end the same from the same state"))
        };
        if let Some(why) = hidden {
            let why = format!("{why}, so it depends on something that is neither `shared` nor `aux` nor a local, such as a file, the environment, a clock or a global of a dependency");
            words::hidden(&why);
            *self.found.get_mut() = Found { hidden: Some(why), ..Found::default() };
            return Ok(Verdict::Hidden);
        }
        if self.found.get_mut().broken.is_empty() {
            return end;
        }
        // What came after the failure takes nothing from it.
        self.found.get_mut().end = Some(end.unwrap_or_else(|error| storage_verdict(&error)));
        Ok(Verdict::Fail)
    }

    fn failed(&self) -> bool {
        !self.found.borrow().broken.is_empty()
    }

    /// Runs the search, with threads that expand states ahead of it once there are enough to share.
    fn search(&mut self, options: &Options) -> io::Result<Verdict> {
        self.search_on(options, threads())
    }

    fn search_on(&mut self, options: &Options, threads: usize) -> io::Result<Verdict> {
        let common = self.common();
        let flow = flow::Flow::new();
        let claims = common.claims::<M>();
        std::thread::scope(|scope| {
            let _ends = flow.ends();
            let start = |count: usize| {
                for _ in 0..count {
                    scope.spawn(|| {
                        let claims = common.claims::<M>();
                        let mut room = tree::Room::default();
                        flow.work(|share| common.expand::<M>(claims.as_ref(), &mut room, share));
                    });
                }
            };
            let mut room = tree::Room::default();
            memory::give_back_blocks_over(1 << 20);
            self.decide(options, threads, claims.as_ref(), &flow, &start, &mut |share| common.expand::<M>(claims.as_ref(), &mut room, share))
        })
    }

    /// Decides every step in breadth-first order: what the shares and the local expansions settled
    /// is taken as settled, and this thread arbitrates only failures and the claims of whole runs.
    /// `start` starts that many threads for `flow`, and `expand` does what they do in this one.
    fn decide(
        &mut self, options: &Options, threads: usize, claims: Option<&Claims<M::State>>, flow: &Shares<M::State>, start: &dyn Fn(usize), expand: &mut Expand<'_, M::State>,
    ) -> io::Result<Verdict> {
        self.asked_invariants = vec![Asked::All; self.invariants.len()];
        self.asked_refinements = vec![Asked::All; self.refinements.len()];
        let named = |all: fn(usize) -> bool| (0..self.processes).filter(|&p| all(p)).map(M::process_name).collect::<Vec<_>>();
        let fair = self.liveness.is_some().then(|| [named(M::is_fair), named(M::is_strong)]);
        let refinements = self.refinements.iter().filter(|r| r.claim() == Kind::Refinement).count();
        let counts = [self.processes, self.invariants.len(), self.properties.len() + self.persistence.len(), refinements];
        let groups: Vec<_> =
            self.symmetry.groups.iter().map(|g| (M::process_name(g.start), M::process_name(g.end - 1), g.len())).collect();
        words::opening(&self.name, counts, fair, &groups);
        let (mut cursor, mut transitions, mut cut) = (0usize, 0u64, 0usize);
        if let Some(resume_path) = &options.resume {
            (cursor, transitions, cut) = checkpoint::load(self, resume_path)?;
            eprintln!("danger: resumed checkpoint {} ({} states, {cursor} expanded)", resume_path.display(), self.history.len());
        } else {
            let init = self.canonical(M::init()).0;
            let (init_fp, init_fp2) = self.fingerprints(&init);
            let init_root = self.rows.as_mut().and_then(|kept| {
                let mut words = Vec::new();
                kept.rows.encode(&init, &mut words);
                kept.tree.add(&words)
            });
            if init_root.is_some() {
                self.history.lean();
            }
            self.admit(init_fp, init_fp2, ROOT, 0, 0)?;
            if let Err(why) = self.record_properties(&init) {
                self.unanswered(&why, 0, None)?;
                return Ok(Verdict::Fail);
            }
            self.ask_invariants(&init, 0, 0)?;
            for k in 0..self.refinements.len() {
                let refinement = &self.refinements[k];
                let (name, claim) = (refinement.name().to_owned(), refinement.claim());
                match ask(refinement.noun(), &name, || refinement.check_init(&init)) {
                    Ok(Ok(())) => {}
                    Ok(Err(why)) => {
                        words::unmapped_at_first(refinement.kind(), &name, &why);
                        self.asked_refinements[k] = Asked::Panics;
                        self.print_trace(0, None)?;
                        self.broke(claim, &name, None, why);
                    }
                    Err(why) => {
                        self.asked_refinements[k] = Asked::Nothing;
                        self.unanswered(&why, 0, None)?;
                    }
                }
            }
            if self.found_enough() {
                return Ok(Verdict::Fail);
            }

            self.keep(Some(Box::new(init)), init_root, (0, 0, 0), (init_fp, init_fp2), 0)?;
        }
        struct Progress {
            cursor: usize,
            transitions: u64,
            cut: usize,
            widths: Widths,
            cuts: Option<GoalCuts>,
            in_row: bool,
        }
        let mut progress = Progress { cursor, transitions, cut, widths: self.widths, cuts: None, in_row: false };
        let result = (|| -> io::Result<Verdict> {
        let begun = Instant::now();
        let show_progress = std::env::var_os("DANGER_CHECK_PROGRESS").is_some();
        // The share whose states are decided now, and those to hand out again.
        let (mut ready, mut spare) = (Share { first: cursor, ..Share::default() }, Vec::new());
        let (mut asked, mut started) = (cursor, threads == 1);
        let mut learning = Learning::Waits;
        let mut tree_arc = self.rows.as_ref().map(|k| Arc::clone(&k.tree));
        let mut tree_read: Option<std::sync::RwLockReadGuard<'_, tree::Tree>> = None;
        while cursor < self.history.len() {
            if self.diverged.load(Ordering::Relaxed) {
                // The steps do not replay from what the search kept; run() answers Hidden.
                return Ok(Verdict::Incomplete);
            }
            let current = cursor;
            progress.cursor = current;
            progress.transitions = transitions;
            progress.cut = cut;
            progress.widths = self.widths;
            progress.cuts = self.liveness.as_ref().map(|l| l.cuts.clone());
            progress.in_row = true;
            self.widths.expand(current, self.history.len());
            cursor += 1;
            if current == ready.first + ready.states.len() {
                tree_read = None;
                if self.reorder(&mut learning, threads) {
                    // The old tree goes with the last share that has it.
                    spare.iter_mut().for_each(|share: &mut Share<M::State>| share.tree = None);
                    tree_arc = self.rows.as_ref().map(|k| Arc::clone(&k.tree));
                }
                asked = asked.max(current);
                // The shares of one round go to the threads a few at a time: each hand-off pays
                // one lock and one wake a fed thread where one `ask` a share paid four lock ops,
                // and the threads still start on the first shares while the search makes the rest.
                let mut batch = Vec::new();
                while asked - current <= AHEAD * threads * 3 / 4 {
                    let mut share: Share<M::State> = spare.pop().unwrap_or_default();
                    if !self.share(asked, current, threads, &mut share)? {
                        spare.push(share);
                        break;
                    }
                    asked += share.len();
                    batch.push(Sent(share));
                    if batch.len() >= threads {
                        flow.ask_all(batch.drain(..));
                    }
                    if !started && asked - current >= 2 * SHARE {
                        start(threads - 1);
                        started = true;
                    }
                }
                flow.ask_all(batch);
                if let Some(Sent(mut expanded)) = flow.take(&mut *expand) {
                    self.adopt(&mut expanded);
                    spare.push(std::mem::replace(&mut ready, expanded));
                } else {
                    if self.again.wants(current) {
                        let state = self.state(current)?;
                        if current == 0 || matches!(first_broken("constraint", &self.constraints, &state), Ok(None)) {
                            self.again.note::<M>(&state, current, self.processes, &self.invariants);
                        }
                    }
                    let state = self.state(current)?;
                    ready.first = current;
                    ready.states.clear();
                    ready.steps.clear();
                    let (rest, reduced) = self.expand_here(&state, None, &mut ready.steps, claims.map(|all| all.ask(&self.witnessed)));
                    ready.states.push(Expansion { state: Some(Box::new((*state).clone())), within: None, rest, reduced, events: ready.steps.events.len(), saw: ready.steps.saw.len() });
                }
            } else if tree_arc.as_ref().is_some_and(|t| t.writer_waiting()) {
                tree_read = None;
            }
            if self.diverged.load(Ordering::Relaxed) {
                // A share that came back short holds fewer states than it covers: deciding it
                // would read past its end. run() answers Hidden.
                return Ok(Verdict::Incomplete);
            }
            let at = current.checked_sub(ready.first).expect("states are decided in the order of their numbers");
            let begun_at = at.checked_sub(1).map_or((0, 0), |before| (ready.states[before].events, ready.states[before].saw));
            let expansion = &mut ready.states[at];
            let mut turn = begun_at.0..expansion.events;
            let (shipped, mut rest, mut reduced, within) = (expansion.state.take(), expansion.rest.take(), expansion.reduced, expansion.within);
            self.witnessed.note(&ready.steps.saw[begun_at.1..expansion.saw]);
            // Where the steps of the states after this one end, and more of a wide one go.
            let end = ready.steps.events.len();
            // The state expanded, read from its row only when it is needed.
            let mut here: Option<Rc<M::State>> = shipped.map(|state| Rc::new(*state));
            macro_rules! here {
                () => {{
                    if here.is_none() {
                        drop(tree_read.take());
                        here = Some(self.state(current)?);
                    }
                    &**here.as_ref().unwrap()
                }};
            }
            let within = match within {
                Some(within) => within,
                None if self.constraints.is_empty() => true,
                None => match first_broken("constraint", &self.constraints, here!()) {
                    Ok(broken) => broken.is_none(),
                    Err(why) => {
                        drop(tree_read.take());
                        self.unanswered(&why, current, None)?;
                        return Ok(Verdict::Fail);
                    }
                },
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
            let mut crashed = false;
            let mut reopen = false;
            loop {
                for event in turn {
                    {
                        let Event { pid, choice, race, what } = ready.steps.events[event].take().expect("each step is decided once");
                        if let Some(race) = race {
                            self.race.get_or_insert((race, current, pid));
                        }
                        let Ran { mut next, raw, judged, prints, root, known, sender, spurious } = match what {
                            What::Ran(ran) => ran,
                            What::Stopped(status) => {
                                if status == Status::BlockedOnLock && waiting_on_lock.last() != Some(&pid) {
                                    waiting_on_lock.push(pid);
                                }
                                continue;
                            }
                            What::StepLimit => {
                                words::step_limit(self.history.len(), &M::process_name(pid), &M::location(here!(), pid));
                                return Ok(Verdict::StepLimit);
                            }
                            What::Panic { message, choices } => {
                                crashed = true;
                                reopen = true;
                                let overflow = is_overflow(&message);
                                let claim = if overflow { Kind::Overflow } else { Kind::Panic };
                                self.found.get_mut().crash(claim);
                                self.found.get_mut().crashers.insert(pid);
                                if self.knows(claim.slug()) {
                                    continue;
                                }
                                let who = self.shown_name(current, None, pid, &|_, _| true)?;
                                let at = M::location(here!(), pid);
                                tree_read = None;
                                words::panic(overflow, &who, &at, &message, &choices);
                                self.print_trace(current, None)?;
                                words::panic_end(&who, &at);
                                self.broke(claim, claim.slug(), line_of(&at), format!("{who}: {message}"));
                                if self.found_enough() {
                                    return Ok(Verdict::Fail);
                                }
                                continue;
                            }
                        };
                        enabled |= 1 << pid;
                        transitions += 1;
                        if root.is_none() && next.is_none() {
                            tree_read = None;
                            next = Some(self.stepped(current, pid, choice)?);
                        }
                        // While every state has a root in an exact tree, the roots alone say which state
                        // this is, and the discovery log, which may be on disk, is not read.
                        // One look at the tree both says that it is exact and finds the root, as another thread
                        // that runs out of room empties the table of roots. A state that is known asks for neither.
                        let found = match known {
                            Some(_) => Some(known),
                            None => root.zip(tree_arc.as_ref()).and_then(|(root, arc)| {
                                let tree = tree_read.get_or_insert_with(|| arc.read());
                                (tree.is_exact() && tree.root_count() == self.history.len()).then(|| tree.find_root(root))
                            }),
                        };
                        if found.is_none() {
                            tree_read = None;
                            if let Some(err) = self.rows.as_ref().and_then(|kept| kept.tree.read().spill_error()) {
                                return Err(io::Error::other(err));
                            }
                            self.fatten(None)?;
                        }
                        // A lean log keeps no fingerprints.
                        let (fp, fp2) = match (prints, root) {
                            (Some(prints), _) => prints,
                            (None, Some(root)) if known.is_none() && !self.history.is_lean() => {
                                tree_read = None;
                                self.prints_of(root).unwrap_or_default()
                            }
                            _ => (0, 0),
                        };
                        let known = if let Some(found) = found {
                            found.map(|id| id as usize)
                        } else {
                            tree_read = None;
                            self.history.find(fp, fp2, |id| {
                            if let (Some(root), Some(kept)) = (root, self.rows.as_ref().filter(|kept| kept.tree.read().has_state(id))) {
                                return Ok(kept.tree.read().matches_state(id, root));
                            }
                            let next = match &next {
                                Some(next) => std::borrow::Cow::Borrowed(&**next),
                                None => std::borrow::Cow::Owned(*self.stepped(current, pid, choice)?),
                            };
                            if let Some(same) = self.packed.as_ref().and_then(|cache| cache.matches(id, &next, &self.history)) {
                                return Ok(same);
                            }
                            Ok(*self.state(id)? == *next)
                        })? };
                        // What the expanding thread settled: whether asking the claims again would
                        // find nothing, whether the step is allowed, and the property sides.
                        let (clean, allowed, sides) = match judged {
                            Some(judged) => {
                                let clean = judged.clean(&self.asked_invariants);
                                (clean, judged.allowed, judged.sides)
                            }
                            None => (false, false, None),
                        };
                        let sides = sides.filter(|_| self.liveness.is_some());
                        let target = match known {
                            Some(id) => {
                                reopen = true;
                                id
                            }
                            None => {
                                // Re-visiting the last admitted state is still allowed at the limit.
                                if self.history.len() >= self.limit {
                                    words::bound(self.history.len(), self.failed());
                                    return Ok(Verdict::Incomplete);
                                }
                                let id = self.admit(fp, fp2, current, pid, choice)?;
                                if next.is_none() && (self.liveness.is_some() && sides.is_none() || !clean) {
                                    tree_read = None;
                                    next = Some(self.stepped(current, pid, choice)?);
                                }
                                if let Some(sides) = &sides {
                                    self.record_sides(sides);
                                } else if let Some(next) = &next {
                                    if let Err(why) = self.record_properties(next) {
                                        drop(tree_read.take());
                                        self.unanswered(&why, id, None)?;
                                        return Ok(Verdict::Fail);
                                    }
                                }
                                if !clean {
                                    tree_read = None;
                                    self.ask_invariants(next.as_deref().expect("read from its row"), id, transitions)?;
                                }
                                if self.found_enough() {
                                    return Ok(Verdict::Fail);
                                }
                                if self.history.len().is_multiple_of(1_000_000) {
                                    tree_read = None;
                                    words::progress(&self.name, self.history.len(), self.history.len() - cursor, self.kept_bytes(), self.history.disk_bytes(), show_progress);
                                }
                                id
                            }
                        };
                        if !self.refinements.is_empty() && !allowed {
                            tree_read = None;
                            if next.is_none() {
                                next = Some(self.stepped(current, pid, choice)?);
                            }
                            let next = next.as_deref().expect("just stepped to");
                            self.ask_refinements(here!(), raw.as_deref().unwrap_or(next), current, (pid, target, choice))?;
                            if self.found_enough() {
                                return Ok(Verdict::Fail);
                            }
                        }
                        if known.is_none() {
                            let admitted = match (root, tree_arc.as_ref(), u32::try_from(self.history.len() - 1).ok()) {
                                (Some(root), Some(arc), Some(id)) if !arc.is_stopped() => {
                                    let tree = tree_read.get_or_insert_with(|| arc.read());
                                    if tree.try_admit_root(id, root) {
                                        true
                                    } else {
                                        tree_read = None;
                                        arc.admit_root_slow(id, root)
                                    }
                                }
                                _ => false,
                            };
                            if !admitted {
                                tree_read = None;
                                self.keep_fallback(next, root, (current, pid, choice), (fp, fp2), cursor)?;
                            }
                            if !options.allow_slow_storage
                                && self.history.spilled_records() > 0
                                && (options.slow_storage)(self.history.reading(), begun)
                            {
                                words::slow_storage(self.history.len(), self.history.spilled_records(), self.history.reading());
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
                if let Some(more) = rest.take() {
                    tree_read = None;
                    let _ = here!();
                    let state = Rc::clone(here.as_ref().expect("a wide state goes with its steps"));
                    ready.steps.events.truncate(end);
                    let saw_from = ready.steps.saw.len();
                    rest = self.expand_here(&state, Some(more), &mut ready.steps, claims.map(|all| all.ask(&self.witnessed))).0;
                    self.witnessed.note(&ready.steps.saw[saw_from..]);
                    turn = end..ready.steps.events.len();
                    continue;
                }
                if reduced != 0 && reopen && !self.found_enough() {
                    tree_read = None;
                    let skip = reduced;
                    reduced = 0;
                    reopen = false;
                    let _ = here!();
                    let state = Rc::clone(here.as_ref().expect("a reduced state goes with its steps"));
                    ready.steps.events.truncate(end);
                    let saw_from = ready.steps.saw.len();
                    rest = self.expand_remaining(&state, skip, &mut ready.steps, claims.map(|all| all.ask(&self.witnessed)));
                    self.witnessed.note(&ready.steps.saw[saw_from..]);
                    turn = end..ready.steps.events.len();
                    continue;
                }
                break;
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
            // A process whose step panicked could move, though not to a state.
            if enabled == 0 && !crashed {
                tree_read = None;
                let state = here!();
                let unfinished: Vec<usize> =
                    (0..self.processes).filter(|&pid| !M::is_daemon(pid) && !M::is_done(state, pid)).collect();
                let stuck = (!waiting_on_lock.is_empty() || !unfinished.is_empty()) && !promised::<M>(state);
                if stuck && !self.knows(Kind::Deadlock.slug()) {
                    let mut named = Vec::new();
                    for &pid in waiting_on_lock.iter().chain(unfinished.iter().filter(|p| !waiting_on_lock.contains(p))) {
                        named.push((self.shown_name(current, None, pid, &|_, _| true)?, M::location(state, pid)));
                    }
                    words::deadlock(&named);
                    self.print_trace(current, None)?;
                    let stuck = waiting_on_lock.iter().chain(&unfinished).next().and_then(|&pid| line_of(&M::location(state, pid)));
                    self.broke(Kind::Deadlock, Kind::Deadlock.slug(), stuck, "a run reaches a state in which no process can move".into());
                }
                if let Some(why) = M::leaked(state).filter(|_| !self.knows(Kind::Leak.slug())) {
                    words::leak(&why);
                    self.print_trace(current, None)?;
                    self.broke(Kind::Leak, Kind::Leak.slug(), None, why);
                }
                if self.found_enough() {
                    return Ok(Verdict::Fail);
                }
            }
            progress.cursor = cursor;
            progress.transitions = transitions;
            progress.cut = cut;
            progress.widths = self.widths;
            progress.cuts = None;
            progress.in_row = false;
        }
        drop(tree_read);
        let failed = self.failed();
        words::covered(self.history.len(), transitions, failed, cut as u64);
        // A constraint may read what the process changes, and a weak access of its may race.
        if cut == 0 && !M::weak_orderings() {
            let found = self.found.get_mut();
            let apart = |name: &&String| found.crashers.iter().all(|&pid| M::stands_apart(name, pid));
            found.apart = self.invariants.iter().map(|i| &i.name).filter(apart).cloned().collect();
        }
        {
            let mut found = self.found.borrow_mut();
            found.finished = self.processes > 0;
            found.cut = cut as u64;
            found.race = self.race.as_ref().map(|(race, _, _)| race.clone());
        }
        // Runs that sequential consistency lacks, or that end in a panic, leave the graph partial.
        if failed && (self.race.is_some() || !self.found.get_mut().crashed.is_empty()) {
            return Ok(Verdict::Fail);
        }
        if let Some((race, at, pid)) = self.race.take() {
            words::not_robust(&race, M::mir_decides());
            self.print_trace(at, None)?;
            say!("  then {} makes the racing access in its next step", M::process_name(pid));
            return Ok(Verdict::NotRobust);
        }
        if M::weak_orderings() && self.liveness.is_some() {
            say!("robust: every race in every explored execution is between two seqcst accesses");
            say!("assuming every write eventually becomes visible to every thread (needed for liveness under weak orderings)");
        }
        if let Some(live) = &mut self.liveness {
            live.edges.seal()?;
            for k in (0..self.properties.len()).filter(|&k| relied(&self.properties[k].name)) {
                live.edges.assume(live.p[k].clone(), live.q[k].clone());
            }
            // Every state is found, so the claims about whole runs can have the room of what finds them.
            if let Some(kept) = &mut self.rows {
                kept.tree.finish();
            }
        }
        let mut verdict = if cut > 0 { Verdict::PassWithin } else { Verdict::Pass };
        let untested = self.untested();
        for what in &untested {
            say!("VACUOUS: {what}");
        }
        if !untested.is_empty() {
            verdict = Verdict::Vacuous;
        }
        self.settle_side_by_side();
        for k in 0..self.properties.len() + self.persistence.len() {
            if k < self.properties.len() && relied(&self.properties[k].name) {
                continue;
            }
            evidence();
            let (name, broken) = match k.checked_sub(self.properties.len()) {
                None => (self.properties[k].name.clone(), self.check_leads_to(k)?),
                Some(k) => (self.persistence[k].name.clone(), self.check_eventually_always(k)?),
            };
            if let Some(waits) = broken {
                let reason = match waits.late {
                    Some(most) if waits.ticks => format!("a run does not reach what it promises within {most} ticks"),
                    Some(most) => format!("a run does not reach what it promises within {most} steps"),
                    None => format!("a fair run never reaches what it promises{}", waits.reason),
                };
                self.broke(Kind::LeadsTo, family(&name), None, reason);
                if let Some(claim) = self.found.get_mut().broken.last_mut() {
                    claim.next = waits.next;
                }
                verdict = Verdict::Fail;
            } else {
                self.found.borrow_mut().held.insert(family(&name).to_owned());
            }
        }
        Ok(verdict)
        })();
        if let Some(path) = &options.checkpoint {
            let should_save = matches!(result, Ok(Verdict::Incomplete | Verdict::SlowStorage) | Err(_));
            if should_save {
                if progress.in_row {
                    self.widths = progress.widths;
                    if let Some(live) = &mut self.liveness {
                        live.edges.abort_row();
                        if let Some(cuts) = progress.cuts.take() {
                            live.cuts = cuts;
                        }
                    }
                }
                let state_count = if self.history.is_lean() {
                    self.rows.as_ref().map_or(self.history.len(), |kept| self.history.len().min(kept.tree.read().root_count()))
                } else {
                    self.history.len()
                };
                match checkpoint::save(self, path, state_count, progress.cursor, progress.transitions, progress.cut) {
                    Ok(()) => {
                        eprintln!("danger: saved checkpoint to {} ({state_count} states, {} expanded); resume with --resume {}", path.display(), progress.cursor, path.display());
                    }
                    Err(save_err) => {
                        if result.is_ok() {
                            return Err(save_err);
                        }
                        eprintln!("danger: failed to save checkpoint {}: {save_err}", path.display());
                    }
                }
            }
        }
        result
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
        for k in (0..self.properties.len()).filter(|&k| !relied(&self.properties[k].name)) {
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
            let Some(next) = replay_choice::<M>(state, pid, node.choice) else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            return Ok(self.canonical(next).0);
        }
        // A liveness loop or a rejected refinement may take a non-tree
        // edge. Select by exact state, including under hash collisions.
        let wanted = self.state(target)?;
        for successor in successors::<M>(state, pid) {
            crate::hb::take();
            if let Ok(Step::Ran(next)) = successor {
                let next = self.canonical(*next.state).0;
                if next == *wanted { return Ok(next); }
            }
        }
        self.diverged.store(true, Ordering::Relaxed);
        Err(io::Error::other("the same steps from the same states do not always end the same"))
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
            let Some((pid, choice)) = moves.next() else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            let Some(next) = replay_choice::<M>(state, pid, choice) else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            Ok((pid, next))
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

    pub(super) fn print_path(&self, path: &[(usize, usize)], shows: Shows<M::State>) -> io::Result<()> {
        if self.symmetry.is_none() {
            let mut moves = path.iter().copied();
            return self.print_steps(path.len(), None, |state, _| {
                let Some((pid, choice)) = moves.next() else {
                    self.diverged.store(true, Ordering::Relaxed);
                    return Err(io::Error::other("the same steps from the same states do not always end the same"));
                };
                let Some(next) = replay_choice::<M>(state, pid, choice) else {
                    self.diverged.store(true, Ordering::Relaxed);
                    return Err(io::Error::other("the same steps from the same states do not always end the same"));
                };
                Ok((pid, self.canonical(next).0))
            });
        }
        let (moves, _) = self.relabeled_path(path, shows)?;
        let mut moves = moves.into_iter();
        let count = moves.len();
        self.print_steps(count, None, |state, _| {
            let Some((pid, choice)) = moves.next() else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            let Some(next) = replay_choice::<M>(state, pid, choice) else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            Ok((pid, next))
        })
    }

    pub(super) fn relabeled_path(&self, path: &[(usize, usize)], shows: Shows<M::State>) -> io::Result<RealRun> {
        let mut labels: Vec<usize> = (0..self.processes).collect();
        let mut kept = self.canonical(M::init()).0;
        let mut real = M::init();
        let mut before = real.clone();
        let mut moves = Vec::new();
        for &(pid, choice) in path {
            moves.push((labels[pid], choice));
            before = real.clone();
            let Some(next_real) = replay_choice::<M>(&real, labels[pid], choice) else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            real = next_real;
            let Some(next_kept) = replay_choice::<M>(&kept, pid, choice) else {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            };
            let (next, to) = self.canonical(next_kept);
            let mut moved = labels.clone();
            for (old, &new) in to.iter().enumerate() {
                moved[new] = labels[old];
            }
            labels = moved;
            kept = next;
            if M::permute(&kept, &labels) != real {
                self.diverged.store(true, Ordering::Relaxed);
                return Err(io::Error::other("the same steps from the same states do not always end the same"));
            }
        }
        let chosen = self.symmetry.relabelings::<M, _>(&[&before, &real], |to| {
            shows(&M::permute(&before, to), &M::permute(&real, to)).then(|| to.to_vec())
        });
        let Some(to) = chosen else {
            self.diverged.store(true, Ordering::Relaxed);
            return Err(io::Error::other("the same steps from the same states do not always end the same"));
        };
        for (pid, _) in &mut moves {
            *pid = to[*pid];
        }
        for label in &mut labels {
            *label = to[*label];
        }
        Ok((moves, labels))
    }

    /// The path to a state as one real run: each step's process and choice, relabeled so that its
    /// last two states show the failure, and what each process of the kept state is called in it.
    /// Kept states are representatives, so a process changes its place in them from step to step.
    fn relabeled(&self, at: usize, last: Option<LastStep>, shows: Shows<M::State>) -> io::Result<RealRun> {
        let mut path = self.history.moves(at)?;
        path.extend(last.map(|(pid, _, choice)| (pid, choice)));
        self.relabeled_path(&path, shows)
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
        let mut state = self.canonical(M::init()).0;
        let mut previous = M::describe(&state);
        words::trace(count, &previous);
        let mut jsonl = replay::Writer::open();
        for number in 0..count {
            if loop_from == Some(number) {
                words::cycle(number + 1, count);
            }
            let (pid, next) = take(&state, number)?;
            let current = M::describe(&next);
            let name = M::process_name(pid);
            let args = M::step_args(&state, pid, &next);
            let who = match &args {
                Some(args) if !args.is_empty() => {
                    format!("{name}({})", args.iter().map(|(k, v)| format!("{k} = {v}")).collect::<Vec<_>>().join(", "))
                }
                _ => name.clone(),
            };
            words::moved(number + 1, &who, &M::location(&state, pid), &M::location(&next, pid), &previous, &current);
            if let Some(w) = jsonl.as_mut() {
                w.step(&name, args.as_deref().unwrap_or(&[]), (number == 0).then_some(&previous[..]), &current);
            }
            previous = current;
            state = next;
        }
        Ok(())
    }

    /// Finds the properties that every fair run keeps, each on a thread of its own. A property that
    /// is not found here is looked at in its turn, which also says what breaks it.
    fn settle_side_by_side(&mut self) {
        let Some(live) = &self.liveness else { return };
        let open: Vec<usize> = (0..self.properties.len())
            .filter(|&k| !relied(&self.properties[k].name) && live.p[k].count_without(&live.q[k]) != 0 && !live.returns_at_goals(k))
            .collect();
        let threads = threads().min(open.len());
        // The search for a cycle numbers each state, and may come to hold all of them on its two stacks.
        let room = (live.edges.len() * threads * 4 * size_of::<u32>()) as u64;
        if threads < 2 || live.edges.len() < ALONE || !memory::has_room_for(room) {
            return;
        }
        let Ok(graphs) = (0..threads).map(|_| live.edges.shared(threads)).collect::<io::Result<Vec<_>>>() else { return };
        let (p, q, rest, fair, outside) = (&live.p, &live.q, &live.goals_at_rest, live.fair, &self.outside);
        let (next, open) = (&AtomicUsize::new(0), &open);
        let kept: Vec<usize> = std::thread::scope(|scope| {
            let work = |graph: Graph| {
                let mine = std::iter::from_fn(|| open.get(next.fetch_add(1, Ordering::Relaxed)).copied());
                mine.filter(|&k| matches!(keeps(&graph, &p[k], &q[k], rest[k], fair, outside), Ok(true))).collect::<Vec<_>>()
            };
            let all: Vec<_> = graphs.into_iter().map(|graph| scope.spawn(move || work(graph))).collect();
            all.into_iter().flat_map(|one| one.join().unwrap_or_default()).collect()
        });
        self.liveness.as_mut().into_iter().for_each(|live| kept.iter().for_each(|&k| live.kept[k] = true));
    }

    fn check_leads_to(&self, k: usize) -> io::Result<Option<Waits>> {
        let never = self.check_eventually(k)?;
        let ticks = M::tick_bounds().into_iter().find(|(name, _)| name == family(&self.properties[k].name)).map(|(_, most)| most);
        match (self.properties[k].within, ticks) {
            (_, Some(most)) if never.is_none() => self.check_ticks(k, most),
            (Some(most), _) if never.is_none() => self.check_within(k, most),
            _ => Ok(never),
        }
    }

    /// `P leads_to Q within K ticks`: after `P`, at most `K` steps of the idle processes pass
    /// before `Q`, on every run. Every fair run reaches `Q`, which `check_eventually` has shown.
    fn check_ticks(&self, k: usize, most: usize) -> io::Result<Option<Waits>> {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let (name, p, q) = (&self.properties[k].name, &live.p[k], &live.q[k]);
        let tick = |pid: u16| M::is_idle(pid as usize);
        let idle = (0..self.processes).filter(|&pid| M::is_idle(pid)).count();
        let ticks = bounded::latest_ticks(&live.edges, p, q, &tick, idle)?;
        let starts = || (0..ticks.len()).filter(|&id| p.get(id) && !q.get(id));
        let Some(start) = starts().find(|&id| ticks[id] as usize > most) else {
            words::in_ticks(name, starts().count(), starts().map(|id| ticks[id] as usize).max().unwrap_or(0), most);
            return Ok(None);
        };
        let mut run = self.path_from_root(start)?;
        let since = run.len();
        let (late, back) = bounded::longest_ticks(&live.edges, q, &ticks, start, most, &tick)?;
        run.extend(late);
        words::late_ticks(name, most, since, back.is_some());
        self.print_behavior(&run, back.map(|step| since + step))?;
        Ok(Some(Waits { late: Some(most), ticks: true, ..Waits::default() }))
    }

    fn check_within(&self, k: usize, most: usize) -> io::Result<Option<Waits>> {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let (name, p, q) = (&self.properties[k].name, &live.p[k], &live.q[k]);
        let steps = bounded::latest(&live.edges, p, q)?;
        let starts = || (0..steps.len()).filter(|&id| p.get(id) && !q.get(id));
        let Some(start) = starts().find(|&id| steps[id] as usize > most) else {
            words::in_time(name, starts().count(), starts().map(|id| steps[id] as usize).max().unwrap_or(0), most);
            return Ok(None);
        };
        let mut run = self.path_from_root(start)?;
        let since = run.len();
        let (late, back) = bounded::longest(&live.edges, q, &steps, start, most)?;
        run.extend(late);
        words::late(name, most, since, back.is_some());
        self.print_behavior(&run, back.map(|step| since + step))?;
        Ok(Some(Waits { late: Some(most), ..Waits::default() }))
    }

    fn check_eventually(&self, k: usize) -> io::Result<Option<Waits>> {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let LeadsTo { name, within: bound, .. } = &self.properties[k];
        let (p, q) = (&live.p[k], &live.q[k]);
        let count = self.history.len();
        let triggers = p.count_without(q);
        // A bad suffix must be able to stutter or complete a cycle
        // avoiding the goal, including the path back after a return.
        if triggers == 0 || live.kept[k] || live.returns_at_goals(k) {
            if bound.is_none() {
                words::holds(name, Some(triggers));
            }
            return Ok(None);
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
                if !live.edges.excused(id) && row.permits_stutter(live.fair) {
                    let stuck = row.get(0).is_none();
                    words::liveness(name, "the system stops before the goal holds", "The trace reaches a state where the left side has held and the right side has not since, and no fair process moves again.");
                    self.print_behavior(&prefix_to(id)?, None)?;
                    if stuck {
                        say!("  (no process can move again)");
                    } else {
                        say!("  (only processes without fairness can move, and they may never do so)");
                    }
                    return Ok(Some(Waits::default()));
                }
            }
        }
        if let Some((component, members)) = live.edges.fair_component(live.fair, &|id| pending.get(id), None)? {
            words::liveness(name, "a fair behavior cycles forever without reaching the goal", "The cycle respects fairness, but the program never reaches the goal.");
            let entry = component[0];
            let mut steps = prefix_to(entry)?;
            let loop_from = steps.len();
            for (to, pid) in fair_cycle(&live.edges, entry, &members, live.fair)? {
                steps.push((pid as usize, to));
            }
            self.print_behavior(&steps, Some(loop_from))?;
            return self.who_waits(name, entry, &steps, loop_from, &|id| pending.get(id), None).map(Some);
        }
        if bound.is_none() {
            words::holds(name, Some(triggers));
        }
        Ok(None)
    }
}

impl<M: Model> Explorer<M> {
    /// `eventually always P` fails when some fair behavior leaves `P` infinitely often, or stops in
    /// a state outside `P`.
    fn check_eventually_always(&self, k: usize) -> io::Result<Option<Waits>> {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let name = &self.persistence[k].name;
        let goal = &live.persistent[k];
        if live.persistent_at_rest[k] && live.edges.cycle_goals_hold(goal) {
            words::holds(name, None);
            return Ok(None);
        }
        let outside_p = |id| !goal.get(id);
        if !live.persistent_at_rest[k] {
            for id in 0..live.edges.len() {
                if !outside_p(id) || self.outside.contains(&id) {
                    continue;
                }
                if live.edges.stops(id, live.fair)? {
                    words::liveness(name, "the system may stop where it does not hold", "The trace ends in a state where it is false and no fair process can move again.");
                    self.print_behavior(&self.path_from_root(id)?, None)?;
                    return Ok(Some(Waits::default()));
                }
            }
        }
        if let Some((component, members)) = live.edges.fair_component(live.fair, &|_| true, Some(&outside_p))? {
            words::liveness(name, "a fair behavior leaves it again and again", "The cycle respects fairness and passes through states where the property is false.");
            let entry = *component.iter().find(|&&s| outside_p(s)).unwrap_or(&component[0]);
            let mut steps = self.path_from_root(entry)?;
            let loop_from = steps.len();
            for (to, pid) in fair_cycle(&live.edges, entry, &members, live.fair)? {
                steps.push((pid as usize, to));
            }
            self.print_behavior(&steps, Some(loop_from))?;
            return self.who_waits(name, entry, &steps, loop_from, &|_| true, Some(&outside_p)).map(Some);
        }
        words::holds(name, None);
        Ok(None)
    }
}

/// What a broken liveness claim adds to its reason, and what to do about it.
#[derive(Default)]
struct Waits {
    /// The bound on steps that a run does not keep, though every fair run gets there.
    late: Option<usize>,
    /// Whether `late` counts ticks of the clock rather than steps.
    ticks: bool,
    reason: String,
    next: String,
}

impl<M: Model> Explorer<M> {
    /// Says which processes the printed cycle keeps waiting and what stops them, then searches again
    /// with more fairness for them, so that a `fair` line is offered only where it settles the claim.
    fn who_waits(
        &self, claim: &str, entry: usize, steps: &[(usize, usize)], loop_from: usize,
        inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Waits> {
        let live = self.liveness.as_ref().expect("liveness data is kept when properties exist");
        let cycle = &steps[loop_from..];
        let moving = cycle.iter().fold(0u64, |mask, (pid, _)| mask | 1 << pid);
        let mut before = live.edges.row(entry)?.offers();
        let mut able = 0u64;
        let mut always = !0u64;
        let mut stopped: HashMap<usize, usize> = HashMap::new();
        for (k, &(_, to)) in cycle.iter().enumerate() {
            let after = live.edges.row(to)?.offers();
            able |= before;
            always &= before;
            for pid in bits(before & !after & !moving) {
                stopped.entry(pid).or_insert(loop_from + k);
            }
            before = after;
        }
        let waiting: Vec<usize> = bits(able & !moving).collect();
        for &pid in &waiting {
            let stop = stopped.get(&pid).map(|&k| (k + 1, M::process_name(steps[k].0)));
            words::waits(&M::process_name(pid), stop, always & 1 << pid != 0);
        }
        let Some((weak, strong)) = live.edges.fairness_that_settles(live.fair, inside, required)? else {
            words::loops(waiting.is_empty());
            return Ok(Waits::default());
        };
        let (weak, strong) = (self.named(weak), self.named(strong));
        let phrased = |off: &str, on: &str| {
            let mut parts = Vec::new();
            if !weak.is_empty() {
                parts.push(format!("{off} `unfair` on {}", weak.iter().map(|w| format!("`{w}`")).collect::<Vec<_>>().join(" and ")));
            }
            if !strong.is_empty() {
                parts.push(format!("{on} `{}`", strong.iter().map(|w| format!("fair strong {w};")).collect::<Vec<_>>().join(" ")));
            }
            parts.join(" and ")
        };
        let who: Vec<String> = weak.iter().chain(&strong).map(|w| format!("`{w}`")).collect();
        let (who, one) = (who.join(" and "), who.len() == 1);
        words::settles(claim, &phrased("without", "with"));
        Ok(Waits {
            late: None,
            ticks: false,
            reason: format!(": {who} {} making progress", if one { "stops" } else { "stop" }),
            next: format!(
                "change the program so that {who} {} a turn, or {} if the real locks and scheduler promise that",
                if one { "gets" } else { "get" },
                phrased("drop", "write"),
            ),
        })
    }

    /// The processes in `mask`, with a set that is there whole under its own name.
    fn named(&self, mask: u64) -> Vec<String> {
        let names: Vec<String> = (0..self.processes).map(M::process_name).collect();
        let mut out: Vec<String> = Vec::new();
        for pid in bits(mask) {
            let set = family(&names[pid]);
            let whole = (0..names.len()).all(|other| family(&names[other]) != set || mask & 1 << other != 0);
            let name = if whole { set } else { &names[pid] };
            if out.last().is_none_or(|last| last != name) {
                out.push(name.to_owned());
            }
        }
        out
    }
}

#[cfg(test)]
mod send_expand_tests {
    use super::*;
    use std::collections::BTreeMap;

    #[derive(Clone, Eq, PartialEq, Hash, Debug)]
    struct NonRowState {
        tag: String,
        counts: BTreeMap<u8, u8>,
    }

    struct NonRowModel;

    impl Model for NonRowModel {
        type State = NonRowState;

        fn init() -> Self::State {
            NonRowState { tag: "s".into(), counts: BTreeMap::new() }
        }

        fn processes(_: &Self::State) -> usize {
            2
        }

        fn process_name(pid: usize) -> String {
            format!("p[{pid}]")
        }

        fn is_daemon(_: usize) -> bool {
            false
        }

        fn is_fair(_: usize) -> bool {
            true
        }

        fn is_strong(_: usize) -> bool {
            false
        }

        fn is_done(s: &Self::State, pid: usize) -> bool {
            s.counts.get(&(pid as u8)).copied().unwrap_or(0) >= 12
        }

        fn location(s: &Self::State, pid: usize) -> String {
            format!("{}", s.counts.get(&(pid as u8)).copied().unwrap_or(0))
        }

        fn describe(s: &Self::State) -> Vec<(String, String)> {
            vec![("tag".into(), s.tag.clone())]
        }

        #[allow(clippy::needless_borrow)]
        fn send_state() -> Option<SendState<Self::State>> {
            (&&MaybeSend::<Self::State>::new()).token()
        }

        fn step(s: &mut Self::State, pid: usize, oracle: &mut Oracle) -> Status {
            let k = pid as u8;
            let v = s.counts.get(&k).copied().unwrap_or(0);
            if v >= 12 {
                return Status::Done;
            }
            let inc = oracle.choose(2) as u8 + 1;
            s.counts.insert(k, (v + inc).min(12));
            s.tag = format!("s{pid}_{}", s.counts[&k]);
            Status::Ran
        }

        fn invariants() -> Vec<Invariant<Self::State>> {
            vec![Invariant {
                name: "bounded".into(),
                holds: Box::new(|s| s.counts.values().all(|&v| v <= 12)),
            }]
        }

        fn properties() -> Vec<LeadsTo<Self::State>> {
            Vec::new()
        }

        fn refinements() -> Vec<Box<dyn Refinement<Self::State>>> {
            Vec::new()
        }
    }

    #[test]
    #[allow(clippy::needless_borrow)]
    fn tree_less_parallel_expansion_matches_single_threaded_state_numbers() {
        assert!((&&MaybeSend::<std::rc::Rc<u64>>::new()).token().is_none());
        assert!((&&MaybeSend::<String>::new()).token().is_some());
        let opts = Options::default();
        let mut single = Explorer::<NonRowModel>::new("nonrow", &opts, History::new().unwrap());
        let v1 = single.search_on(&opts, 1).unwrap();
        let mut parallel = Explorer::<NonRowModel>::new("nonrow", &opts, History::new().unwrap());
        let v4 = parallel.search_on(&opts, 4).unwrap();
        assert!(matches!(v1, Verdict::Pass));
        assert!(matches!(v4, Verdict::Pass));
        assert_eq!(single.history.len(), parallel.history.len());
        assert!(single.rows.is_none());
        assert!(single.history.len() > SHARE, "expected multiple shares, got {}", single.history.len());
        for id in 0..single.history.len() {
            let r1 = single.history.record(id).unwrap();
            let r4 = parallel.history.record(id).unwrap();
            assert_eq!((r1.hash, r1.hash2, r1.parent), (r4.hash, r4.hash2, r4.parent), "mismatch at state {id}");
        }
    }
}

