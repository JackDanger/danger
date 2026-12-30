use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::io;
use std::mem::size_of;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

mod again;
pub mod sim;
mod bits;
mod bounded;
#[doc(hidden)]
pub mod audit;
mod graph;
mod history;
mod memory;
pub use memory::{give_back_blocks_over, is_short as memory_is_short};
mod order;
mod symmetry;
pub mod within;
use graph::{Flags, GoalCuts, Graph};
#[doc(hidden)]
pub mod erased;
pub mod packed;
pub mod rows;
mod tree;
mod flow;
#[cfg(test)]
mod tests;
use history::History;
use symmetry::Symmetry;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::PathBuf;
use std::time::{Duration, Instant};

use crate::claims::{bounds, listed, Answers, Claim, Growing, Kind, Scope, Status as Answer, ANSWERS};
use crate::oracle::{Oracle, StepLimit, STEP_FUEL};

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

/// The words of a report, which are the same for every model.
pub(crate) mod words {
    use super::{evidence, tell, Duration, STEP_FUEL};

    #[inline(never)]
    pub fn listed(names: &[String]) -> String {
        names.join(", ")
    }

    #[inline(never)]
    pub fn false_at_first(name: &str) {
        say!("\nINVARIANT VIOLATED: `{name}` fails in the initial state");
        say!("  It is false before any process moves: check the initial values of the shared and aux state it reads.");
    }

    #[inline(never)]
    pub fn unmapped_at_first(kind: &str, name: &str, why: &str) {
        say!("\n{kind} VIOLATED: `{name}`: {why}");
        say!("  The mapping fails before any process moves.");
    }

    #[inline(never)]
    pub fn invariant(name: &str, states: usize, transitions: u64) {
        say!("\nINVARIANT VIOLATED: `{name}`");
        say!("  It holds in every state before the last one of this trace, and is false in that one.");
        say!("explored {states} states and {transitions} transitions before the violation");
    }

    #[inline(never)]
    pub fn invariant_end(name: &str) {
        say!("  `{name}` is false here.");
    }

    #[inline(never)]
    pub fn step(kind: &str, name: &str, why: &str, who: &str, from: &str) {
        say!("\n{kind} VIOLATED: `{name}`: {why}\n  (in the step {who} takes from {from})");
    }

    #[inline(never)]
    pub fn step_end(name: &str) {
        say!("  The last step is the one `{name}` rejects.");
    }

    #[inline(never)]
    pub fn hidden(why: &str) {
        say!("\nHIDDEN STATE: {why}");
    }

    #[inline(never)]
    pub fn step_limit(states: usize, who: &str, at: &str) {
        say!("stopped after {states} states, {who} at {at} exceeded {STEP_FUEL} local transitions in one step");
    }

    #[inline(never)]
    pub fn panic(overflow: bool, who: &str, at: &str, message: &str, choices: &[usize]) {
        let kind = if overflow { "OVERFLOW" } else { "ASSERTION FAILED" };
        say!("\n{kind} in {who} at {at}:\n  {message}");
        if overflow {
            say!("  An integer went out of its type's range. A `danger build --release` binary would wrap it silently.");
        } else {
            say!("  A step panicked: for example a failed assert!, an unwrap of None, an index out of range, a message no arm handles, or a broken contract.");
        }
        if !choices.is_empty() {
            say!("  (nondeterministic choices in the failing step: {choices:?})");
        }
    }

    #[inline(never)]
    pub fn panic_end(who: &str, at: &str) {
        say!("  then {who} panics in its next step, from {at}");
    }

    #[inline(never)]
    pub fn deadlock(stuck: &[(String, String)]) {
        say!("\nDEADLOCK: no process can take a step");
        for (who, at) in stuck {
            say!("  {who} is stuck at {at}");
        }
        say!("  Each one waits on a lock, a `receive` or a `load .. until` that no process left can satisfy.");
        say!("  A process that should be allowed to wait forever, such as a server, is declared `daemon`.");
    }

    #[inline(never)]
    pub fn leak(why: &str) {
        say!("\nLEAK: {why}");
        say!("  No process can move again, and a linear message was never received: a message must be consumed exactly once.");
    }

    #[inline(never)]
    pub fn bound(states: usize, failed: bool) {
        if failed {
            say!("\nsearched on past the failure to {states} states, and stopped there");
        } else {
            say!("stopped after {states} states, the bound that --max-states sets");
        }
    }

    /// Each claim whose guard no explored state made true: it held, but said nothing.
    #[inline(never)]
    pub fn untriggered(claims: &[(String, String)], states: usize, finished: bool, strict: bool) {
        if claims.is_empty() {
            return;
        }
        let seen = if finished { format!("in all {states} states") } else { format!("in the {states} states explored") };
        say!("");
        for (claim, guard) in claims {
            say!("UNTRIGGERED: `{claim}`: its guard `{guard}` is false {seen}, so the claim was never put to the test");
        }
        if !strict {
            say!("  A claim of the form `!GUARD || CLAIM` says nothing where its guard never holds. Reach the guard in a `model`, or fix what keeps it false; `--strict-vacuity` makes this undecided.");
        }
    }

    /// Each `cover` goal (named with a leading `\u{1e}`), and whether a state reached it.
    #[inline(never)]
    pub fn goals(goals: &[(String, String, bool)], states: usize, finished: bool) {
        if goals.is_empty() {
            return;
        }
        let reached = goals.iter().filter(|(_, _, seen)| *seen).count();
        say!("");
        for (goal, _, seen) in goals {
            say!("{}: {}", if *seen { "COVERED" } else { "UNCOVERED" }, &goal['\u{1e}'.len_utf8()..]);
        }
        let scope = if finished { format!("all {states} states") } else { format!("the {states} states explored, not all of them") };
        say!("cover: {reached} of {} goals reached in {scope}", goals.len());
    }

    #[inline(never)]
    pub fn covered(states: usize, transitions: u64, failed: bool, cut: u64) {
        if failed {
            say!("\nsearched on past the failure: {states} distinct states, {transitions} transitions");
        } else {
            say!("explored {states} distinct states, {transitions} transitions: no invariant, assertion, deadlock or refinement violation");
        }
        if cut > 0 {
            say!("{cut} of these states broke a `constraint`: each was checked, and the search did not go past it");
        }
    }

    #[inline(never)]
    pub fn progress(name: &str, states: usize, frontier: usize, (log, tree, index): (usize, usize, usize), line: bool) {
        if line {
            eprint!("\r\x1b[2K  Checking {name}  •  {states} states");
        } else {
            let per = |bytes: usize| bytes / states.max(1);
            println!("  {states} states, {frontier} in the frontier, {} bytes a state kept (log {}, tree {}, index {})", per(log + tree + index), per(log), per(tree), per(index));
        }
    }

    #[inline(never)]
    pub fn slow_storage(states: usize, spilled: usize, reading: Duration) {
        say!("stopped after {states} states, {spilled} of them only on disk");
        say!("  Reading those back has taken {} s, more than half of the time so far. Lower the values in the", reading.as_secs());
        say!("  model's bounds, give the search more memory with DANGER_STATE_MEMORY_MB, or pass");
        say!("  --allow-slow-storage to go on.");
    }

    #[inline(never)]
    pub fn not_robust(race: &str, mir_decides: bool) {
        say!("\nNOT ROBUST: {race}");
        say!("  No violation is reachable under sequential consistency, but a pass needs every race to be between two seqcst accesses.");
        say!("  Use a stronger ordering on one of the two accesses, or mark the location #[model(havoc)].");
        if mir_decides {
            say!("  `--explorer mir` can explore what the weak accesses of this model allow: add it to get a verdict.");
        }
    }

    /// What the search is of. `counts` holds processes, invariants, properties and refinements.
    #[inline(never)]
    pub fn opening(name: &str, counts: [usize; 4], fair: Option<[Vec<String>; 2]>, groups: &[(String, String, usize)]) {
        let nouns = [
            ("process", "processes"),
            ("invariant", "invariants"),
            ("liveness property", "liveness properties"),
            ("refinement", "refinements"),
        ];
        let summary: Vec<String> = counts
            .into_iter()
            .zip(nouns)
            .enumerate()
            .filter(|(k, (n, _))| *k == 0 || *n > 0)
            .map(|(_, (n, (one, many)))| format!("{n} {}", if n == 1 { one } else { many }))
            .collect();
        say!("danger check {name}  ·  {}", summary.join("  ·  "));
        for (who, how) in fair.iter().flatten().zip(["weak", "strong"]) {
            if !who.is_empty() {
                say!("Assuming {how} fairness for {}", who.join(", "));
            }
        }
        for (first, last, members) in groups {
            let to = if *members == 2 { "and" } else { "to" };
            say!("{first} {to} {last} are interchangeable: states that differ only in which is which count once (--no-symmetry explores them all)");
        }
        evidence();
    }

    #[inline(never)]
    pub fn trace(count: usize, first: &[(String, String)]) {
        let plural = if count == 1 { "" } else { "s" };
        say!("\nCounterexample, {count} step{plural}. Each step names the process that moved, the statement it");
        say!("moved from and the one it stopped at, then every variable it changed (old -> new).");
        say!("Initial state:");
        for (key, value) in first {
            say!("    {key} = {value}");
        }
    }

    #[inline(never)]
    pub fn cycle(from: usize, to: usize) {
        say!("  ---- from here the behavior repeats forever: steps {from} to {to} form a cycle ----");
    }

    /// One step of a trace, with what it changed.
    #[inline(never)]
    pub fn moved(number: usize, who: &str, from: &str, to: &str, before: &[(String, String)], after: &[(String, String)]) {
        say!("  {number:>3}. {who:<14} {from}\n         {:<14} -> {to}", "");
        for ((key, old), (_, new)) in before.iter().zip(after) {
            if old != new && !key.ends_with(".pc") {
                say!("         {key}: {old} -> {new}");
            }
        }
    }

    #[inline(never)]
    pub fn holds(name: &str, triggers: Option<usize>) {
        match triggers {
            Some(n) => say!("liveness `{name}` holds (triggered in {n} states)"),
            None => say!("liveness `{name}` holds"),
        }
    }

    #[inline(never)]
    pub fn liveness(name: &str, how: &str, why: &str) {
        say!("\nLIVENESS VIOLATED: `{name}`: {how}");
        say!("  {why}");
    }

    #[inline(never)]
    pub fn in_time(name: &str, triggers: usize, latest: usize, most: usize) {
        say!("liveness `{name}` holds within {latest} steps, of the {most} it allows (triggered in {triggers} states)");
    }

    #[inline(never)]
    pub fn late(name: &str, most: usize, since: usize, cycle: bool) {
        say!("\nLIVENESS VIOLATED: `{name}`: the goal does not hold within {most} steps");
        let since = if since == 0 { "at first".to_owned() } else { format!("after step {since}") };
        let how = if cycle { "the run can go round for ever without it" } else { "each later step shown is one without it" };
        say!("  The left side holds {since}, and {how}. A bound on steps assumes no fairness.");
    }

    /// A process that never moves in the cycle just printed, though it could. `stop` is the step
    /// after which it cannot, and who takes it.
    #[inline(never)]
    pub fn waits(who: &str, stop: Option<(usize, String)>, always: bool) {
        match stop {
            Some((step, by)) => {
                say!("\n  WAITS: `{who}` never moves in the cycle. It can before step {step}, and that step, by `{by}`, stops it.");
                say!("  It is never able to move for good, so weak fairness does not promise it a turn.");
            }
            None if always => {
                say!("\n  WAITS: `{who}` can move throughout the cycle, but it is `unfair`, so nothing says that it ever does.");
            }
            None => {}
        }
    }

    #[inline(never)]
    pub fn settles(claim: &str, how: &str) {
        say!("  No explored cycle breaks `{claim}` {how}: the search was run again to check.");
        say!("  That is an assumption about the real locks and scheduler. A std Mutex does not promise a turn.");
    }

    #[inline(never)]
    pub fn loops(nobody_waits: bool) {
        if nobody_waits {
            say!("\n  Every process that can move in the cycle does, so no process waits for a turn.");
        }
        say!("  No `fair` line settles this: the program itself can run for ever without reaching the goal.");
    }
}

fn evidence() -> String {
    SAID.take()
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
#[derive(Default)]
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
    /// The guard of each claim that is an implication: the claim is put to the test only in a
    /// state where its guard holds. Each is named `CLAIM\u{1f}GUARD`, with the guard's text.
    fn antecedents() -> Vec<Invariant<Self::State>> {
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

pub struct Options {
    pub max_states: usize,
    pub check_liveness: bool,
    /// `--no-symmetry`: explore every relabeling of interchangeable processes.
    pub symmetry: bool,
    /// `--trace PATH`: replay one observed schedule instead of exploring.
    pub trace: Option<PathBuf>,
    pub simulation: Option<sim::Config>,
    /// `--allow-slow-storage`: keep exploring once older states are gone from memory.
    pub allow_slow_storage: bool,
    /// Whether to stop, from the time spent on reading states back and when the search began.
    pub slow_storage: fn(Duration, Instant) -> bool,
    /// `--until A,B`: end the search once a run has broken each of these claims, or once the first
    /// claim to break is another one. With no names, as in `--first-failure`, any claim ends it.
    pub until: Option<Vec<String>>,
    /// `--every-failure`: go on past the first broken claim to the bound or the end, and with `--until`
    /// end only once each of its claims is broken.
    pub every_failure: bool,
    /// Sets the constraint of a `spec` that does not end, and says how many states it allows and
    /// whether they are all of the program's. See [`within`].
    pub within: Option<fn() -> (usize, bool)>,
    /// `--strict-vacuity`: a claim whose guard held in no explored state is undecided, not checked.
    pub strict_vacuity: bool,
}

/// Whether reading older states back from disk has taken over a minute and most of the time since
/// `begun`. One read costs far more on some machines than on others, so it is measured.
fn reads_dominate(reading: Duration, begun: Instant) -> bool {
    reading > Duration::from_secs(60) && reading * 2 > begun.elapsed()
}

impl Default for Options {
    fn default() -> Self {
        Self {
            max_states: usize::MAX,
            check_liveness: true,
            symmetry: true,
            trace: None,
            simulation: None,
            allow_slow_storage: false,
            slow_storage: reads_dominate,
            until: None,
            every_failure: false,
            within: None,
            strict_vacuity: false,
        }
    }
}

static FINE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// `--fine` atomicity: every send and unlock is its own transition instead of joining the step
/// before it.
pub fn fine() -> bool {
    audit::fine().unwrap_or_else(|| FINE.load(std::sync::atomic::Ordering::Relaxed))
}

/// Makes the steps those of `--fine`, whose number no other claim changes, for a program with a
/// bound on steps.
pub fn count_steps() {
    FINE.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The most values one parameter of a spec action may range over: the explicit checker lists the
/// whole domain in every state it steps from, so a wider one is refused rather than allocated.
pub const MOST_DOMAIN_VALUES: usize = 1 << 20;

/// The values of parameter `param` of spec action `action`, written `written`, or a refusal that
/// names them when there are more than [`MOST_DOMAIN_VALUES`]: a domain such as `0..u64::MAX`
/// is one `danger prove` takes symbolically but no explicit search can list.
pub fn spec_domain<T>(values: impl Iterator<Item = T>, action: &str, param: &str, written: &str) -> Vec<T> {
    let (low, high) = values.size_hint();
    let size = match high {
        Some(high) if high == low => high.to_string(),
        _ if low == usize::MAX => format!("more than {low}"),
        _ => format!("at least {low}"),
    };
    if low > MOST_DOMAIN_VALUES {
        refuse_domain(action, param, written, &size);
    }
    let listed: Vec<T> = values.take(MOST_DOMAIN_VALUES + 1).collect();
    if listed.len() > MOST_DOMAIN_VALUES {
        refuse_domain(action, param, written, &format!("more than {MOST_DOMAIN_VALUES}"));
    }
    listed
}

fn refuse_domain(action: &str, param: &str, written: &str, size: &str) -> ! {
    let message = format!(
        "error: action `{action}` ranges parameter `{param}` over `{written}`, {size} values; the explicit checker \
         lists at most {MOST_DOMAIN_VALUES} values per parameter, so it cannot enumerate this domain. \
         Prove the spec with `danger prove`, or narrow the domain for `danger check`."
    );
    say!("\n{message}");
    std::process::exit(3)
}

static SPLITS_LOCKS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether an unlock in the step that took its lock is its own transition, as it must be when a
/// liveness property is checked (`proofs/src/Lassos.antt`). So is each unlock and send of an
/// `unfair` process, which may stop before it.
pub fn splits_locks() -> bool {
    SPLITS_LOCKS.load(std::sync::atomic::Ordering::Relaxed)
}

const CHECKER_OPTIONS: &str =
    "the checker takes --max-states N, --no-liveness, --no-symmetry, --fine, --first-failure, --until NAMES, --every-failure, --strict-vacuity, --trace PATH and --allow-slow-storage";

fn refuse_option(message: String) -> ! {
    eprintln!("error: {message}; {CHECKER_OPTIONS}");
    std::process::exit(64)
}

impl Options {
    pub fn from_args() -> Self {
        Self::of(std::env::args().skip(1))
    }

    /// What a checker that is given these arguments is asked to do.
    pub fn of(mut args: impl Iterator<Item = String>) -> Self {
        crate::answers::keep();
        crate::lifeline::follow();
        let mut options = Options::default();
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
                "--first-failure" => options.until = Some(Vec::new()),
                "--every-failure" => options.every_failure = true,
                "--strict-vacuity" => options.strict_vacuity = true,
                "--until" => {
                    let names = args.next().unwrap_or_else(|| refuse_option("--until needs the names of claims".to_owned()));
                    options.until = Some(names.split(',').map(str::to_owned).collect());
                }
                "--fine" => FINE.store(true, std::sync::atomic::Ordering::Relaxed),
                "--simulate" if std::env::var_os(ANSWERS).is_none() => {
                    options.simulation = Some(sim::Config::parse(args).unwrap_or_else(|e| refuse_option(e)));
                    break;
                }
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

/// Whether every fair run that reaches `p` reaches `q` from there.
fn keeps(graph: &Graph, p: &Flags, q: &Flags, at_rest: bool, fair: u64, outside: &HashSet<usize>) -> io::Result<bool> {
    let pending = graph.pending(p, q, None)?;
    if !at_rest {
        for id in (0..graph.len()).filter(|id| pending.get(*id) && !outside.contains(id)) {
            if graph.row(id)?.permits_stutter(fair) {
                return Ok(false);
            }
        }
    }
    Ok(graph.fair_component(fair, &|id| pending.get(id), None)?.is_none())
}

/// A graph of fewer states is looked through by one thread, but for tests of what several find.
const ALONE: usize = if cfg!(test) { 1 } else { 50_000 };

type Component = (Vec<usize>, HashSet<usize>);

thread_local! {
    static PANIC_MESSAGE: RefCell<Option<String>> = const { RefCell::new(None) };
}

fn silence_panics() {
    std::panic::set_hook(Box::new(note_panic));
}

fn note_panic(info: &std::panic::PanicHookInfo<'_>) {
    let payload = info.payload();
    let message = payload
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "panic".to_string());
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
            let unavailable = |error: io::Error| {
                println!("State storage unavailable: {error}");
                Verdict::Storage
            };
            let (verdict, found, states) = match History::new() {
                Err(error) => (unavailable(error), Found::default(), 0),
                Ok(history) => {
                    let mut explorer = Explorer::<M>::new(name, &options, history);
                    let bound = options.within.filter(|_| options.max_states == usize::MAX);
                    if bound.is_some() {
                        explorer.limit = within::FREE;
                    }
                    let mut verdict = explorer.run(&options).unwrap_or_else(unavailable);
                    if let (Some(bound), Verdict::Incomplete) = (bound, &verdict) {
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
                    let mut found = explorer.found.take();
                    let (goals, guards): (Vec<_>, Vec<_>) = explorer.witnessed.all(&explorer.antecedents).partition(|(name, _, _)| name.starts_with('\u{1e}'));
                    found.untriggered = guards.into_iter().filter(|(_, _, seen)| !seen).map(|(claim, guard, _)| (claim, guard)).collect();
                    words::untriggered(&found.untriggered, explorer.history.len(), found.finished, options.strict_vacuity);
                    words::goals(&goals, explorer.history.len(), found.finished);
                    (verdict, found, explorer.history.len())
                }
            };
            leave(&answers::<M>(&verdict, found, states, &options));
            (verdict, None)
        }
    };
    conclude(&verdict, why, started)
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
    let mut properties: Vec<String> = M::properties().into_iter().map(|p| p.name).collect();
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
        let guard = found.untriggered.iter().find(|(claim, _)| kind == Kind::Invariant && *claim == id).map(|(_, guard)| guard.clone());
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
        Claim { kind, id, line: None, status, reason, next, accepted: None }
    });
    Answers { claims: claims.collect(), refused, states: Some(states as u64), cut: found.cut, stopped: matches!(verdict, Verdict::Incomplete), growing }
}

/// What [`replay_diverged`] ends a search with.
struct Diverged;

fn replay_diverged() -> ! {
    std::panic::resume_unwind(Box::new(Diverged))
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
        let mut oracle = Oracle::new(self.prefix.take()?);
        let mut successor = match self.spare.take() {
            Some(mut spare) => {
                (*spare).clone_from(self.state);
                spare
            }
            None => Box::new(self.state.clone()),
        };
        let pid = self.pid;
        Some(match catch_unwind(AssertUnwindSafe(|| M::step(&mut successor, pid, &mut oracle))) {
            Err(payload) if payload.is::<StepLimit>() => Err(StepError::StepLimit),
            Err(_) => {
                let message = PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default();
                self.prefix = oracle.next_prefix();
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
                self.spare = Some(successor);
                Ok(Step::Stopped(other))
            }
        })
    }
}

/// How many states one thread takes at a time, at least once there are that many and at most, and
/// how many for each thread are expanded ahead of the one that the search decides. The search asks
/// for more once half of those are left.
const SHARE: usize = 64;
const MOST: usize = 256;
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
fn threads() -> usize {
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
    roots: Vec<u32>,
    states: Vec<Expansion<S>>,
    steps: Steps<S>,
}

impl<S> Default for Share<S> {
    fn default() -> Self {
        Share { first: 0, tree: None, roots: Vec::new(), states: Vec::new(), steps: Steps::default() }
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

/// What the threads that expand states all read. The search adds to the tree at the same time.
struct Common<S> {
    rows: Option<rows::Rows<S>>,
    symmetry: Symmetry,
    processes: usize,
    raw: bool,
    states: bool,
    here: bool,
    judges: bool,
    live: bool,
    witnessed: Arc<Witnessed>,
}

/// The claims that a thread asks of each step. Each thread has its own.
struct Claims<S> {
    invariants: Vec<Invariant<S>>,
    refinements: Vec<Box<dyn Refinement<S>>>,
    properties: Vec<LeadsTo<S>>,
    persistence: Vec<Invariant<S>>,
    antecedents: Vec<Invariant<S>>,
    constraints: Vec<Invariant<S>>,
}

impl<S> Common<S> {
    fn claims<M: Model<State = S>>(&self) -> Option<Claims<S>> {
        let (properties, persistence) = if self.live { (M::properties(), M::persistence()) } else { Default::default() };
        self.judges.then(|| Claims { invariants: M::invariants(), refinements: M::refinements(), properties, persistence, antecedents: M::antecedents(), constraints: M::constraints() })
    }

    fn expand<M: Model<State = S>>(&self, claims: Option<&Claims<S>>, room: &mut tree::Room, Sent(mut share): Sent<Share<S>>) -> Sent<Share<S>> {
        let rows = self.rows.as_ref().expect("a share is of states with rows");
        let mut tree = share.tree.as_ref().expect("a share is of states with roots").reading(room);
        let ask = claims.map(|all| Ask {
            invariants: &all.invariants,
            refinements: &all.refinements,
            properties: &all.properties,
            persistence: &all.persistence,
            antecedents: &all.antecedents,
            witnessed: &self.witnessed,
        });
        let hand = Hand { rows: Some(rows), symmetry: &self.symmetry, processes: self.processes, raw: self.raw, states: self.states };
        share.states.clear();
        share.steps.clear();
        let mut read = tree::Read::default();
        for (id, &root) in (share.first..).zip(&share.roots) {
            tree.tree().read_over(root, &mut read).unwrap_or_else(|| replay_diverged());
            let state = Box::new(rows.decode(read.words()).unwrap_or_else(|| replay_diverged()));
            // One that panics is left to the search, which says so.
            let within = claims.and_then(|all| first_broken("constraint", &all.constraints, &state).ok()).map(|broken| broken.is_none());
            // The search goes on from the first state in any case, and from no other outside.
            if within == Some(false) && id != 0 {
                share.states.push(Expansion { state: None, within, rest: None, events: share.steps.events.len(), saw: share.steps.saw.len() });
                continue;
            }
            let rest = expand::<M>(&state, Some(&read), &hand, (ask, Some(&mut tree)), None, &mut share.steps);
            // A wide state goes on from where its thread stopped, so the search needs it.
            let state = (self.here || rest.is_some()).then_some(state);
            share.states.push(Expansion { state, within, rest, events: share.steps.events.len(), saw: share.steps.saw.len() });
        }
        drop(tree);
        Sent(share)
    }
}

/// Moves what a thread made to the thread that waits for it. `Rows` is only made for a `Send` state,
/// see `rows::Rows::of`, and a share holds nothing but states, strings and numbers.
struct Sent<T>(T);
unsafe impl<T> Send for Sent<T> {}

/// A model's rows, the tree of every state kept and the root of each, which states 0 up to its
/// length have.
struct Kept<S> {
    rows: rows::Rows<S>,
    tree: Arc<tree::Shared>,
    roots: bits::List,
    /// The state of each root.
    index: tree::Index,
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
}

/// What a thread asks of each step: the invariants, the guards not yet seen and the two sides of the
/// liveness properties of its state, and the refinements and transitions of both its states.
pub(crate) struct Ask<'a, S> {
    invariants: &'a [Invariant<S>],
    refinements: &'a [Box<dyn Refinement<S>>],
    properties: &'a [LeadsTo<S>],
    persistence: &'a [Invariant<S>],
    antecedents: &'a [Invariant<S>],
    witnessed: &'a Witnessed,
}

impl<S> Clone for Ask<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for Ask<'_, S> {}

/// What the invariants say of a state: which hold, and which answered instead of panicking. And
/// whether every refinement and transition allows the step to it.
#[derive(Clone, Copy)]
pub(crate) struct Judged {
    allowed: bool,
    /// What `sides` gives for a state that may be new.
    sides: Option<u64>,
    holds: u64,
    answered: u64,
}

impl Judged {
    /// Whether asking the invariants again, as the search does, would find nothing.
    fn clean(self, asked: &[Asked]) -> bool {
        asked.iter().enumerate().all(|(k, asked)| match asked {
            Asked::Nothing => true,
            Asked::Panics => self.answered >> k & 1 == 1,
            Asked::All => self.holds >> k & 1 == 1,
        })
    }
}

fn judge<S>(claims: Ask<'_, S>, from: &S, state: &S, may_be_new: bool) -> Judged {
    let allowed = claims.refinements.iter().all(|r| matches!(ask(r.noun(), r.name(), || r.check_step(from, state)), Ok(Ok(()))));
    let sides = if may_be_new { sides(claims.properties, claims.persistence, state) } else { None };
    let mut judged = Judged { allowed, sides, holds: 0, answered: 0 };
    for (k, invariant) in claims.invariants.iter().enumerate() {
        if let Ok(holds) = ask("invariant", &invariant.name, || (invariant.holds)(state)) {
            judged.answered |= 1 << k;
            judged.holds |= u64::from(holds) << k;
        }
    }
    judged
}

/// Whether both sides of every property fit a word, as [`sides`] writes them.
fn sides_fit(properties: usize, persistence: usize) -> bool {
    2 * properties + persistence <= 64
}

/// Both sides of each property in a state, and then what is to hold for ever, from the low bit up.
/// None if one of them panics, or if there are too many.
fn sides<S>(properties: &[LeadsTo<S>], persistence: &[Invariant<S>], state: &S) -> Option<u64> {
    if !sides_fit(properties.len(), persistence.len()) {
        return None;
    }
    let both = properties.iter().flat_map(|property| [(&property.name, &property.p), (&property.name, &property.q)]);
    let all = both.chain(persistence.iter().map(|property| (&property.name, &property.holds)));
    all.enumerate().try_fold(0, |bits, (k, (name, holds))| Some(bits | u64::from(ask("property", name, || holds(state)).ok()?) << k))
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
    root: Option<u32>,
    known: Option<u32>,
    sender: u16,
    spurious: bool,
}

/// Takes every step of every process from `state`, up to `WIDE`, and adds what they did to `steps`.
/// Gives where they go on. With `claims`, asks them of each step.
fn expand<M: Model>(
    state: &M::State, from: Option<&tree::Read>, hand: &Hand<'_, M::State>, (claims, mut tree): (Option<Ask<'_, M::State>>, Option<&mut tree::Reading<'_>>),
    start: Option<Rest>, steps: &mut Steps<M::State>,
) -> Option<Rest> {
    let Steps { events, saw, words, spare } = steps;
    let wide = events.len() + WIDE;
    let (first, mut start) = match start {
        Some(Rest { pid, choice, prefix }) => (pid, Some((choice, prefix))),
        None => (0, None),
    };
    for pid in first..hand.processes {
        let (mut choice, prefix) = start.take().unwrap_or((0, Vec::new()));
        // A spec makes every step of an action at once. They are read where they lie, as a step
        // whose tree the tree already has, and whose invariants hold, needs no state of its own.
        let all = match catch_unwind(AssertUnwindSafe(|| M::steps(state, pid))) {
            Ok(Some(all)) => Ok(all),
            Ok(None) => Err(None),
            // As `step` would have: it panics before its first choice.
            Err(payload) if payload.is::<StepLimit>() => Err(Some(What::StepLimit)),
            Err(_) => {
                let message = PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default();
                Err(Some(What::Panic { message, choices: Vec::new() }))
            }
        };
        match all {
            Ok(all) => {
                let sender = if M::is_strong(pid) { STRONG_PROCESS } else { NO_SENDER };
                if all.is_empty() && choice == 0 {
                    if events.len() >= wide {
                        return Some(Rest { pid, choice, prefix: Vec::new() });
                    }
                    events.push(Some(Event { pid, choice, race: crate::hb::take(), what: What::Stopped(Status::Blocked) }));
                }
                for next in all.iter().skip(choice) {
                    if events.len() >= wide {
                        return Some(Rest { pid, choice, prefix: Vec::new() });
                    }
                    let race = crate::hb::take();
                    let what = What::Ran(ran::<M>(state, Stepped::Lent(next), (sender, false), from, hand, claims, (words, tree.as_deref_mut(), saw)).0);
                    events.push(Some(Event { pid, choice, race, what }));
                    choice += 1;
                }
            }
            Err(Some(what)) => {
                if choice == 0 {
                    events.push(Some(Event { pid, choice, race: crate::hb::take(), what }));
                }
            }
            Err(None) => {
                let mut steps = Successors::<M> { state, pid, prefix: Some(prefix), spare: spare.take() };
                loop {
                    if events.len() >= wide {
                        match steps.prefix.take() {
                            Some(prefix) => return Some(Rest { pid, choice, prefix }),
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
    None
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
    let raw = hand.raw.then(|| Box::new((*next).clone()));
    let next = if hand.symmetry.is_none() { next } else { Stepped::Own(Box::new(hand.symmetry.canonical::<M>(*next.into_box()).0)) };
    let (root, known, prints) = match hand.rows {
        None => (None, None, Some(fingerprint_pair(&*next))),
        Some(rows) => {
            words.clear();
            rows.encode(&next, words);
            match tree.and_then(|tree| tree.add(words, from)) {
                Some(tree::Added { root, known }) => (Some(root), known, None),
                None => (None, None, Some(tree::prints(words))),
            }
        }
    };
    let judged = claims.map(|claims| {
        claims.witnessed.ask(claims.antecedents, &*next, saw);
        judge(claims, state, &next, known.is_none())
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

fn replay_choice<M: Model>(state: &M::State, pid: usize, choice: usize) -> M::State {
    let step = successors::<M>(state, pid).nth(choice);
    // Replay must not report a race on the next real edge.
    crate::hb::take();
    let Some(Ok(Step::Ran(next))) = step else { replay_diverged() };
    *next.state
}

struct Explorer<M: Model> {
    name: String,
    processes: usize,
    invariants: Vec<Invariant<M::State>>,
    antecedents: Vec<Invariant<M::State>>,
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
    found: RefCell<Found>,
    asked_invariants: Vec<Asked>,
    asked_refinements: Vec<Asked>,
    again: again::Again<M::State>,
    /// The search ends at this many states.
    limit: usize,
    widths: Widths,
    /// The packed row of each state, for a model that writes rows. Its fingerprints are then those
    /// of the packed row.
    rows: Option<Kept<M::State>>,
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
            kept: vec![false; properties.len()],
            persistent_at_rest: vec![true; persistence.len()],
            fair: (0..processes).filter(|&p| M::is_fair(p)).fold(0, |mask, p| mask | 1 << p),
        });
        Explorer {
            name: name.to_string(),
            processes,
            asked_invariants: Vec::new(),
            asked_refinements: Vec::new(),
            again: again::Again::new(),
            limit: options.max_states,
            until: options.until.clone(),
            every_failure: options.every_failure,
            widths: Widths::default(),
            invariants: M::invariants(),
            antecedents: M::antecedents(),
            witnessed: Arc::new(Witnessed::new(M::antecedents().len())),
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
            rows: Self::writes_rows().map(|(rows, width)| {
                // A budget of its own bounds the tree too: half of it, so that the tree and the
                // discovery log that takes over once the tree is full stay within one and a half
                // budgets. Without the tree, states are replayed in this thread alone.
                let may_take: fn(u64) -> bool = match tree_budget() {
                    None => memory::has_room_for,
                    Some(bytes) => {
                        memory::budget_tree(bytes / 2);
                        memory::tree_may_take
                    }
                };
                let tree = tree::Tree::new(width, may_take);
                Kept { rows, tree: Arc::new(tree::Shared::new(tree)), roots: bits::List::default(), index: tree::Index::default() }
            }),
        }
    }

    /// Whether the model writes its states as rows that read back the same, which the initial state
    /// is asked to show. `DANGER_STATE_ROWS=0` turns rows off.
    fn writes_rows() -> Option<(rows::Rows<M::State>, usize)> {
        if std::env::var_os("DANGER_STATE_ROWS").is_some_and(|v| v == "0") {
            return None;
        }
        let rows = M::rows()?;
        let init = M::init();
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
    fn keep(&mut self, state: Option<Box<M::State>>, root: Option<u32>, step: (usize, usize, usize), prints: (u64, u64), cursor: usize) -> io::Result<()> {
        if let (Some(kept), Some(root)) = (&mut self.rows, root) {
            let id = kept.roots.len();
            if id + 1 == self.history.len() && kept.index.add(root, id, &kept.tree) && kept.roots.push(root) {
                return Ok(());
            }
        }
        // From here on the log finds states by their fingerprints.
        let prints = root.and_then(|root| self.prints_of(root)).unwrap_or(prints);
        self.fatten(Some(prints))?;
        let state = state.unwrap_or_else(|| self.stepped(step.0, step.1, step.2));
        self.remember(*state, cursor)
    }

    /// The fingerprints of the state whose tree has this root.
    fn prints_of(&self, root: u32) -> Option<(u64, u64)> {
        let kept = self.rows.as_ref()?;
        Some(kept.tree.read().read(root).unwrap_or_else(|| replay_diverged()).prints())
    }

    /// Goes on with a tree that shares more nodes, once the search has many states and has learned from the
    /// first of them which words of a row change together. It gives every state a root in the new tree. States
    /// keep their numbers, so nothing else of the search changes. True if there is a new tree.
    fn reorder(&mut self, learning: &mut Learning, threads: usize) -> bool {
        let Some(kept) = self.rows.as_mut().filter(|kept| kept.roots.len() == self.history.len()) else { return false };
        let order = match std::mem::replace(learning, Learning::Over) {
            Learning::Waits if kept.roots.len() < LEARN_AT => {
                *learning = Learning::Waits;
                return false;
            }
            Learning::Waits => {
                let (tree, roots) = (Arc::clone(&kept.tree), kept.roots.iter().take(LEARN_FROM).collect::<Vec<_>>());
                let learn = move || tree.better_order(&roots);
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
        let Some((tree, roots)) = order.and_then(|order| kept.tree.reordered(order, &kept.roots.iter().collect::<Vec<_>>(), threads)) else { return false };
        let mut index = tree::Index::default();
        let mut list = bits::List::default();
        if !roots.into_iter().enumerate().all(|(id, root)| index.add(root, id, &tree) && list.push(root)) {
            return false;
        }
        let old = std::mem::replace(&mut kept.tree, Arc::new(tree));
        old.read().give_back();
        (kept.roots, kept.index) = (list, index);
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
            let read = old.read(root).unwrap_or_else(|| replay_diverged());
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
        self.history.fatten(|id| match kept.roots.get(id) {
            Some(root) => kept.tree.read().read(root).unwrap_or_else(|| replay_diverged()).prints(),
            None => last.expect("only the newest state has no tree"),
        })
    }

    fn common(&self) -> Common<M::State> {
        Common {
            rows: self.rows.as_ref().map(|kept| kept.rows.clone()),
            symmetry: self.symmetry.clone(),
            processes: self.processes,
            raw: !self.symmetry.is_none() && !self.refinements.is_empty(),
            states: !sides_fit(self.properties.len(), self.persistence.len()),
            here: !(self.constraints.is_empty() && self.refinements.is_empty() || self.judges()),
            judges: self.judges(),
            live: self.liveness.is_some(),
            witnessed: Arc::clone(&self.witnessed),
        }
    }

    /// Whether the threads that take the steps ask the claims of them. Relabeled states are asked about
    /// each relabeling, which only the search does.
    fn judges(&self) -> bool {
        self.symmetry.is_none() && self.invariants.len() <= 64
    }

    /// The steps of a state without a tree, or the next steps of one wider than `WIDE`, taken in this
    /// thread.
    fn expand_here(&self, state: &M::State, from: Option<Rest>, steps: &mut Steps<M::State>) -> Option<Rest> {
        let mut room = tree::Room::default();
        let mut tree = self.rows.as_ref().map(|kept| kept.tree.reading(&mut room));
        let hand = Hand {
            rows: self.rows.as_ref().map(|kept| &kept.rows),
            symmetry: &self.symmetry,
            processes: self.processes,
            raw: !self.symmetry.is_none() && !self.refinements.is_empty(),
            states: !sides_fit(self.properties.len(), self.persistence.len()),
        };
        expand::<M>(state, None, &hand, (None, tree.as_mut()), from, steps)
    }

    /// The next states to hand out, from `first` on: as many as one thread takes, of those that have
    /// trees. False once the search is `ahead` enough, or for a few while others are out.
    fn share(&mut self, first: usize, current: usize, threads: usize, share: &mut Share<M::State>) -> io::Result<bool> {
        let Some(kept) = &self.rows else { return Ok(false) };
        let left = kept.roots.len().min(self.history.len()).min(current + AHEAD * threads).saturating_sub(first);
        let count = left.min(if left >= threads * MOST { MOST } else { SHARE });
        if count == 0 || count < SHARE && first > current {
            return Ok(false);
        }
        // The steps to take again are taken before the state's own, as the search always did, so a step
        // that reads a file sees it as the search left it.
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
        share.roots.clear();
        share.roots.extend((first..first + count).filter_map(|id| kept.roots.get(id)));
        Ok(true)
    }

    /// The memory that the search keeps of the states it has seen: the discovery log, the tree, and
    /// the roots with their index.
    fn kept_bytes(&self) -> (usize, usize, usize) {
        let (tree, index) = self.rows.as_ref().map_or((0, 0), |kept| {
            let tree = kept.tree.read();
            (tree.bytes(), tree.name_bytes() + kept.roots.bytes())
        });
        (self.history.bytes(), tree, index)
    }

    /// The state of a step that the search kept only as its tree.
    fn stepped(&self, current: usize, pid: usize, choice: usize) -> Box<M::State> {
        let from = self.state(current).unwrap_or_else(|_| replay_diverged());
        Box::new(self.canonical(replay_choice::<M>(&from, pid, choice)).0)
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
    fn record_sides(&mut self, sides: u64) {
        let Some(live) = &mut self.liveness else { return };
        let n = live.p.len();
        let bit = |k: usize| sides >> k & 1 == 1;
        for k in 0..n {
            live.p[k].push(bit(2 * k));
            live.q[k].push(bit(2 * k + 1));
        }
        for (k, flags) in live.persistent.iter_mut().enumerate() {
            flags.push(bit(2 * n + k));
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
        let mut state = M::init();
        for (number, &(pid, choice)) in path.iter().enumerate() {
            if choice == 0 {
                // No previous alternatives to enumerate. The intermediate
                // state is private to this replay, so step it in place.
                let ran = catch_unwind(AssertUnwindSafe(|| M::step(&mut state, pid, &mut Oracle::new(Vec::new()))));
                crate::hb::take();
                if !matches!(ran, Ok(Status::Ran)) { replay_diverged() }
            } else {
                state = replay_choice::<M>(&state, pid, choice);
            }
            state = self.canonical(state).0;
            show(number + 1, &state);
        }
        state
    }

    fn state(&self, id: usize) -> io::Result<Rc<M::State>> {
        if let Some((kept, root)) = self.rows.as_ref().and_then(|kept| Some((kept, kept.roots.get(id)?))) {
            let read = kept.tree.read().read(root).unwrap_or_else(|| replay_diverged());
            return Ok(Rc::new(kept.rows.decode(read.words()).unwrap_or_else(|| replay_diverged())));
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
        if self.fingerprints(&state).0 != self.history.record(id)?.hash { replay_diverged() }
        Ok(Rc::new(state))
    }

    fn run(&mut self, options: &Options) -> io::Result<Verdict> {
        let searched = catch_unwind(AssertUnwindSafe(|| {
            let end = self.search(options);
            if !self.failed() && matches!(end, Ok(Verdict::Incomplete | Verdict::SlowStorage)) {
                self.found.get_mut().growing = self.growing()?;
            }
            end
        }));
        let hidden = match &searched {
            Err(payload) if payload.is::<Diverged>() => Some("the same steps from the same states do not always end the same".to_owned()),
            _ => self.again.differs::<M>(&self.invariants).map(|(who, at)| format!("the step of {who} from {at} does not always end the same from the same state")),
        };
        if let Some(why) = hidden {
            let why = format!("{why}, so it depends on something that is neither `shared` nor `aux` nor a local, such as a file, the environment, a clock or a global of a dependency");
            words::hidden(&why);
            *self.found.get_mut() = Found { hidden: Some(why), ..Found::default() };
            return Ok(Verdict::Hidden);
        }
        let end = searched.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
        if self.found.get_mut().broken.is_empty() {
            return end;
        }
        // What came after the failure takes nothing from it.
        self.found.get_mut().end = Some(end.unwrap_or_else(|error| {
            println!("State storage unavailable: {error}");
            Verdict::Storage
        }));
        Ok(Verdict::Fail)
    }

    fn failed(&self) -> bool {
        !self.found.borrow().broken.is_empty()
    }

    /// Runs the search, with threads that expand states ahead of it once there are enough to share.
    fn search(&mut self, options: &Options) -> io::Result<Verdict> {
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
            memory::give_back_blocks_over(256 << 10);
            self.decide(options, &flow, &start, &mut |share| common.expand::<M>(claims.as_ref(), &mut room, share))
        })
    }

    /// Decides every step in breadth-first order. `start` starts that many threads for `flow`, and
    /// `expand` does what they do in this one.
    fn decide(
        &mut self, options: &Options, flow: &Shares<M::State>, start: &dyn Fn(usize), expand: &mut Expand<'_, M::State>,
    ) -> io::Result<Verdict> {
        self.asked_invariants = vec![Asked::All; self.invariants.len()];
        self.asked_refinements = vec![Asked::All; self.refinements.len()];
        let named = |all: fn(usize) -> bool| (0..self.processes).filter(|&p| all(p)).map(M::process_name).collect::<Vec<_>>();
        let fair = self.liveness.is_some().then(|| [named(M::is_fair), named(M::is_strong)]);
        let counts = [self.processes, self.invariants.len(), self.properties.len() + self.persistence.len(), self.refinements.len()];
        let groups: Vec<_> =
            self.symmetry.groups.iter().map(|g| (M::process_name(g.start), M::process_name(g.end - 1), g.len())).collect();
        words::opening(&self.name, counts, fair, &groups);
        let init = M::init();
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
        let begun = Instant::now();
        let mut cursor = 0;
        let mut transitions: u64 = 0;
        let mut cut = 0;
        let show_progress = std::env::var_os("DANGER_CHECK_PROGRESS").is_some();
        let threads = threads();
        // The share whose states are decided now, and those to hand out again.
        let (mut ready, mut spare) = (Share::default(), Vec::new());
        let (mut asked, mut started) = (0, threads == 1);
        let mut learning = Learning::Waits;
        while cursor < self.history.len() {
            let current = cursor;
            self.widths.expand(current, self.history.len());
            cursor += 1;
            if current == ready.first + ready.states.len() {
                if self.reorder(&mut learning, threads) {
                    // The old tree goes with the last share that has it.
                    spare.iter_mut().for_each(|share: &mut Share<M::State>| share.tree = None);
                }
                asked = asked.max(current);
                // The shares of one round go to the threads a few at a time: each hand-off pays
                // one lock and one wake a fed thread where one `ask` a share paid four lock ops,
                // and the threads still start on the first shares while the search makes the rest.
                let mut batch = Vec::new();
                while asked - current <= AHEAD * threads / 2 {
                    let mut share: Share<M::State> = spare.pop().unwrap_or_default();
                    if !self.share(asked, current, threads, &mut share)? {
                        spare.push(share);
                        break;
                    }
                    asked += share.roots.len();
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
                    let rest = self.expand_here(&state, None, &mut ready.steps);
                    ready.states.push(Expansion { state: Some(Box::new((*state).clone())), within: None, rest, events: ready.steps.events.len(), saw: 0 });
                }
            }
            let at = current.checked_sub(ready.first).expect("states are decided in the order of their numbers");
            let begun_at = at.checked_sub(1).map_or((0, 0), |before| (ready.states[before].events, ready.states[before].saw));
            let expansion = &mut ready.states[at];
            let mut turn = begun_at.0..expansion.events;
            let (shipped, mut rest, within) = (expansion.state.take(), expansion.rest.take(), expansion.within);
            self.witnessed.note(&ready.steps.saw[begun_at.1..expansion.saw]);
            // Where the steps of the states after this one end, and more of a wide one go.
            let end = ready.steps.events.len();
            // The state expanded, read from its row only when it is needed.
            let mut here: Option<Rc<M::State>> = shipped.map(|state| Rc::new(*state));
            macro_rules! here {
                () => {{
                    if here.is_none() {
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
                                let overflow = is_overflow(&message);
                                let claim = if overflow { Kind::Overflow } else { Kind::Panic };
                                self.found.get_mut().crash(claim);
                                self.found.get_mut().crashers.insert(pid);
                                if self.knows(claim.slug()) {
                                    continue;
                                }
                                let who = self.shown_name(current, None, pid, &|_, _| true)?;
                                let at = M::location(here!(), pid);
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
                            next = Some(self.stepped(current, pid, choice));
                        }
                        // While every state has a root, the roots alone say which state this is, and the
                        // discovery log, which may be on disk, is not read.
                        if root.is_none() {
                            self.fatten(None)?;
                        }
                        // A lean log keeps no fingerprints.
                        let (fp, fp2) = match (prints, root) {
                            (Some(prints), _) => prints,
                            (None, Some(root)) if known.is_none() && !self.history.is_lean() => self.prints_of(root).unwrap_or_default(),
                            _ => (0, 0),
                        };
                        let whole = self.rows.as_ref().filter(|kept| kept.roots.len() == self.history.len());
                        let known = if let Some(known) = known {
                            Some(known as usize)
                        } else if let (Some(kept), Some(root)) = (whole, root) {
                            kept.index.find(root)
                        } else { self.history.find(fp, fp2, |id| {
                            if let (Some(root), Some(kept)) = (root, self.rows.as_ref().and_then(|kept| kept.roots.get(id))) {
                                return Ok(root == kept);
                            }
                            let next = match &next {
                                Some(next) => std::borrow::Cow::Borrowed(&**next),
                                None => std::borrow::Cow::Owned(*self.stepped(current, pid, choice)),
                            };
                            if let Some(same) = self.packed.as_ref().and_then(|cache| cache.matches(id, &next, &self.history)) {
                                return Ok(same);
                            }
                            Ok(*self.state(id)? == *next)
                        })? };
                        let target = match known {
                            Some(id) => id,
                            None => {
                                // Re-visiting the last admitted state is still allowed at the limit.
                                if self.history.len() >= self.limit {
                                    words::bound(self.history.len(), self.failed());
                                    return Ok(Verdict::Incomplete);
                                }
                                let id = self.admit(fp, fp2, current, pid, choice)?;
                                let clean = judged.is_some_and(|judged| judged.clean(&self.asked_invariants));
                                let sides = judged.and_then(|judged| judged.sides).filter(|_| self.liveness.is_some());
                                if next.is_none() && (self.liveness.is_some() && sides.is_none() || !clean) {
                                    next = Some(self.stepped(current, pid, choice));
                                }
                                if let Some(sides) = sides {
                                    self.record_sides(sides);
                                } else if let Some(next) = &next {
                                    if let Err(why) = self.record_properties(next) {
                                        self.unanswered(&why, id, None)?;
                                        return Ok(Verdict::Fail);
                                    }
                                }
                                if !clean {
                                    self.ask_invariants(next.as_deref().expect("read from its row"), id, transitions)?;
                                }
                                if self.found_enough() {
                                    return Ok(Verdict::Fail);
                                }
                                if self.history.len().is_multiple_of(1_000_000) {
                                    words::progress(&self.name, self.history.len(), self.history.len() - cursor, self.kept_bytes(), show_progress);
                                }
                                id
                            }
                        };
                        if !self.refinements.is_empty() && !judged.is_some_and(|judged| judged.allowed) {
                            if next.is_none() {
                                next = Some(self.stepped(current, pid, choice));
                            }
                            let next = next.as_deref().expect("just stepped to");
                            self.ask_refinements(here!(), raw.as_deref().unwrap_or(next), current, (pid, target, choice))?;
                            if self.found_enough() {
                                return Ok(Verdict::Fail);
                            }
                        }
                        if known.is_none() {
                            self.keep(next, root, (current, pid, choice), (fp, fp2), cursor)?;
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
                let Some(more) = rest.take() else { break };
                let _ = here!();
                let state = Rc::clone(here.as_ref().expect("a wide state goes with its steps"));
                ready.steps.events.truncate(end);
                rest = self.expand_here(&state, Some(more), &mut ready.steps);
                turn = end..ready.steps.events.len();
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
                let state = here!();
                let unfinished: Vec<usize> =
                    (0..self.processes).filter(|&pid| !M::is_daemon(pid) && !M::is_done(state, pid)).collect();
                let stuck = !waiting_on_lock.is_empty() || !unfinished.is_empty();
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
        }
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
            // Every state is found, so the claims about whole runs can have the room of what finds them.
            if let Some(kept) = &mut self.rows {
                kept.index = tree::Index::default();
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
            evidence();
            let (name, broken) = match k.checked_sub(self.properties.len()) {
                None => (self.properties[k].name.clone(), self.check_leads_to(k)?),
                Some(k) => (self.persistence[k].name.clone(), self.check_eventually_always(k)?),
            };
            if let Some(waits) = broken {
                let reason = match waits.late {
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
                if *next.state == *wanted { return Ok(*next.state); }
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
        let mut path = self.history.moves(at)?;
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
        let open: Vec<usize> = (0..self.properties.len()).filter(|&k| live.p[k].count_without(&live.q[k]) != 0 && !live.returns_at_goals(k)).collect();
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
        match self.properties[k].within {
            Some(most) if never.is_none() => self.check_within(k, most),
            _ => Ok(never),
        }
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
                if row.permits_stutter(live.fair) {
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
                if live.edges.row(id)?.permits_stutter(live.fair) {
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

fn bits(mask: u64) -> impl Iterator<Item = usize> {
    (0..64).filter(move |pid| mask & 1 << pid != 0)
}

impl Graph {
    /// The processes to make weakly and strongly fair so that no fair behavior stays `inside`, with
    /// none that could be left out. `None` if no fairness does it.
    fn fairness_that_settles(
        &self, fair: u64, inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Option<(u64, u64)>> {
        let (mut weak, mut strong) = (0u64, 0u64);
        while let Some((component, members)) = self.fair_component_with(fair | weak | strong, strong, inside, required)? {
            let (mut able, mut always, mut moving) = (0u64, !0u64, 0u64);
            for &s in &component {
                let row = self.row(s)?;
                able |= row.offers();
                always &= row.offers();
                moving |= row.iter().filter(|e| !e.spurious && members.contains(&e.to)).fold(0, |mask, e| mask | 1 << e.pid);
            }
            let waiting = able & !moving;
            let (more_weak, more_strong) = (waiting & always & !fair & !weak, waiting & !always & !strong);
            if more_weak | more_strong == 0 {
                return Ok(None);
            }
            weak |= more_weak;
            strong |= more_strong;
        }
        weak &= !strong;
        for pid in bits(weak | strong) {
            let (w, s) = (weak & !(1 << pid), strong & !(1 << pid));
            if self.fair_component_with(fair | w | s, s, inside, required)?.is_none() {
                (weak, strong) = (w, s);
            }
        }
        Ok(Some((weak, strong)))
    }

    fn fair_component(
        &self, fair: u64, inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Option<Component>> {
        self.fair_component_with(fair, 0, inside, required)
    }

    /// Finds a strongly connected set of `inside` states that a fair behavior can stay in forever:
    /// weak fairness for each fair process, and strong fairness for receiving from each sender.
    /// Streett-style: a component that starves some receive action loses the states where that
    /// action is enabled, and what remains is searched again. The processes in `strong` are strongly
    /// fair here even if the model does not say so.
    fn fair_component_with(
        &self, fair: u64, strong: u64, inside: &dyn Fn(usize) -> bool, required: Option<&dyn Fn(usize) -> bool>,
    ) -> io::Result<Option<Component>> {
        // Removing vertices cannot join two different components. Search
        // their remainders together in the next pass, freeing the previous
        // traversal and never recursing on the process stack.
        let mut remaining: Option<Flags> = None;
        let mut members = Flags::none(self.len())?;
        let action_of = |edge: Edge| {
            let process = !edge.spurious && strong & 1 << edge.pid != 0;
            edge.strong_action().or(process.then_some((edge.pid, STRONG_PROCESS)))
        };
        loop {
            let keep = |id| remaining.as_ref().map_or_else(|| inside(id), |set| set.get(id));
            let mut rest = Flags::none(self.len())?;
            let mut components = graph::Components::new(self, &keep);
            while let Some(component) = components.next_cycle()? {
                if required.is_some_and(|r| !component.iter().any(|&s| r(s))) {
                    continue;
                }
                component.iter().for_each(|&s| members.include(s));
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
                        if let Some(action) = action_of(edge) {
                            offered.insert(action);
                        }
                        if members.get(edge.to) {
                            stepped |= 1 << edge.pid;
                            if let Some(action) = action_of(edge) {
                                taken.insert(action);
                            }
                        }
                    }
                }
                component.iter().for_each(|&s| members.exclude(s));
                if stepped == 0 {
                    continue;
                }
                if fair & !(stepped | sometimes_disabled) != 0 {
                    continue;
                }
                let starved: HashSet<(u16, u16)> = offered.difference(&taken).copied().collect();
                if starved.is_empty() {
                    let members = component.iter().copied().collect();
                    return Ok(Some((component, members)));
                }
                for &s in &component {
                    let offers_starved = self.row(s)?.iter()
                        .filter_map(action_of)
                        .any(|action| starved.contains(&action));
                    if !offers_starved {
                        rest.include(s);
                    }
                }
            }
            if !rest.any() {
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

/// `DANGER_TRACE_JSONL=PATH`: each counterexample a spec's search prints is also written as a
/// `danger replay` trace, one action a line: the first counterexample to PATH, the k-th to PATH.k.
/// Values are written as the trace prints them (`{:?}`), which is JSON for numbers, bools and
/// arrays of them.
mod replay {
    use std::io::Write;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static WRITTEN: AtomicUsize = AtomicUsize::new(0);

    pub(super) struct Writer(std::io::BufWriter<std::fs::File>);

    impl Writer {
        pub(super) fn open() -> Option<Writer> {
            let path = std::env::var_os("DANGER_TRACE_JSONL")?;
            let k = WRITTEN.fetch_add(1, Ordering::Relaxed) + 1;
            let mut path = std::path::PathBuf::from(path);
            if k > 1 {
                let mut name = path.file_name().unwrap_or_default().to_os_string();
                name.push(format!(".{k}"));
                path.set_file_name(name);
            }
            match std::fs::File::create(&path) {
                Ok(f) => Some(Writer(std::io::BufWriter::new(f))),
                Err(e) => {
                    eprintln!("danger: cannot write the replay trace {}: {e}", path.display());
                    None
                }
            }
        }

        pub(super) fn step(&mut self, action: &str, args: &[(String, String)], before: Option<&[(String, String)]>, after: &[(String, String)]) {
            let object = |vars: &[(String, String)]| {
                let fields: Vec<String> = vars.iter().filter(|(k, _)| !k.ends_with(".pc")).map(|(k, v)| format!("{k:?}: {v}")).collect();
                format!("{{{}}}", fields.join(", "))
            };
            let args: Vec<&str> = args.iter().map(|(_, v)| v.as_str()).collect();
            let before = before.map(|b| format!(", \"before\": {}", object(b))).unwrap_or_default();
            let line = format!("{{\"action\": {action:?}, \"args\": [{}]{before}, \"after\": {}}}", args.join(", "), object(after));
            if writeln!(self.0, "{line}").and_then(|_| self.0.flush()).is_err() {
                eprintln!("danger: cannot write the replay trace");
            }
        }
    }
}

