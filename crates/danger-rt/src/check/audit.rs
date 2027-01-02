//! Runs a program with one of its breaks on, for each break, and says which breaks no claim
//! notices.
//!
//! The original program is explored once, and every step records the breaks it could have taken
//! part in. A broken program differs from the original only in those steps, so its search walks
//! the original's graph as numbers and runs code only where the break matters and in states the
//! original never reaches. Every claim already holds in the original's states.
//!
//! A break that no claim notices is a gap if something in the program can tell: a process that
//! reads what it never read at that step or has values it never had there, two processes at one
//! label that never were or that have values they never had together where they stand, a different
//! end, or progress that is lost. A load counts whether or not the program goes on to use its value,
//! because a claim can. Told apart from these are new shared values that no process ever reads, and
//! breaks that only take ends away or leave other messages waiting.

use std::cell::{Cell as Slot, RefCell};
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering};

use super::graph::{Flags, Graph};
use super::packed::{Index, Parts, Reader, Writer};
use super::{successors, Edge, Invariant, LeadsTo, Model, Refinement, StateHash, Step, StepError, Status, PANIC_MESSAGE};

mod suggest;

thread_local! {
    static ON: Slot<u32> = const { Slot::new(0) };
    static ASKED: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
    static TOUCHED: RefCell<Vec<Touch>> = const { RefCell::new(Vec::new()) };
    static SAW: RefCell<Vec<Saw>> = const { RefCell::new(Vec::new()) };
    /// The text of each value read on this thread, by its site and hash.
    static TEXTS: RefCell<HashMap<(u64, u64), String>> = RefCell::new(HashMap::new());
}

/// What the threads of one audit have in common. A process may run several audits at once.
#[derive(Clone, Copy, Default)]
struct Run {
    /// Whether steps are those of `--fine`, if this thread belongs to an audit.
    fine: Option<bool>,
    program: Option<&'static Program>,
}

/// The program that an audit is about, where its model does not say.
pub type Program = dyn std::any::Any + Send + Sync;

thread_local! {
    static RUN: Slot<Run> = const { Slot::new(Run { fine: None, program: None }) };
}

/// Until it is dropped, this thread belongs to another run than before.
struct Joined(Run);

impl Run {
    fn join(self) -> Joined {
        Joined(RUN.replace(self))
    }
}

impl Drop for Joined {
    fn drop(&mut self) {
        RUN.set(self.0);
    }
}

pub(super) fn fine() -> Option<bool> {
    RUN.get().fine
}

/// The program that this thread was told of with [`about`].
pub fn program() -> Option<&'static Program> {
    RUN.get().program
}

/// Runs `work`, in which every thread of an audit finds `program`.
pub fn about<T>(program: &'static Program, work: impl FnOnce() -> T) -> T {
    let _joined = Run { program: Some(program), ..RUN.get() }.join();
    work()
}

/// Takes note of the panics of the threads that belong to an audit, and leaves those of others.
fn silence_panics() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let before = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| if fine().is_some() { super::note_panic(info) } else { before(info) }));
    });
}

/// A value that a step read from shared state.
#[derive(Clone, Copy)]
struct Saw {
    site: u64,
    value: u64,
    what: &'static str,
}

/// An operation on shared state that is a process's next.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Touch {
    location: usize,
    writes: bool,
    site: u64,
}

/// Tells the audit that the running step begins with an operation, also when it cannot go on.
pub fn touch(location: usize, writes: bool, site: u64) {
    if ON.with(Slot::get) == 0 {
        TOUCHED.with(|all| all.borrow_mut().push(Touch { location, writes, site }));
    }
}

/// Characters that a report shows of a value that was read.
const LONGEST_TEXT: usize = 80;

fn short(text: &str) -> String {
    if text.chars().count() <= LONGEST_TEXT { text.to_string() } else { text.chars().take(LONGEST_TEXT).chain(" ..".chars()).collect() }
}

/// Tells the audit that the running step read `value` at the statement `site`.
pub fn saw<T: Hash + std::fmt::Debug>(site: u64, what: &'static str, value: &T) {
    let hash = hash_of(value);
    TEXTS.with(|texts| {
        texts.borrow_mut().entry((site, hash)).or_insert_with(|| short(&format!("{value:?}")));
    });
    SAW.with(|saw| saw.borrow_mut().push(Saw { site, value: hash, what }));
}

fn text_of(saw: Saw) -> String {
    TEXTS.with(|texts| texts.borrow().get(&(saw.site, saw.value)).cloned().unwrap_or_default())
}

fn forget() {
    SAW.with(|saw| saw.borrow_mut().clear());
}

/// What the last step read. A failed round of a loop that only tries again read nothing that
/// counts.
fn taken<M: Audited>(before: &M::State, after: &M::State, pid: usize) -> Vec<Saw> {
    let saw = SAW.with(|saw| std::mem::take(&mut *saw.borrow_mut()));
    let round = M::retry(before, pid);
    if round != 0 && round == M::retry(after, pid) { Vec::new() } else { saw }
}

/// Whether the break `number` is on. Every break has a number above zero.
pub fn broken(number: u32) -> bool {
    let on = ON.with(Slot::get);
    if on == 0 {
        ASKED.with(|asked| asked.borrow_mut().push(number));
    }
    on == number
}

/// Whether the break `number` of a claim is on. No step asks, so it is not recorded.
pub fn turned(number: u32) -> bool {
    ON.with(Slot::get) == number
}

/// A value of the state that a claim can name.
#[derive(Clone, Debug)]
pub struct Cell {
    /// Whether a claim in the source can write `expr`.
    pub nameable: bool,
    pub expr: String,
    pub ty: &'static str,
    /// The whole value this is a part or a question of, and `expr` itself for a whole one.
    pub of: String,
    /// Two of these can be compared for equality only, and `values` holds a code for each value.
    pub coded: bool,
    /// The process set and member whose local, label or end this is.
    pub member: Option<(usize, usize)>,
    /// The element of an array this is.
    pub element: Option<usize>,
    pub what: What,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum What {
    Shared,
    Aux,
    Local,
    Label,
    Done,
}

/// Stands for a value that a state does not have.
pub const OPAQUE: i64 = i64::MIN;

pub struct Look<'a, T>(pub &'a T);

pub trait Number {
    fn look(&self) -> i64;
    fn ty(&self) -> &'static str;
    fn coded(&self) -> bool {
        false
    }
}

/// A value that is no number has a code, which is never `OPAQUE`.
pub trait Anything {
    fn look(&self) -> i64;
    fn ty(&self) -> &'static str;
    fn coded(&self) -> bool {
        true
    }
}

impl<T: Hash> Anything for &Look<'_, T> {
    fn look(&self) -> i64 {
        (hash_of(self.0) >> 1) as i64
    }
    fn ty(&self) -> &'static str {
        std::any::type_name::<T>()
    }
}

macro_rules! numbers {
    ($($t:ident)*) => {$(
        impl Number for Look<'_, $t> {
            fn look(&self) -> i64 { i64::try_from(*self.0).unwrap_or(i64::MAX) }
            fn ty(&self) -> &'static str { stringify!($t) }
        }
    )*};
}
numbers!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

impl Number for Look<'_, bool> {
    fn look(&self) -> i64 {
        i64::from(*self.0)
    }
    fn ty(&self) -> &'static str {
        "bool"
    }
}

/// What the generated checker tells the audit about its states.
pub trait Audited: Model {
    /// How many breaks the checker holds.
    fn breaks() -> u32;
    /// For a break of a claim, the claim's name, which is empty for an assertion.
    fn claim(number: u32) -> Option<&'static str>;
    /// For a break that makes one operation `relaxed`, the site of that.
    fn weaker(number: u32) -> Option<u64>;
    /// Everything the process can see of itself: where it stands and its locals, but for those that
    /// a loop it is still in will set again.
    /// `None` inside a broken statement, where the original has no such position.
    fn view<H: Hasher>(s: &Self::State, pid: usize, h: &mut H) -> Option<()>;
    /// Where the process stands.
    fn place<H: Hasher>(s: &Self::State, pid: usize, h: &mut H);
    /// The loop that only tries again around the process, or zero.
    fn retry(s: &Self::State, pid: usize) -> u32;
    /// The shared and aux state.
    fn memory<H: Hasher>(s: &Self::State, h: &mut H);
    /// The messages that wait.
    fn mail<H: Hasher>(s: &Self::State, h: &mut H);
    /// The labels the process is at, one bit each.
    fn labels(s: &Self::State, pid: usize) -> u64;
    /// What one state takes in memory.
    fn bytes(s: &Self::State) -> usize;
    /// The names of those labels.
    fn label_names(pid: usize) -> Vec<&'static str>;
    fn cells(s: &Self::State) -> Vec<Cell>;
    fn values(s: &Self::State, out: &mut Vec<i64>);
    /// Each param a claim can name: its name, type and value.
    fn params() -> Vec<(&'static str, &'static str, i64)>;
    /// How to keep a state as the numbers of its components, if the model can.
    fn parts() -> Option<Box<dyn Parts<Self::State>>> {
        None
    }
}

#[derive(Clone, Copy)]
struct Link {
    to: u32,
    pid: u8,
    sender: u16,
    spurious: bool,
}

const NONE: u32 = u32::MAX;

/// The original program's reachable states and steps.
struct Original<S> {
    kept: Kept<S>,
    /// Where the steps of each process in each state start.
    rows: Vec<u32>,
    links: Vec<Link>,
    /// The set of breaks each process's steps in each state asked about.
    asked: Vec<u32>,
    sets: Vec<HashSet<u32>>,
    outside: Vec<bool>,
    seen: Seen,
    /// States whose steps are known.
    expanded: usize,
    processes: usize,
    /// The most outcomes of one step.
    ways: usize,
    covers: Vec<(String, bool)>,
}

/// Everything about the original that its processes, or its end, can show.
#[derive(Default)]
struct Seen {
    views: HashSet<u64>,
    labels: HashSet<u64>,
    together: HashSet<Together>,
    /// Where processes stand at once, and what they know there. For two or three at a time and for
    /// all.
    places: HashSet<u64>,
    joint: HashSet<u64>,
    /// Whether every three processes are compared.
    three: bool,
    ends: HashSet<u64>,
    /// What all processes know at an end, and the same with the shared state.
    last: HashSet<u64>,
    whole: HashSet<u64>,
    memories: HashSet<u64>,
    /// Each process at a label or finished, with its locals and the shared state then.
    beside: HashSet<u64>,
    /// The ends with the messages that wait there.
    mail: HashSet<u64>,
    /// What each process reads at each statement: the hash of each value, and its text.
    reads: HashMap<(usize, u64), std::collections::BTreeMap<u64, String>>,
    /// Goals that every fair run of the original reaches again and again, each with its states where it
    /// holds.
    progress: Vec<(Goal, Flags)>,
    /// Where each side of the claims about whole runs holds, as [`sides`] says it, if it is known of every
    /// state, and the breaks that a side asked about, for which that may differ.
    sides: Option<Vec<Flags>>,
    asked: HashSet<u32>,
    /// Of a program that never ends, everything it can show, and the goals that it can still reach
    /// wherever it is.
    endless: Option<Reach>,
    possible: Vec<(Goal, Flags)>,
    /// The sites of the operations that some process came to, and of those that were next at the same
    /// time as one of another process on the same location, one of the two a write. That is what
    /// a race is under sequential consistency, where only a weak access can race.
    touched: HashSet<u64>,
    raced: HashMap<u64, String>,
}

impl Seen {
    /// Notes what each process could do next in one state.
    fn next(&mut self, all: &[(usize, Touch)], name: impl Fn(usize) -> String) {
        for (k, (pid, one)) in all.iter().enumerate() {
            self.touched.insert(one.site);
            for (other, two) in &all[k + 1..] {
                if pid != other && one.location == two.location && (one.writes || two.writes) {
                    self.raced.entry(one.site).or_insert_with(|| name(*other));
                    self.raced.entry(two.site).or_insert_with(|| name(*pid));
                }
            }
        }
    }

    fn stood(&mut self, all: &[Standing]) {
        for group in groups(all, self.three) {
            self.places.insert(group.places);
            self.joint.insert(group.joint);
        }
    }

    /// Processes that know what they never knew together where they stand.
    fn apart(&self, all: &[Standing]) -> Option<Vec<usize>> {
        groups(all, self.three).into_iter().find(|g| self.places.contains(&g.places) && !self.joint.contains(&g.joint)).map(|g| g.pids)
    }
}

/// Two processes, each at a label.
type Together = [(u8, u8); 2];

/// The values that the shared and aux state takes, one set for each cell, and the labels that each
/// process stands at.
#[derive(Default, PartialEq, Debug)]
struct Reach {
    cells: Vec<usize>,
    had: Vec<HashSet<i64>>,
    labels: Vec<u64>,
}

/// Values of one cell that are told apart. A cell with more is left out.
const APART: usize = 1_024;

impl Reach {
    fn of<M: Audited>(states: impl Iterator<Item = impl std::ops::Deref<Target = M::State>>, processes: usize) -> Self {
        let mut reach = Reach { cells: Vec::new(), had: Vec::new(), labels: vec![0; processes] };
        let mut row = Vec::new();
        for (k, s) in states.enumerate() {
            if k == 0 {
                let shared = |(c, cell): (usize, Cell)| matches!(cell.what, What::Shared | What::Aux).then_some(c);
                reach.cells = M::cells(&s).into_iter().enumerate().filter_map(shared).collect();
                reach.had = vec![HashSet::new(); reach.cells.len()];
            }
            row.clear();
            M::values(&s, &mut row);
            for (had, &c) in reach.had.iter_mut().zip(&reach.cells) {
                if had.len() <= APART {
                    had.extend(row.get(c));
                }
            }
            for (pid, labels) in reach.labels.iter_mut().enumerate() {
                *labels |= M::labels(&s, pid);
            }
        }
        reach
    }

    /// The first value or label of this program that the `other` never has.
    fn beyond(&self, other: &Reach) -> Option<Lost> {
        let label = self.labels.iter().zip(&other.labels).position(|(mine, theirs)| mine & !theirs != 0);
        let value = (0..self.cells.len()).filter(|&k| self.had[k].len() <= APART).find_map(|k| {
            let gone = self.had[k].iter().filter(|v| other.had.get(k).is_some_and(|had| !had.contains(v)));
            gone.min().map(|&value| Lost::Value { cell: self.cells[k], value })
        });
        value.or(label.map(|pid| Lost::At { pid, label: (self.labels[pid] & !other.labels[pid]).trailing_zeros() }))
    }
}

/// Something that the original can show and a broken program never does.
#[derive(Clone, Copy)]
enum Lost {
    Value { cell: usize, value: i64 },
    At { pid: usize, label: u32 },
}

/// A process that finishes or comes back to a label, or a shared value that comes back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Goal {
    Done(usize),
    At { pid: usize, label: u32 },
    Value { cell: usize, value: i64 },
}

impl Goal {
    /// `row` is what `values` says of the state.
    fn holds<M: Audited>(self, s: &M::State, row: &[i64]) -> bool {
        match self {
            Goal::Done(pid) => M::is_done(s, pid),
            Goal::At { pid, label } => M::labels(s, pid) & (1 << label) != 0,
            Goal::Value { cell, value } => row.get(cell) == Some(&value),
        }
    }

    fn pid(self) -> Option<usize> {
        match self {
            Goal::Done(pid) | Goal::At { pid, .. } => Some(pid),
            Goal::Value { .. } => None,
        }
    }

    /// The same goal for another process.
    fn of(self, pid: usize) -> Self {
        match self {
            Goal::Done(_) => Goal::Done(pid),
            Goal::At { label, .. } => Goal::At { pid, label },
            Goal::Value { .. } => self,
        }
    }

    fn expr<M: Audited>(self) -> String {
        let name = |pid: usize| {
            let name = M::process_name(pid);
            if name.ends_with(']') { name } else { format!("{name}[0]") }
        };
        match self {
            Goal::Done(pid) => format!("{}.done()", name(pid)),
            Goal::At { pid, label } => format!("{}.at({})", name(pid), M::label_names(pid)[label as usize]),
            Goal::Value { cell, value } => {
                let cells = M::cells(&M::init());
                match (cells[cell].ty, value) {
                    ("bool", 0) => format!("!{}", cells[cell].expr),
                    ("bool", _) => cells[cell].expr.clone(),
                    _ => format!("{} == {value}", cells[cell].expr),
                }
            }
        }
    }
}

struct Claims<S> {
    invariants: Vec<Invariant<S>>,
    steps: Vec<Box<dyn Refinement<S>>>,
    leads_to: Vec<LeadsTo<S>>,
    persistence: Vec<Invariant<S>>,
    constraints: Vec<Invariant<S>>,
}

impl<S> Claims<S> {
    fn of<M: Model<State = S>>() -> Self {
        Claims {
            invariants: M::invariants(),
            steps: M::refinements(),
            leads_to: M::properties(),
            persistence: M::persistence(),
            constraints: M::constraints(),
        }
    }

    fn within(&self, s: &S) -> bool {
        self.constraints.iter().all(|c| quietly(|| (c.holds)(s)).unwrap_or(false))
    }
}

fn message() -> String {
    PANIC_MESSAGE.with(|m| m.borrow_mut().take()).unwrap_or_default()
}

/// The answer of code from the model, or its fault.
fn quietly<T>(ask: impl FnOnce() -> T) -> Result<T, String> {
    let answered = std::panic::catch_unwind(std::panic::AssertUnwindSafe(ask));
    // A fault of model code is its answer. A real panic the hook recorded is the answer too, with
    // the hook's message: take_fault would drain the message of a panic that is no fault.
    if super::faulted() {
        return Err(super::take_fault().unwrap_or_default());
    }
    answered.map_err(|_| message())
}

fn panic_claim(message: &str) -> &'static str {
    if super::is_overflow(message) || message.contains("overflowed") { "overflow" } else { "panic" }
}

fn hash_with(kind: u64, fill: impl FnOnce(&mut StateHash)) -> u64 {
    let mut h = StateHash::default();
    h.write_u64(kind);
    fill(&mut h);
    h.finish()
}

fn hash_of<S: Hash>(s: &S) -> u64 {
    hash_with(0, |h| s.hash(h))
}

fn view_hash<M: Audited>(s: &M::State, pid: usize) -> Option<u64> {
    let mut known = true;
    let hash = hash_with(1 + pid as u64, |h| known = M::view(s, pid, h).is_some());
    known.then_some(hash)
}

fn labels_hash<M: Audited>(s: &M::State, processes: usize) -> u64 {
    hash_with(2, |h| (0..processes).for_each(|pid| h.write_u64(M::labels(s, pid))))
}

fn set_of(name: &str) -> &str {
    name.split('[').next().unwrap_or_default()
}

/// The labels of one name that two processes are at together, which is how a model marks a region
/// that excludes others. Any other pair of labels is at once or not by the accident of where the
/// source puts them.
fn together<M: Audited>(s: &M::State, names: &[Vec<&'static str>]) -> Vec<Together> {
    let at = |pid: usize| {
        let bits = M::labels(s, pid);
        (0..64u8).filter(move |k| bits & (1 << k) != 0)
    };
    let mut all = Vec::new();
    for a in 0..names.len() {
        for x in at(a) {
            for b in a + 1..names.len() {
                all.extend(at(b).filter(|&y| names[a][x as usize] == names[b][y as usize]).map(|y| [(a as u8, x), (b as u8, y)]));
            }
        }
    }
    all
}

fn label_names<M: Audited>(processes: usize) -> Vec<Vec<&'static str>> {
    (0..processes).map(M::label_names).collect()
}

fn memory_hash<M: Audited>(s: &M::State) -> u64 {
    hash_with(3, |h| M::memory(s, h))
}

fn end_hash<M: Audited>(s: &M::State, processes: usize) -> u64 {
    hash_with(4, |h| {
        M::memory(s, h);
        for pid in 0..processes {
            M::is_done(s, pid).hash(h);
        }
    })
}

fn mail_hash<M: Audited>(s: &M::State, processes: usize) -> u64 {
    hash_with(5, |h| {
        h.write_u64(end_hash::<M>(s, processes));
        M::mail(s, h);
    })
}

/// What the processes know at an end, alone and with the shared state.
fn last_hashes<M: Audited>(s: &M::State, processes: usize) -> (u64, u64) {
    let last = hash_with(7, |h| (0..processes).for_each(|pid| view_hash::<M>(s, pid).hash(h)));
    (last, hash_with(8, |h| (last, memory_hash::<M>(s)).hash(h)))
}

/// Where a process stands, and what it knows there.
#[derive(Clone, Copy)]
struct Standing {
    pid: usize,
    place: u64,
    view: u64,
}

fn standing<M: Audited>(s: &M::State, processes: usize) -> Vec<Standing> {
    let of = |pid| Some(Standing { pid, place: hash_with(9 + pid as u64, |h| M::place(s, pid, h)), view: view_hash::<M>(s, pid)? });
    (0..processes).filter_map(of).collect()
}

/// Processes that stand somewhere at once: which, a hash of where, and one of what they know there.
struct Group {
    pids: Vec<usize>,
    places: u64,
    joint: u64,
}

/// Each two of them, each `three` if asked for, and all of them when there are more. A group that never
/// stood where it stands now says nothing about what its processes know, because any reordering can
/// bring that about.
fn groups(all: &[Standing], three: bool) -> Vec<Group> {
    let mut found = Vec::new();
    let mut add = |group: &[Standing]| {
        let hash = |part: fn(&Standing) -> u64| hash_with(group.len() as u64, |h| group.iter().for_each(|one| h.write_u64(part(one))));
        found.push(Group { pids: group.iter().map(|one| one.pid).collect(), places: hash(|one| one.place), joint: hash(|one| one.view) });
    };
    for a in 0..all.len() {
        for b in a + 1..all.len() {
            add(&[all[a], all[b]]);
        }
    }
    if all.len() > 3 && three {
        for a in 0..all.len() {
            for b in a + 1..all.len() {
                for c in b + 1..all.len() {
                    add(&[all[a], all[b], all[c]]);
                }
            }
        }
    }
    if all.len() > 2 {
        add(all);
    }
    found
}

/// Groups of three that are compared in all states of the original together, at most.
const THREES: usize = 30_000_000;

/// How many groups of three there are among `n`.
fn threes(n: usize) -> usize {
    n * n.saturating_sub(1) * n.saturating_sub(2) / 6
}

/// The process, if it is at a label or finished, with a hash of what it sees and the shared state.
fn beside<M: Audited>(s: &M::State, pid: usize, memory: u64) -> Option<(usize, Option<u8>, u64)> {
    let bits = M::labels(s, pid);
    let label = (bits != 0).then(|| bits.trailing_zeros() as u8);
    if label.is_none() && !M::is_done(s, pid) {
        return None;
    }
    let view = view_hash::<M>(s, pid)?;
    Some((pid, label, hash_with(6, |h| (view, memory).hash(h))))
}

/// What a state in which no process can move breaks, if anything.
fn stopped<M: Model>(s: &M::State, processes: usize) -> Option<(&'static str, String)> {
    let stuck: Vec<String> = (0..processes)
        .filter(|&pid| {
            let on_lock = || successors::<M>(s, pid).any(|step| matches!(step, Ok(Step::Stopped(Status::BlockedOnLock))));
            (!M::is_daemon(pid) && !M::is_done(s, pid)) || on_lock()
        })
        .map(M::process_name)
        .collect();
    crate::hb::take();
    if !stuck.is_empty() {
        return Some(("deadlock", format!("{} can never move again", stuck.join(" and "))));
    }
    M::leaked(s).map(|why| ("leak", why))
}

enum Failure {
    Broken { claim: String, why: String },
    Refused(String),
    Unfinished(String),
}

impl<S: Clone + Eq + Hash> Original<S> {
    /// The states in which it ends.
    fn ends(&self) -> impl Iterator<Item = Held<'_, S>> {
        (0..self.expanded as u32)
            .filter(|&id| !self.outside[id as usize] && (0..self.processes).all(|pid| self.links(id, pid).is_empty()))
            .map(|id| self.kept.state(id as usize))
    }

    /// Without `compares`, no break is held against it, and what it shows is not kept.
    fn explore<M: Audited<State = S>>(limit: usize, compares: bool) -> Result<Self, Failure> {
        let claims = Claims::of::<M>();
        let init = M::init();
        let processes = M::processes(&init);
        let mut all = Original {
            kept: Kept::new(M::parts()),
            rows: vec![0],
            links: Vec::new(),
            asked: Vec::new(),
            sets: vec![HashSet::new()],
            outside: Vec::new(),
            seen: Seen::default(),
            expanded: 0,
            processes,
            ways: 0,
            covers: Vec::new(),
        };
        let cover_goals: Vec<_> = M::antecedents().into_iter().filter(|a| a.name.starts_with('\u{1e}')).collect();
        let mut cover_seen = vec![false; cover_goals.len()];
        let mut note_covers = |s: &S| {
            for (k, g) in cover_goals.iter().enumerate() {
                if !cover_seen[k] && quietly(|| (g.holds)(s)) == Ok(true) {
                    cover_seen[k] = true;
                }
            }
        };
        note_covers(&init);
        let first = all.kept.note(&init);
        all.kept.push(first, &init);
        let mut known: HashMap<Vec<u32>, u32> = HashMap::from([(Vec::new(), 0)]);
        let fail = |claim: &str, why: String| Failure::Broken { claim: claim.to_string(), why };
        let holds = |s: &S| {
            for i in &claims.invariants {
                match quietly(|| (i.holds)(s)) {
                    Ok(true) => {}
                    Ok(false) => return Err(fail(&i.name, "it is false in a reachable state".into())),
                    Err(why) => return Err(fail(&i.name, why)),
                }
            }
            Ok(())
        };
        holds(&init)?;
        for step in &claims.steps {
            if let Ok(Err(why)) | Err(why) = quietly(|| step.check_init(&init)) {
                return Err(fail(step.name(), why));
            }
        }
        let mut race = None;
        while all.expanded < all.kept.len() && all.kept.len() < limit {
            let at = all.expanded;
            let state = all.kept.near(at);
            let outside = at != 0 && !claims.within(&state);
            all.outside.push(outside);
            let first = all.links.len();
            let mut touches: Vec<(usize, Touch)> = Vec::new();
            for pid in 0..processes {
                ASKED.with(|a| a.borrow_mut().clear());
                forget();
                if !outside {
                    for (way, stepped) in successors::<M>(&state, pid).enumerate() {
                        all.ways = all.ways.max(way + 1);
                        race = race.or(crate::hb::take());
                        let next = match stepped {
                            Ok(Step::Ran(next)) => next,
                            Ok(Step::Stopped(_)) => {
                                forget();
                                continue;
                            }
                            Err(StepError::StepLimit) => return Err(Failure::Unfinished("one step runs too long".into())),
                            Err(StepError::Panic { message, .. }) => return Err(fail(panic_claim(&message), message)),
                        };
                        for saw in if compares { taken::<M>(&state, &next.state, pid) } else { Vec::new() } {
                            all.seen.reads.entry((pid, saw.site)).or_default().entry(saw.value).or_insert_with(|| text_of(saw));
                        }
                        let hash = all.kept.note(&next.state);
                        let had = all.kept.find(hash, &next.state);
                        if had.is_none() {
                            holds(&next.state)?;
                            note_covers(&next.state);
                        }
                        for step in &claims.steps {
                            if let Ok(Err(why)) | Err(why) = quietly(|| step.check_step(&state, &next.state)) {
                                return Err(fail(step.name(), why));
                            }
                        }
                        let to = had.unwrap_or(all.kept.len() as u32);
                        if had.is_none() {
                            all.kept.push(hash, &next.state);
                        }
                        all.links.push(Link { to, pid: pid as u8, sender: next.sender, spurious: next.spurious });
                    }
                }
                for touch in TOUCHED.with(|all| std::mem::take(&mut *all.borrow_mut())) {
                    if !touches.contains(&(pid, touch)) {
                        touches.push((pid, touch));
                    }
                }
                let mut set = ASKED.with(|a| a.borrow().clone());
                set.sort_unstable();
                set.dedup();
                let fresh = known.len() as u32;
                let set = *known.entry(set).or_insert_with_key(|set| {
                    all.sets.push(set.iter().copied().collect());
                    fresh
                });
                all.asked.push(set);
                all.rows.push(all.links.len() as u32);
            }
            if compares {
                all.seen.next(&touches, M::process_name);
            }
            if first == all.links.len() && !outside {
                if let Some((claim, why)) = stopped::<M>(&state, processes) {
                    return Err(fail(claim, why));
                }
                if compares {
                    all.seen.ends.insert(end_hash::<M>(&state, processes));
                    all.seen.mail.insert(mail_hash::<M>(&state, processes));
                    let (last, whole) = last_hashes::<M>(&state, processes);
                    all.seen.last.insert(last);
                    all.seen.whole.insert(whole);
                }
            }
            all.expanded += 1;
        }
        if let Some(race) = race {
            return Err(Failure::Refused(race));
        }
        all.kept.settle();
        all.covers = cover_goals
            .into_iter()
            .zip(cover_seen)
            .map(|(g, hit)| (g.name['\u{1e}'.len_utf8()..].to_owned(), hit))
            .collect();
        if !compares {
            return Ok(all);
        }
        let names = label_names::<M>(processes);
        all.seen.three = threes(processes).saturating_mul(all.kept.len()) <= THREES;
        for state in all.kept.states() {
            let state: &S = &state;
            all.seen.views.extend((0..processes).filter_map(|pid| view_hash::<M>(state, pid)));
            if all.seen.labels.insert(labels_hash::<M>(state, processes)) {
                all.seen.together.extend(together::<M>(state, &names));
            }
            all.seen.stood(&standing::<M>(state, processes));
            let memory = memory_hash::<M>(state);
            all.seen.memories.insert(memory);
            all.seen.beside.extend((0..processes).filter_map(|pid| beside::<M>(state, pid, memory)).map(|(_, _, hash)| hash));
        }
        if all.seen.ends.is_empty() && all.complete() {
            all.seen.endless = Some(Reach::of::<M>(all.kept.states(), processes));
        }
        Ok(all)
    }

    /// What the checker says of the program with the operation at `site` made `relaxed`: it refuses it
    /// if that races, and a program without a race runs as before.
    fn relaxed(&self, site: u64) -> Answer<S> {
        match self.seen.raced.get(&site) {
            Some(other) => Answer::Refused(format!("it then races with an access by {other}")),
            None if !self.complete() => Answer::Undecided(TOO_MANY.into()),
            None if self.seen.touched.contains(&site) => Answer::Same,
            None => Answer::Unreached,
        }
    }

    /// Whether the claim of that name, which a break has changed, still holds.
    fn with_claim(&self, claims: &Claims<S>, name: &str) -> Answer<S> {
        let noticed = || Answer::Noticed { claim: name.to_string(), run: Vec::new() };
        for claim in claims.invariants.iter().filter(|i| i.name == name) {
            if !self.kept.states().all(|s| matches!(quietly(|| (claim.holds)(&s)), Ok(true))) {
                return noticed();
            }
        }
        for claim in claims.steps.iter().filter(|s| s.name() == name) {
            if !matches!(quietly(|| claim.check_init(&self.kept.state(0))), Ok(Ok(()))) {
                return noticed();
            }
            for id in 0..self.expanded as u32 {
                for link in (0..self.processes).flat_map(|pid| self.links(id, pid)) {
                    let (from, to) = (&self.kept.state(id as usize), &self.kept.state(link.to as usize));
                    if !matches!(quietly(|| claim.check_step(from, to)), Ok(Ok(()))) {
                        return noticed();
                    }
                }
            }
        }
        if self.complete() { Answer::Untested } else { Answer::Undecided(TOO_MANY.into()) }
    }

    fn complete(&self) -> bool {
        self.expanded == self.kept.len()
    }

    fn cell(&self, id: u32, pid: usize) -> usize {
        id as usize * self.processes + pid
    }

    fn asks(&self, id: u32, pid: usize, number: u32) -> bool {
        self.sets[self.asked[self.cell(id, pid)] as usize].contains(&number)
    }

    fn links(&self, id: u32, pid: usize) -> &[Link] {
        let at = self.cell(id, pid);
        &self.links[self.rows[at] as usize..self.rows[at + 1] as usize]
    }
}

/// One step of a run, as an agent reads it.
struct Shown {
    who: String,
    from: String,
    changes: Vec<String>,
}

enum Answer<S> {
    /// A claim fails on a real run of the broken program.
    Noticed { claim: String, run: Vec<Shown> },
    /// The checker gives no pass, though no claim fails.
    Refused(String),
    /// Nothing in the program can tell.
    Same,
    /// The program shows nothing new, and some of what it could show is out of reach.
    Fewer(String),
    /// Only messages that nobody receives differ.
    Unreceived,
    Unnoticed(Gap<S>),
    /// Shared state has values it never had, and no process reads them.
    Unread(Gap<S>),
    Undecided(String),
    Unreached,
    /// A claim with a comparison turned around still holds.
    Untested,
}

struct Gap<S> {
    differs: String,
    run: Vec<Shown>,
    /// States only the broken program reaches, the one that shows the difference first.
    states: Vec<S>,
    /// The state it ends in, as the original never does, though it may pass through it.
    ended: Option<S>,
    lost: Option<Goal>,
    /// The values the difference was put in words with, as a claim names them.
    odd: Vec<String>,
    /// A condition that held at a line whenever the original stood there, and does not now.
    here: Option<(u32, String)>,
    /// What to do when no claim about the states can tell.
    hint: String,
}

/// A difference in words, and the values those words name.
type Told = (String, Vec<String>);

/// What the original's states, and the new states of one broken program, may take in memory. The
/// bound is a number of states found from the size of one, so it is the same on every machine.
const ORIGINAL_BYTES: usize = 3 << 29;
const FRESH_BYTES: usize = 1 << 27;
/// How many times as many new states a broken program may have at the second look, if the first left
/// it undecided. Second looks that are taken side by side have a part of that together, and one that
/// finds none left is taken again alone.
const AGAIN: usize = 16;
const TOGETHER: usize = AGAIN / 4;
/// States of a quick audit, whose checker is built without optimization.
const QUICK_STATES: usize = 2_000;
/// Schedules followed past the bound of a search, the steps of one, the steps of all of them for
/// one broken program, and the ways to take one step that are looked at.
const DIVES: usize = 64;
const DIVE_LENGTH: usize = 2_000;
const DIVE_STEPS: usize = 40_000;
const DIVE_WAYS: usize = 64;
/// Outcomes of one step of a broken program that are followed, on top of four times as many as the
/// original has. A break can leave a loop that only chooses.
const WAYS: usize = 4_096;
/// Broken programs searched at the same time, at most.
const THREADS: usize = 8;

/// Values that a report lists before it says there are others.
const KNOWN: usize = 4;

/// Ways in which the original's states differ from a new one that are compared to find the values
/// that tell it apart, and the most values that a report lists for that.
const COMPARED: usize = 100_000;
const TOLD: usize = 4;

const TOO_MANY: &str = "the original program has more states than the audit explores";

/// A state that is kept as it is, or one put together from its components.
enum Held<'a, S> {
    Lent(&'a S),
    Own(S),
}

impl<S> std::ops::Deref for Held<'_, S> {
    type Target = S;

    fn deref(&self) -> &S {
        match self {
            Held::Lent(state) => state,
            Held::Own(state) => state,
        }
    }
}

impl<S: Clone> Held<'_, S> {
    fn into_owned(self) -> S {
        match self {
            Held::Lent(state) => state.clone(),
            Held::Own(state) => state,
        }
    }
}

/// States that were found, by number. Each is kept as the numbers of its components, and a component,
/// such as the locals of one process, is kept once however many states have it. A step changes few of
/// them. A number names one component and nothing else, so two states are the same exactly when their
/// numbers are.
struct Kept<S> {
    parts: Option<Box<dyn Parts<S>>>,
    words: Vec<u32>,
    /// Where the numbers of each state end in `words`.
    ends: Vec<usize>,
    /// The states of a model that does not name its components.
    whole: Vec<S>,
    index: Index,
    /// The numbers of the state that is expanded, and of the one that was noted last.
    near: Vec<u32>,
    now: Vec<u32>,
}

impl<S: Clone + Eq + Hash> Kept<S> {
    fn new(parts: Option<Box<dyn Parts<S>>>) -> Self {
        Kept { parts, words: Vec::new(), ends: Vec::new(), whole: Vec::new(), index: Index::default(), near: Vec::new(), now: Vec::new() }
    }

    /// An empty one with the same components.
    fn over(&self) -> Self {
        Kept::new(self.parts.as_ref().map(|parts| parts.over()))
    }

    /// Lets those that [`Kept::over`] makes share the components.
    fn settle(&mut self) {
        if let Some(parts) = &mut self.parts {
            parts.settle();
        }
    }

    fn len(&self) -> usize {
        self.ends.len() + self.whole.len()
    }

    /// The numbers of state `k`, or none if it is kept whole.
    fn row(&self, k: usize) -> &[u32] {
        match self.ends.get(k) {
            Some(&end) => &self.words[k.checked_sub(1).map_or(0, |before| self.ends[before])..end],
            None => &[],
        }
    }

    fn state(&self, k: usize) -> Held<'_, S> {
        match &self.parts {
            Some(parts) => Held::Own(parts.unpack(&mut Reader::new(self.row(k))).expect("what was written is read back")),
            None => Held::Lent(&self.whole[k]),
        }
    }

    fn states(&self) -> impl Iterator<Item = Held<'_, S>> {
        (0..self.len()).map(|k| self.state(k))
    }

    /// Says that the states noted next are close to the one with this row.
    fn beside(&mut self, row: &[u32]) {
        self.near.clear();
        self.near.extend_from_slice(row);
    }

    /// State `k`, whose steps are noted next.
    fn near(&mut self, k: usize) -> S {
        self.near.clear();
        let end = self.ends.get(k).copied().unwrap_or(0);
        let start = k.checked_sub(1).and_then(|before| self.ends.get(before).copied()).unwrap_or(0);
        self.near.extend_from_slice(&self.words[start.min(end)..end]);
        self.state(k).into_owned()
    }

    /// Finds the numbers of a state, and the hash by which it is found.
    fn note(&mut self, s: &S) -> u64 {
        let Some(parts) = &mut self.parts else { return hash_of(s) };
        self.now.clear();
        let mut room = usize::MAX;
        parts.pack(s, &mut Writer::new(&mut room, &self.near, &mut self.now)).expect("there are fewer components than numbers");
        hash_of(&self.now)
    }

    /// The state that was noted last, if it is one of these.
    fn find(&self, hash: u64, s: &S) -> Option<u32> {
        self.find_row(hash, s, &self.now)
    }

    fn find_row(&self, hash: u64, s: &S, row: &[u32]) -> Option<u32> {
        self.index.find(hash, |k| if self.parts.is_some() { self.row(k as usize) == row } else { self.whole[k as usize] == *s })
    }

    /// Adds the state that was noted last.
    fn push(&mut self, hash: u64, s: &S) {
        self.index.push(hash);
        if self.parts.is_some() {
            self.words.extend_from_slice(&self.now);
            self.ends.push(self.words.len());
        } else {
            self.whole.push(s.clone());
        }
    }
}

/// The search of one broken program.
struct Search<'a, M: Audited> {
    original: &'a Original<M::State>,
    claims: &'a Claims<M::State>,
    number: u32,
    limit: usize,
    /// The states that only the broken program reaches.
    fresh: Kept<M::State>,
    /// Each state in the order it was found, with the state and process it was found from.
    order: Vec<(u32, u32, u8)>,
    /// The place in that order of each state that was found.
    place: Vec<u32>,
    /// How many new states this search and those beside it may still add together.
    room: Option<&'a AtomicIsize>,
    /// The new states that it took from that.
    added: isize,
    /// Whether there was no room left.
    crowded: bool,
}

impl<M: Audited> Drop for Search<'_, M> {
    fn drop(&mut self) {
        if let Some(room) = self.room {
            room.fetch_add(self.added, Ordering::Relaxed);
        }
    }
}

/// The first thing the broken program shows that the original never does.
struct Difference {
    at: usize,
    shows: Shows,
    /// The step that shows it, when the state after it does not.
    last: Option<Shown>,
}

/// What a new state shows, before it is put in words.
enum Shows {
    /// A process reads what it never read at that statement.
    Read(usize, Saw),
    /// Shared state has values it never had.
    Memory,
    /// Shared state has values it never had while the process was at this label, or finished, with
    /// the locals it has.
    Beside(usize, Option<u8>),
    /// A process has values it never had at that position.
    View(usize),
    /// Two processes are at one label that never were.
    Labels(Together),
    /// These processes know what they never knew together where they stand.
    Joint(Vec<usize>),
    /// The processes end with what they never knew together at an end.
    Last,
    /// The program ends as it never ended.
    End,
    /// The program ends with values the processes had before, and with shared state it had before,
    /// but never with both.
    Whole,
    /// A goal that every fair run reached can be missed forever.
    Lost(Goal),
}

impl<'a, M: Audited> Search<'a, M> {
    fn state(&self, id: u32) -> Held<'_, M::State> {
        let base = self.original.kept.len();
        if (id as usize) < base { self.original.kept.state(id as usize) } else { self.fresh.state(id as usize - base) }
    }

    fn states(&self) -> impl Iterator<Item = Held<'_, M::State>> + use<'_, 'a, M> {
        self.order.iter().map(|&(id, _, _)| self.state(id))
    }

    /// What holds in each state in the order it was found, from what holds in those of the original and
    /// in the new ones.
    fn along(&self, original: &Flags, new: &Flags) -> Flags {
        let base = self.original.kept.len();
        let mut all = Flags::default();
        for &(id, _, _) in &self.order {
            let id = id as usize;
            all.push(if id < base { original.get(id) } else { new.get(id - base) });
        }
        all
    }

    /// Where each side of the claims about whole runs holds, in that order.
    fn sides(&self) -> impl Iterator<Item = Result<Flags, String>> + use<'_, 'a, M> {
        let seen = &self.original.seen;
        let known = seen.sides.as_ref().filter(|_| !seen.asked.contains(&self.number));
        let (all, new) = match known {
            Some(known) => (None, Some(known.iter().zip(sides::<M>(self.claims, self.fresh.states())))),
            None => (Some(sides::<M>(self.claims, self.states())), None),
        };
        let new = new.into_iter().flatten().map(|(known, new)| Ok(self.along(known, &new?)));
        all.into_iter().flatten().chain(new)
    }

    fn run(&self, at: usize) -> Vec<Shown> {
        let mut path = Vec::new();
        let mut at = at;
        while at != 0 {
            let (id, from, pid) = self.order[at];
            path.push((id, pid));
            at = from as usize;
        }
        path.reverse();
        let mut before = self.order[0].0;
        path.into_iter()
            .map(|(id, pid)| {
                let step = shown::<M>(&self.state(before), &self.state(id), pid as usize);
                before = id;
                step
            })
            .collect()
    }

    /// The answer of the search, or where that stops early, of single runs that go on from the
    /// states it reached. `None` if the searches beside it left it no room.
    fn answer(mut self, dives: usize) -> Option<Answer<M::State>> {
        match self.search() {
            _ if self.crowded => None,
            Answer::Undecided(why) => Some(self.dive(dives).unwrap_or(Answer::Undecided(why))),
            answer => Some(answer),
        }
    }

    /// Whether there is room for one more new state.
    fn fits(&mut self) -> bool {
        let Some(room) = self.room else { return true };
        self.added += 1;
        self.crowded = room.fetch_sub(1, Ordering::Relaxed) <= 0;
        !self.crowded
    }

    /// Looks for a claim that fails far beyond what the search reached. Each dive follows one
    /// schedule, picked by a generator with a fixed seed, until nothing can move.
    /// Follows schedules past the bound. Every other one keeps to a process for a while, so that one
    /// can stand still in the middle of what a break took apart.
    fn dive(&self, dives: usize) -> Option<Answer<M::State>> {
        let base = self.original.kept.len() as u32;
        let processes = self.original.processes;
        let asks = |id: u32| (0..processes).any(|pid| self.original.asks(id, pid, self.number));
        let broken = |id: u32| id >= base || (id as usize) < self.original.expanded && asks(id);
        let starts: Vec<usize> = (0..self.order.len()).filter(|&at| broken(self.order[at].0)).collect();
        let wanted = dives;
        let dives = dives.min(starts.len());
        let mut steps = DIVE_STEPS / DIVES * wanted;
        for k in 0..dives {
            let start = starts[k * starts.len() / dives];
            let mut random = (u64::from(self.number) << 32 | k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
            let mut below = |n: usize| {
                random ^= random << 13;
                random ^= random >> 7;
                random ^= random << 17;
                ((random >> 11) % n as u64) as usize
            };
            let mut path: Vec<(M::State, usize)> = Vec::new();
            let mut turn = below(processes);
            let mut state = self.state(self.order[start].0).into_owned();
            let noticed = |claim: &str, path: &[(M::State, usize)], last: Option<Shown>| {
                let mut run = self.run(start);
                let first = self.state(self.order[start].0);
                let mut before: &M::State = &first;
                for (after, pid) in path {
                    run.push(shown::<M>(before, after, *pid));
                    before = after;
                }
                run.extend(last);
                Some(Answer::Noticed { claim: claim.to_string(), run })
            };
            while path.len() < DIVE_LENGTH && self.claims.within(&state) {
                steps = steps.checked_sub(1)?;
                if k % 2 == 0 || below(16) == 0 {
                    turn = below(processes);
                }
                let first = turn;
                let mut next = None;
                for pid in (0..processes).map(|k| (first + k) % processes) {
                    let mut ways = Vec::new();
                    for step in successors::<M>(&state, pid).take(DIVE_WAYS) {
                        forget();
                        match step {
                            Ok(Step::Ran(after)) => ways.push(after.state),
                            Ok(Step::Stopped(_)) => {}
                            Err(StepError::StepLimit) => return None,
                            Err(StepError::Panic { message, .. }) => {
                                let last = Shown {
                                    who: M::process_name(pid),
                                    from: M::location(&state, pid),
                                    changes: vec![format!("panics: {message}")],
                                };
                                return noticed(panic_claim(&message), &path, Some(last));
                            }
                        }
                    }
                    if !ways.is_empty() {
                        turn = pid;
                        next = Some((ways.swap_remove(below(ways.len())), pid));
                        break;
                    }
                }
                let Some((after, pid)) = next else {
                    if let Some((claim, _)) = stopped::<M>(&state, processes) {
                        return noticed(claim, &path, None);
                    }
                    break;
                };
                let mut steps_of = self.claims.steps.iter();
                let step = steps_of.find(|s| !matches!(quietly(|| s.check_step(&state, &after)), Ok(Ok(())))).map(|s| s.name().to_string());
                path.push(((*after).clone(), pid));
                let fails = |i: &&Invariant<M::State>| !matches!(quietly(|| (i.holds)(&after)), Ok(true));
                if let Some(claim) = step.or_else(|| self.claims.invariants.iter().find(fails).map(|i| i.name.clone())) {
                    return noticed(&claim, &path, None);
                }
                state = *after;
            }
        }
        None
    }

    fn search(&mut self) -> Answer<M::State> {
        if !self.original.sets.iter().any(|set| set.contains(&self.number)) {
            return if self.original.complete() { Answer::Unreached } else { Answer::Undecided(TOO_MANY.into()) };
        }
        let processes = self.original.processes;
        let base = self.original.kept.len() as u32;
        self.order.push((0, 0, 0));
        self.place = vec![NONE; base as usize];
        self.place[0] = 0;
        let seen = &self.original.seen;
        let liveness = !self.claims.leads_to.is_empty() || !self.claims.persistence.is_empty() || !seen.progress.is_empty() || !seen.possible.is_empty();
        let mut graph = Graph::default();
        let mut outside = Vec::new();
        let mut difference: Option<Difference> = None;
        let mut undecided = None;
        let mut race = None;
        let mut unread: Option<Difference> = None;
        let mut ends: HashSet<u64> = HashSet::new();
        let mut unreceived = false;
        let mut reached = false;
        // Whether a step leads elsewhere than in the original. Without one, what the original's runs
        // do is what these do.
        let mut moved = false;
        let mut at = 0;
        while at < self.order.len() {
            let id = self.order[at].0;
            let own = id < base;
            if own && id as usize >= self.original.expanded {
                undecided.get_or_insert_with(|| TOO_MANY.to_string());
                outside.push(false);
                if let Err(why) = graph.finish_in_memory(at) {
                    return Answer::Undecided(why.to_string());
                }
                at += 1;
                continue;
            }
            let original = self.original;
            // Most of the original's states are only passed through.
            let kept = std::cell::OnceCell::new();
            if own {
                self.fresh.beside(original.kept.row(id as usize));
            } else {
                let _ = kept.set(Held::Own(self.fresh.near((id - base) as usize)));
            }
            let state = || -> &M::State { kept.get_or_init(|| original.kept.state(id as usize)) };
            let cut = at != 0 && if own { original.outside[id as usize] } else { !self.claims.within(state()) };
            outside.push(cut);
            if cut {
                if let Err(why) = graph.finish_in_memory(at) {
                    return Answer::Undecided(why.to_string());
                }
                at += 1;
                continue;
            }
            let mut ran = !own;
            let mut ends_here = true;
            let mut step = |edge: Edge| {
                ends_here = false;
                if liveness { graph.push(edge) } else { Ok(()) }
            };
            for pid in 0..processes {
                if own && !self.original.asks(id, pid, self.number) {
                    let original = self.original;
                    for link in original.links(id, pid) {
                        let to = self.visit(link.to, at, pid);
                        if let Err(why) = step(Edge { to, pid: link.pid as u16, sender: link.sender, spurious: link.spurious }) {
                            return Answer::Undecided(why.to_string());
                        }
                    }
                    continue;
                }
                ran = true;
                let state = state();
                reached |= own;
                forget();
                let original = self.original;
                let mut before = if own { original.links(id, pid) } else { &[] }.iter();
                for (way, stepped) in successors::<M>(state, pid).enumerate() {
                    if way > 4 * self.original.ways + WAYS {
                        return Answer::Undecided("one step has too many outcomes".into());
                    }
                    race = race.or(crate::hb::take());
                    let next = match stepped {
                        Ok(Step::Ran(next)) => next,
                        Ok(Step::Stopped(_)) => {
                            forget();
                            continue;
                        }
                        Err(StepError::StepLimit) => return Answer::Refused(format!("{} never gets past {}", M::process_name(pid), M::location(state, pid))),
                        Err(StepError::Panic { message, .. }) => {
                            let mut run = self.run(at);
                            run.push(Shown { who: M::process_name(pid), from: M::location(state, pid), changes: vec![format!("panics: {message}")] });
                            return Answer::Noticed { claim: panic_claim(&message).to_string(), run };
                        }
                    };
                    let read = taken::<M>(state, &next.state, pid);
                    let after = &next.state;
                    let hash = self.fresh.note(after);
                    let had = original.kept.find_row(hash, after, &self.fresh.now).or_else(|| Some(base + self.fresh.find(hash, after)?));
                    let to = match had {
                        Some(id) => self.visit(id, at, pid),
                        None => {
                            if self.fresh.len() >= self.limit {
                                return Answer::Undecided(format!("it reaches more than {} states that the original does not", self.limit));
                            }
                            if !self.fits() {
                                return Answer::Undecided("the searches beside it left no room".into());
                            }
                            let id = base + self.fresh.len() as u32;
                            self.fresh.push(hash, after);
                            let to = self.visit(id, at, pid);
                            for i in &self.claims.invariants {
                                if !matches!(quietly(|| (i.holds)(after)), Ok(true)) {
                                    return Answer::Noticed { claim: i.name.clone(), run: self.run(to) };
                                }
                            }
                            if unread.is_none() {
                                unread = self.unread(after).map(|shows| Difference { at: to, shows, last: None });
                            }
                            if difference.is_none() {
                                difference = self.differs(after).map(|shows| Difference { at: to, shows, last: None });
                            }
                            to
                        }
                    };
                    if difference.is_none() {
                        let known = |saw: &Saw| self.original.seen.reads.get(&(pid, saw.site)).is_some_and(|all| all.contains_key(&saw.value));
                        if let Some(&saw) = read.iter().find(|saw| !known(saw)) {
                            difference = Some(Difference { at, shows: Shows::Read(pid, saw), last: Some(shown::<M>(state, after, pid)) });
                        }
                    }
                    for claim in &self.claims.steps {
                        if !matches!(quietly(|| claim.check_step(state, after)), Ok(Ok(()))) {
                            let mut run = self.run(at);
                            run.push(shown::<M>(state, after, pid));
                            return Answer::Noticed { claim: claim.name().to_string(), run };
                        }
                    }
                    moved |= before.next().is_none_or(|link| (link.to, link.sender, link.spurious) != (self.order[to].0, next.sender, next.spurious));
                    if let Err(why) = step(Edge { to, pid: pid as u16, sender: next.sender, spurious: next.spurious }) {
                        return Answer::Undecided(why.to_string());
                    }
                }
                moved |= before.next().is_some();
            }
            if ends_here && !ran {
                ends.insert(end_hash::<M>(state(), processes));
            }
            if ran && ends_here {
                let state = state();
                if let Some((claim, _)) = stopped::<M>(state, processes) {
                    return Answer::Noticed { claim: claim.to_string(), run: self.run(at) };
                }
                let end = end_hash::<M>(state, processes);
                ends.insert(end);
                unreceived |= !self.original.seen.mail.contains(&mail_hash::<M>(state, processes));
                if difference.is_none() && !self.original.seen.ends.contains(&end) {
                    difference = Some(Difference { at, shows: Shows::End, last: None });
                }
                let (last, whole) = last_hashes::<M>(state, processes);
                if difference.is_none() && !self.original.seen.last.contains(&last) {
                    difference = Some(Difference { at, shows: Shows::Last, last: None });
                }
                if unread.is_none() && !self.original.seen.whole.contains(&whole) {
                    unread = Some(Difference { at, shows: Shows::Whole, last: None });
                }
            }
            if let Err(why) = graph.finish_in_memory(at) {
                return Answer::Undecided(why.to_string());
            }
            at += 1;
        }
        if let Err(why) = graph.seal() {
            return Answer::Undecided(why.to_string());
        }
        if let Some(why) = undecided {
            return Answer::Undecided(why);
        }
        if !reached {
            return Answer::Unreached;
        }
        let ran = Ran::<M> { search: self, graph: &graph, outside };
        let mut lost = None;
        if liveness && moved {
            match ran.liveness() {
                Err(why) => return Answer::Undecided(why),
                Ok(Some(answer)) => return answer,
                Ok(None) => {}
            }
        }
        if let Some(race) = race {
            return Answer::Refused(race);
        }
        if !moved && difference.is_none() && unread.is_none() {
            return Answer::Same;
        }
        if moved && difference.is_none() && !self.original.seen.progress.is_empty() {
            let goals = &self.original.seen.progress;
            let new = holding::<M>(self.fresh.states(), &goals.iter().map(|(goal, _)| *goal).collect::<Vec<_>>());
            for ((goal, held), new) in goals.iter().zip(&new) {
                let goal = *goal;
                match ran.reaches_again(&self.along(held, new)) {
                    Err(why) => return Answer::Undecided(why),
                    Ok(None) => {}
                    Ok(Some(at)) => {
                        lost = Some(goal);
                        difference = Some(Difference { at, shows: Shows::Lost(goal), last: None });
                        break;
                    }
                }
            }
        }
        let nobody = difference.is_none();
        let Some(Difference { at, shows, last }) = difference.or(unread) else {
            let fewer = ends.len() < self.original.seen.ends.len();
            let all = |reach: &Reach| reach.beyond(&Reach::of::<M>(self.states(), processes));
            let gone = self.original.seen.endless.as_ref().and_then(all).map(|lost| self.gone(lost));
            let gone = gone.or_else(|| {
                if self.original.seen.possible.is_empty() {
                    return None;
                }
                let sources = match sources(&graph) {
                    Ok(sources) => sources,
                    Err(why) => return Some(why),
                };
                let possible = &self.original.seen.possible;
                let new = holding::<M>(self.fresh.states(), &possible.iter().map(|(goal, _)| *goal).collect::<Vec<_>>());
                let stuck = possible.iter().zip(&new).find(|((_, held), new)| !always_possible(&sources, &self.along(held, new))).map(|((goal, _), _)| goal);
                stuck.map(|goal| format!("it can come to where `{}` is out of reach for good, which it never did before", goal.expr::<M>()))
            });
            return match gone {
                _ if fewer => Answer::Fewer("it shows nothing new, but some ends of the program are out of its reach".into()),
                Some(gone) => Answer::Fewer(format!("it shows nothing new, but {gone}")),
                None if unreceived => Answer::Unreceived,
                None => Answer::Same,
            };
        };
        if !self.original.complete() {
            return Answer::Undecided(TOO_MANY.into());
        }
        let mut run = self.run(at);
        run.extend(last);
        let witness = self.order[at].0;
        let (what, odd) = self.words(&self.state(witness), &shows);
        let here = match shows {
            Shows::View(pid) => odd.first().and_then(|cell| self.held_here(&self.state(witness), pid, cell)),
            _ => None,
        };
        let ended = matches!(shows, Shows::End | Shows::Last | Shows::Whole).then(|| self.state(witness).into_owned());
        let mut states = Vec::new();
        if witness >= base {
            states.push(self.state(witness).into_owned());
        }
        states.extend((0..self.fresh.len().min(suggest::GAP_STATES)).map(|k| self.fresh.state(k).into_owned()));
        let hint = match shows {
            Shows::Read(pid, saw) => match &self.known(pid, saw)[..] {
                known @ [_, ..] if known.len() <= KNOWN => {
                    format!("say in an `assert!` that what {} is {}, as it always is here and is not with this break", saw.what, known.join(" or "))
                }
                _ => String::new(),
            },
            _ => String::new(),
        };
        let gap = Gap { differs: what, run, states, ended, lost, odd, here, hint };
        if nobody { Answer::Unread(gap) } else { Answer::Unnoticed(gap) }
    }

    fn visit(&mut self, id: u32, from: usize, pid: usize) -> usize {
        if self.place.len() <= id as usize {
            self.place.resize(id as usize + 1, NONE);
        }
        let place = &mut self.place[id as usize];
        if *place == NONE {
            *place = self.order.len() as u32;
            self.order.push((id, from as u32, pid as u8));
        }
        *place as usize
    }

    /// What a state that the original never reaches shows only to a claim.
    fn unread(&self, s: &M::State) -> Option<Shows> {
        let (seen, memory) = (&self.original.seen, memory_hash::<M>(s));
        if !seen.memories.contains(&memory) {
            return Some(Shows::Memory);
        }
        let mut new = (0..self.original.processes).filter_map(|pid| beside::<M>(s, pid, memory)).filter(|(_, _, hash)| !seen.beside.contains(hash));
        new.next().map(|(pid, label, _)| Shows::Beside(pid, label))
    }

    /// What a state that the original never reaches shows to the processes of the program.
    fn differs(&self, s: &M::State) -> Option<Shows> {
        let processes = self.original.processes;
        for pid in 0..processes {
            if view_hash::<M>(s, pid).is_some_and(|v| !self.original.seen.views.contains(&v)) {
                return Some(Shows::View(pid));
            }
        }
        let seen = &self.original.seen;
        if !seen.labels.contains(&labels_hash::<M>(s, processes)) {
            let new = together::<M>(s, &label_names::<M>(processes)).into_iter().find(|t| !seen.together.contains(t));
            if new.is_some() {
                return new.map(Shows::Labels);
            }
        }
        seen.apart(&standing::<M>(s, processes)).map(Shows::Joint)
    }

    /// What the broken program never shows, in words.
    fn gone(&self, lost: Lost) -> String {
        let (cell, value) = match lost {
            Lost::At { pid, label } => return format!("{} is never at {}, where it could be before", M::process_name(pid), M::label_names(pid)[label as usize]),
            Lost::Value { cell, value } => (cell, value),
        };
        let mut row = Vec::new();
        let had = self.original.kept.states().find(|s| {
            row.clear();
            M::values(s, &mut row);
            row.get(cell) == Some(&value)
        });
        let cells = M::cells(&self.original.kept.state(0));
        let shown = match cells[cell].ty {
            "bool" => (value != 0).to_string(),
            _ if !cells[cell].coded => value.to_string(),
            _ => {
                let texts = had.map(|s| M::describe(&s)).unwrap_or_default();
                let root = cells[cell].expr.trim_start_matches('*').split(['.', '[']).next().unwrap_or_default().to_string();
                let text = texts.into_iter().find(|(key, _)| key.trim_start_matches("aux ") == root).map(|(_, text)| short(&text));
                return format!("`{root}` is never {}, which it could be before", text.unwrap_or_default());
            }
        };
        format!("`{}` is never {shown}, which it could be before", cells[cell].expr)
    }

    /// What the original reads there, and one value too many when there are more than `KNOWN`.
    fn known(&self, pid: usize, saw: Saw) -> Vec<String> {
        self.original.seen.reads.get(&(pid, saw.site)).into_iter().flat_map(|all| all.values()).take(KNOWN + 1).cloned().collect()
    }

    fn words(&self, s: &M::State, shows: &Shows) -> Told {
        match shows {
            Shows::Lost(goal) => (format!("`{}` can stay false forever, which it never did before", goal.expr::<M>()), Vec::new()),
            Shows::Labels(pair) => {
                let goals = pair.map(|(pid, label)| Goal::At { pid: pid as usize, label: u32::from(label) }.expr::<M>());
                let at = pair.map(|(pid, label)| format!("{} at {}", M::process_name(pid as usize), M::label_names(pid as usize)[label as usize]));
                (format!("{} at once, which never happened before", at.join(" and ")), goals.to_vec())
            }
            &Shows::Read(pid, saw) => {
                let known = self.known(pid, saw);
                let ever = match known.len() {
                    0 => "in a step it never took before".to_string(),
                    1..=KNOWN => format!("where it only ever was {}", known.join(", ")),
                    _ => format!("where it only ever was {} or others", known[..KNOWN].join(", ")),
                };
                (format!("{} at {} as {}, {ever}", M::process_name(pid), saw.what, text_of(saw)), Vec::new())
            }
            Shows::Memory => self.odd(s, self.original.kept.states(), "no process reads it, but the program goes on", |cell| matches!(cell.what, What::Shared | What::Aux)),
            &Shows::Beside(pid, label) => {
                let view = view_hash::<M>(s, pid);
                let there = self.original.kept.states().filter(|other| view_hash::<M>(other, pid) == view);
                let at = label.map_or("done", |label| M::label_names(pid)[label as usize]);
                let place = format!("no process reads it, but {} with locals it also had before is at {at}", M::process_name(pid));
                self.odd(s, there, &place, |cell| matches!(cell.what, What::Shared | What::Aux))
            }
            Shows::Joint(pids) => {
                let place = |s: &M::State| -> Vec<u64> { pids.iter().map(|&pid| hash_with(0, |h| M::place(s, pid, h))).collect() };
                let here = place(s);
                let there = self.original.kept.states().filter(|other| place(other) == here);
                let own: Vec<String> = pids.iter().map(|&pid| owner::<M>(pid)).collect();
                let stand = |pid: usize| {
                    let label = M::labels(s, pid);
                    let at = if label == 0 { M::location(s, pid) } else { M::label_names(pid)[label.trailing_zeros() as usize].to_string() };
                    format!("{} is at {at}", M::process_name(pid))
                };
                let stands: Vec<String> = pids.iter().map(|&pid| stand(pid)).collect();
                self.odd(s, there, &stands.join(" and "), |cell| cell.what == What::Local && own.iter().any(|o| cell.of.starts_with(o)))
            }
            Shows::End => self.odd(s, self.original.ends(), "the program ends", |cell| matches!(cell.what, What::Shared | What::Aux)),
            Shows::Last => self.odd(s, self.original.ends(), "the program ends", |cell| cell.what == What::Local),
            Shows::Whole => {
                let place = "no process reads it, but the program ends";
                self.odd(s, self.original.ends(), place, |cell| matches!(cell.what, What::Shared | What::Aux | What::Local))
            }
            &Shows::View(pid) => {
                let (name, at) = (M::process_name(pid), M::location(s, pid));
                let own = owner::<M>(pid);
                let there = self.original.kept.states().filter(|other| M::location(other, pid) == at);
                self.odd(s, there, &format!("{name} is at {at}"), |cell| cell.what == What::Local && cell.of.starts_with(&own))
            }
        }
    }

    /// Says which value a state has that none of the `others` has, or else which few values none of
    /// them has together.
    fn odd<'s>(&self, s: &M::State, others: impl Iterator<Item = Held<'s, M::State>>, place: &str, about: impl Fn(&Cell) -> bool) -> Told
    where
        M::State: 's,
    {
        let cells = M::cells(s);
        let mut row = Vec::new();
        M::values(s, &mut row);
        let chosen = (0..cells.len().min(row.len())).filter(|&c| row[c] != OPAQUE && about(&cells[c])).collect();
        let mut odd = Odd::new(cells, row.clone(), chosen);
        for other in others {
            row.clear();
            M::values(&other, &mut row);
            odd.compare(&row);
        }
        odd.told(place, M::describe(s))
    }

    /// The bound that the original's processes of this kind keep on one of their locals whenever
    /// they stand where `pid` stands now.
    fn held_here(&self, s: &M::State, pid: usize, cell: &str) -> Option<(u32, String)> {
        let at = M::location(s, pid);
        let line = at.strip_prefix("line ")?.split(':').next()?.parse().ok()?;
        let (_, local) = cell.split_once("].")?;
        if M::cells(s).iter().any(|c| c.expr == cell && c.coded) {
            return None;
        }
        let kind = |p: usize| set_of(&M::process_name(p)).to_string();
        let cells = M::cells(s);
        let own: Vec<(usize, usize)> = (0..self.original.processes)
            .filter(|&p| kind(p) == kind(pid))
            .filter_map(|p| {
                let wanted = format!("{}{local}", owner::<M>(p));
                Some((p, cells.iter().position(|c| c.expr == wanted && c.nameable)?))
            })
            .collect();
        let mut row = Vec::new();
        M::values(s, &mut row);
        let (value, ty) = own.iter().find(|(p, _)| *p == pid).map(|&(_, c)| (row[c], cells[c].ty))?;
        let (mut low, mut high, mut seen) = (i64::MAX, i64::MIN, false);
        for other in self.original.kept.states() {
            let other: &M::State = &other;
            if own.iter().all(|&(p, _)| M::location(other, p) != at) {
                continue;
            }
            row.clear();
            M::values(other, &mut row);
            for &(p, c) in &own {
                if M::location(other, p) == at {
                    (low, high) = (low.min(row[c]), high.max(row[c]));
                    seen |= row[c] == value;
                }
            }
        }
        if seen || low > high {
            return None;
        }
        let param = |v: i64| M::params().into_iter().find(|(_, t, p)| *p == v && *t == ty && v > 2).map(|(name, _, _)| name.to_string());
        let shown = |v: i64| param(v).unwrap_or_else(|| v.to_string());
        let holds = if ty == "bool" {
            if value == 0 { local.to_string() } else { format!("!{local}") }
        } else if low == high {
            format!("{local} == {}", shown(low))
        } else if value > high {
            param(high + 1).map_or_else(|| format!("{local} <= {}", shown(high)), |p| format!("{local} < {p}"))
        } else if value < low {
            format!("{local} >= {}", shown(low))
        } else {
            format!("{local} != {value}")
        };
        Some((line, holds))
    }
}

/// How a claim starts the name of a local of this process.
fn owner<M: Model>(pid: usize) -> String {
    let name = M::process_name(pid);
    if name.ends_with(']') { format!("{name}.") } else { format!("{name}[0].") }
}

/// The search for what a state has that no other has: one value, or else a few together.
struct Odd {
    cells: Vec<Cell>,
    mine: Vec<i64>,
    chosen: Vec<usize>,
    /// Those of `chosen` that are no part of another.
    whole: Vec<usize>,
    /// The values that each of `chosen` has elsewhere.
    had: Vec<std::collections::BTreeSet<i64>>,
    /// For each other state, the set of `whole` values that differ there.
    apart: HashSet<Vec<u64>>,
}

impl Odd {
    fn new(cells: Vec<Cell>, mine: Vec<i64>, chosen: Vec<usize>) -> Self {
        let whole = chosen.iter().copied().filter(|&c| cells[c].expr == cells[c].of).collect();
        let had = vec![Default::default(); chosen.len()];
        Odd { cells, mine, chosen, whole, had, apart: HashSet::new() }
    }

    fn compare(&mut self, row: &[i64]) {
        let mut set = vec![0u64; self.whole.len().div_ceil(64)];
        for (k, _) in self.whole.iter().enumerate().filter(|(_, &c)| row.get(c) != Some(&self.mine[c])) {
            set[k / 64] |= 1 << (k % 64);
        }
        if self.apart.len() < COMPARED {
            self.apart.insert(set);
        }
        for (set, &c) in self.had.iter_mut().zip(&self.chosen) {
            if set.len() < 64 {
                set.extend(row.get(c));
            }
        }
    }

    fn told(&self, place: &str, described: Vec<(String, String)>) -> Told {
        let Odd { cells, mine, chosen, whole, had, apart } = self;
        let say = |c: usize, v: i64| if cells[c].ty == "bool" { (v != 0).to_string() } else { v.to_string() };
        let (new, odd): (Vec<String>, Vec<String>) = chosen
            .iter()
            .zip(had)
            .filter(|(&c, _)| !cells[c].coded)
            .filter(|(&c, set)| set.len() < 64 && !set.contains(&mine[c]))
            .map(|(&c, set)| {
                let before: Vec<String> = set.iter().take(4).map(|&v| say(c, v)).collect();
                let more = if set.len() > 4 { " and others" } else { "" };
                (format!("{} = {}, which was only ever {}{more}", cells[c].expr, say(c, mine[c]), before.join(", ")), cells[c].expr.clone())
            })
            .take(3)
            .unzip();
        if !new.is_empty() {
            return (format!("{place} with {}", new.join("; ")), odd);
        }
        let texts: HashMap<String, String> = described.into_iter().map(|(key, text)| (key.trim_start_matches("aux ").to_string(), text)).collect();
        let few = if apart.len() < COMPARED { telling(apart, whole.len()) } else { Vec::new() };
        let of: Vec<&str> = few.iter().map(|&k| cells[whole[k]].of.as_str()).collect();
        let mut said: Vec<String> = few
            .iter()
            .map(|&k| {
                let cell = &cells[whole[k]];
                if !cell.coded {
                    return format!("{} = {}", cell.of, say(whole[k], mine[whole[k]]));
                }
                let root = cell.of.trim_start_matches('*').split(['.', '[']).next().unwrap_or_default();
                let names = [cell.of.clone(), cell.of.replacen("[0]", "", 1), root.to_string()];
                match names.iter().find_map(|name| Some((name, texts.get(name)?))) {
                    Some((name, text)) if name == root => format!("{root} = {}", short(text)),
                    Some((_, text)) => format!("{} = {}", cell.of, short(text)),
                    None => cell.of.clone(),
                }
            })
            .collect();
        said.dedup();
        let odd = cells.iter().filter(|cell| of.contains(&cell.of.as_str())).map(|cell| cell.expr.clone()).collect();
        if said.is_empty() {
            (format!("{place} with values never seen together there"), odd)
        } else if said.len() > TOLD {
            (format!("{place} with {} and others, never seen together there", said[..TOLD].join(" and ")), odd)
        } else {
            (format!("{place} with {}, never seen together there", said.join(" and ")), odd)
        }
    }
}

/// A few of the `count` values, such that every one of the `apart` sets of values that differ
/// contains one of them. There are none if one of the sets is empty.
fn telling(apart: &HashSet<Vec<u64>>, count: usize) -> Vec<usize> {
    if apart.is_empty() || apart.iter().any(|set| set.iter().all(|&bits| bits == 0)) {
        return Vec::new();
    }
    let mut kept: Vec<usize> = (0..count).collect();
    for k in (0..count).rev() {
        let others = |set: &Vec<u64>| kept.iter().any(|&o| o != k && set[o / 64] & (1 << (o % 64)) != 0);
        if apart.iter().all(others) {
            kept.retain(|&o| o != k);
        }
    }
    kept
}

/// A finished search of a broken program that broke no claim about single states or steps.
struct Ran<'a, M: Audited> {
    search: &'a Search<'a, M>,
    graph: &'a Graph,
    outside: Vec<bool>,
}

fn fair_mask<M: Model>(processes: usize) -> u64 {
    (0..processes).filter(|&p| M::is_fair(p)).fold(0, |mask, p| mask | 1 << p)
}

fn graph_of<S: Clone + Eq + Hash>(original: &Original<S>) -> Result<Graph, String> {
    let mut graph = Graph::default();
    for at in 0..original.kept.len() {
        for l in (0..original.processes).flat_map(|pid| original.links(at as u32, pid)) {
            graph.push(Edge { to: l.to as usize, pid: l.pid as u16, sender: l.sender, spurious: l.spurious }).map_err(|e| e.to_string())?;
        }
        graph.finish_in_memory(at).map_err(|e| e.to_string())?;
    }
    graph.seal().map_err(|e| e.to_string())?;
    Ok(graph)
}

/// A state from which a fair run never satisfies `q` again after `p`, if there is one.
fn escapes(graph: &Graph, p: &Flags, q: &Flags, fair: u64, outside: &dyn Fn(usize) -> bool) -> Result<Option<usize>, String> {
    let text = |e: std::io::Error| e.to_string();
    if p.count_without(q) == 0 {
        return Ok(None);
    }
    let pending = graph.pending(p, q, None).map_err(text)?;
    for id in 0..graph.len() {
        if pending.get(id) && !outside(id) && graph.stops(id, fair).map_err(text)? {
            return Ok(Some(id));
        }
    }
    let component = graph.fair_component(fair, &|id| pending.get(id), None).map_err(text)?;
    Ok(component.map(|(states, _)| states[0]))
}

/// A state from which some run, fair or not, takes too many steps to `q`, if `p` bounds them.
fn late(graph: &Graph, p: &Flags, q: &Flags, within: Option<usize>) -> Result<Option<usize>, String> {
    let Some(most) = within else { return Ok(None) };
    let steps = super::bounded::latest(graph, p, q).map_err(|e| e.to_string())?;
    Ok((0..steps.len()).find(|&id| p.get(id) && !q.get(id) && steps[id] as usize > most))
}

/// A state outside `p` that a fair run comes back to forever, if there is one.
fn leaves(graph: &Graph, p: &Flags, fair: u64, outside: &dyn Fn(usize) -> bool) -> Result<Option<usize>, String> {
    let text = |e: std::io::Error| e.to_string();
    for id in 0..graph.len() {
        if !p.get(id) && !outside(id) && graph.stops(id, fair).map_err(text)? {
            return Ok(Some(id));
        }
    }
    let component = graph.fair_component(fair, &|_| true, Some(&|id| !p.get(id))).map_err(text)?;
    Ok(component.map(|(states, _)| states[0]))
}

/// Where each of `count` predicates holds, in one pass over the states. `holds(k, s)` is no longer asked
/// about predicate `k` once it says why it cannot tell.
fn flags<S>(states: impl Iterator<Item = S>, count: usize, holds: impl Fn(usize, &S) -> Result<bool, String>) -> Vec<Result<Flags, String>> {
    let mut all: Vec<Result<Flags, String>> = (0..count).map(|_| Ok(Flags::default())).collect();
    for s in states {
        for (k, one) in all.iter_mut().enumerate() {
            if let Ok(flags) = one {
                match holds(k, &s) {
                    Ok(value) => flags.push(value),
                    Err(why) => *one = Err(why),
                }
            }
        }
    }
    all
}

/// Flags that are all on.
fn everywhere(count: usize) -> Flags {
    let mut all = Flags::default();
    (0..count).for_each(|_| all.push(true));
    all
}

/// Where each goal holds, in one pass over the states.
fn holding<M: Audited>(states: impl Iterator<Item = impl std::ops::Deref<Target = M::State>>, goals: &[Goal]) -> Vec<Flags> {
    let mut all = vec![Flags::default(); goals.len()];
    let reads = goals.iter().any(|goal| matches!(goal, Goal::Value { .. }));
    let mut row = Vec::new();
    for s in states {
        if reads {
            row.clear();
            M::values(&s, &mut row);
        }
        all.iter_mut().zip(goals).for_each(|(flags, goal)| flags.push(goal.holds::<M>(&s, &row)));
    }
    all
}

/// Where the left and the right side of each `leads_to` hold, and then what is to hold for good.
fn sides<M: Audited>(claims: &Claims<M::State>, states: impl Iterator<Item = impl std::ops::Deref<Target = M::State>>) -> Vec<Result<Flags, String>> {
    let pairs = claims.leads_to.len();
    flags(states, 2 * pairs + claims.persistence.len(), |k, s| match k.checked_sub(2 * pairs) {
        Some(k) => quietly(|| (claims.persistence[k].holds)(s)),
        None if k % 2 == 0 => quietly(|| (claims.leads_to[k / 2].p)(s)),
        None => quietly(|| (claims.leads_to[k / 2].q)(s)),
    })
}

impl<M: Audited> Ran<'_, M> {
    /// The claim about whole runs that fails, or the one that was never put to the test.
    fn liveness(&self) -> Result<Option<Answer<M::State>>, String> {
        let claims = self.search.claims;
        if claims.leads_to.is_empty() && claims.persistence.is_empty() {
            return Ok(None);
        }
        let fair = fair_mask::<M>(self.search.original.processes);
        let outside = |id: usize| self.outside[id];
        let noticed = |claim: &str, at: usize| {
            let claim = claim.split('[').next().unwrap_or_default().to_string();
            Ok(Some(Answer::Noticed { claim, run: self.search.run(at) }))
        };
        let mut sides = self.search.sides();
        let mut next = || sides.next().expect("each claim has its sides");
        let mut triggered: HashMap<&str, bool> = HashMap::new();
        let pairs = claims.leads_to.iter().map(|_| Ok((next()?, next()?))).collect::<Result<Vec<_>, String>>()?;
        for (property, (p, q)) in claims.leads_to.iter().zip(&pairs) {
            if super::relied(&property.name) {
                self.graph.assume(p.clone(), q.clone());
            }
        }
        for (property, (p, q)) in claims.leads_to.iter().zip(pairs) {
            if super::relied(&property.name) {
                continue;
            }
            let broken = match escapes(self.graph, &p, &q, fair, &outside)? {
                None => late(self.graph, &p, &q, property.within)?,
                found => found,
            };
            if let Some(at) = broken {
                return noticed(&property.name, at);
            }
            *triggered.entry(property.name.split('[').next().unwrap_or_default()).or_default() |= p.any();
        }
        for property in &claims.persistence {
            let p = next()?;
            if let Some(at) = leaves(self.graph, &p, fair, &outside)? {
                return noticed(&property.name, at);
            }
        }
        Ok(idle(&triggered).map(Answer::Refused))
    }

    /// A state after which a fair run never reaches the goal again, which holds in the states `q`.
    fn reaches_again(&self, q: &Flags) -> Result<Option<usize>, String> {
        escapes(self.graph, &everywhere(self.graph.len()), q, fair_mask::<M>(self.search.original.processes), &|id| self.outside[id])
    }
}

fn shown<M: Model>(before: &M::State, after: &M::State, pid: usize) -> Shown {
    let changes = M::describe(before)
        .into_iter()
        .zip(M::describe(after))
        .filter(|((key, old), (_, new))| old != new && !key.ends_with(".pc") && !key.contains("__danger"))
        .map(|((key, old), (_, new))| format!("{key}: {old} -> {new}"))
        .collect();
    Shown { who: M::process_name(pid), from: M::location(before, pid), changes }
}

struct Options {
    /// States of the original, and new states of each broken program.
    states: usize,
    fresh: usize,
    /// The command line asks for more than the default, and so gets more memory too.
    wide: bool,
    /// Stop as soon as the original turns out too large to finish.
    quick: bool,
    only: Option<Vec<u32>>,
    suggest: bool,
    /// `--memory-mb`: what the states may take, in place of the fixed bound.
    memory: Option<usize>,
}

impl Options {
    fn read(mut args: impl Iterator<Item = String>) -> Self {
        let mut options = Options { states: 400_000, fresh: 100_000, wide: false, quick: false, only: None, suggest: true, memory: None };
        while let Some(arg) = args.next() {
            let mut number = || args.next().and_then(|v| v.parse().ok()).unwrap_or(1);
            match arg.as_str() {
                "--max-states" => {
                    let states = number();
                    options = Options { states, fresh: states, wide: true, ..options };
                }
                "--quick" => options = Options { states: QUICK_STATES, fresh: QUICK_STATES, quick: true, ..options },
                "--no-suggest" => options.suggest = false,
                "--memory-mb" => options.memory = Some(number().saturating_mul(1 << 20)),
                "--only" => options.only = Some(args.next().unwrap_or_default().split(',').filter_map(|n| n.parse().ok()).collect()),
                _ => {}
            }
        }
        options
    }
}

fn field(text: &str) -> String {
    text.replace(['\t', '\n', '\r'], " ")
}

fn say_run(number: u32, run: &[Shown], out: &mut dyn FnMut(String)) {
    for step in run {
        out(format!("step\t{number}\t{}\t{}\t{}", field(&step.who), field(&step.from), field(&step.changes.join("; "))));
    }
}

/// Audits the model as the command line says, for `danger audit` to read.
pub fn run<M: Audited>()
where
    M::State: Send + Sync,
{
    crate::lifeline::follow();
    crate::answers::keep();
    answers::<M>(std::env::args().skip(1), &mut |line| println!("{line}"));
}

/// Audits the model and says one tab-separated line for each fact.
pub fn answers<M: Audited>(args: impl Iterator<Item = String>, out: &mut dyn FnMut(String))
where
    M::State: Send + Sync,
{
    silence_panics();
    super::SPLITS_LOCKS.store(true, Ordering::Relaxed);
    let _joined = Run { fine: Some(false), ..RUN.get() }.join();
    // A bound counts the small steps.
    let counts = M::properties().iter().any(|p| p.within.is_some());
    RUN.set(Run { fine: Some(counts), ..RUN.get() });
    let mut options = Options::read(args);
    let bytes = M::bytes(&M::init()) + 64;
    let asked = options.states;
    // The original takes the most of the memory, and each broken program's new states a share of the rest.
    let (original_bytes, fresh_bytes) = match options.memory {
        Some(memory) => (memory / 4 * 3, memory / 4 / (TOGETHER + 1)),
        None if options.wide => (4 * ORIGINAL_BYTES, 4 * FRESH_BYTES),
        None => (ORIGINAL_BYTES, FRESH_BYTES),
    };
    let room = original_bytes / bytes;
    // What sets the number of states the original may keep: the smaller of the two bounds.
    let limit = match (room < options.states, options.memory.is_some()) {
        (true, true) => "memory-mb",
        (true, false) => "memory",
        (false, _) if options.quick => "quick",
        (false, _) if options.wide => "max-states",
        (false, _) => "default",
    };
    options.states = options.states.min(room);
    options.fresh = options.fresh.min(fresh_bytes / bytes).max(1);
    out(format!("bound\t{bytes}\t{original_bytes}\t{}\t{limit}", options.states));
    let numbers: Vec<u32> = options.only.clone().unwrap_or_else(|| (1..=M::breaks()).collect());
    let mut original = match Original::explore::<M>(options.states, !numbers.is_empty()) {
        Ok(original) => original,
        Err(failure) => {
            match failure {
                Failure::Broken { claim, why } => out(format!("original\tbroken\t{}\t{}", field(&claim), field(&why))),
                Failure::Refused(why) => out(format!("original\trefused\t\t{}", field(&why))),
                Failure::Unfinished(why) => out(format!("original\tundecided\t\t{}", field(&why))),
            }
            return;
        }
    };
    if original.complete() {
        match progress::<M>(&original, !numbers.is_empty()) {
            Ok(Ok(goals)) => {
                original.seen.progress = goals.reached;
                original.seen.possible = goals.possible;
                original.seen.sides = Some(goals.sides);
                original.seen.asked = goals.asked;
            }
            Ok(Err(Stop::Broken(claim))) => {
                out(format!("original\tbroken\t{}\ta run breaks it", field(&claim)));
                return;
            }
            Ok(Err(Stop::Vacuous(why))) => {
                out(format!("original\tvacuous\t\t{}", field(&why)));
                return;
            }
            Err(why) => {
                out(format!("original\tundecided\t\t{}", field(&why)));
                return;
            }
        }
    }
    let bound = if options.states < asked { "memory" } else { "states" };
    out(format!("original\tpass\t{}\t{}", original.kept.len(), if original.complete() { "complete" } else { bound }));
    for (name, hit) in &original.covers {
        out(format!("cover\t{}\t{}", field(name), if *hit { "covered" } else { "uncovered" }));
    }
    if options.quick && !original.complete() {
        return;
    }

    let look = |claims: &Claims<M::State>, k: usize, limit: usize, dives: usize, room: Option<&AtomicIsize>| {
        ON.with(|on| on.set(numbers[k]));
        if let Some(site) = M::weaker(numbers[k]) {
            ON.with(|on| on.set(0));
            return Some(original.relaxed(site));
        }
        let search = Search::<M> {
            original: &original,
            claims,
            number: numbers[k],
            limit,
            fresh: original.kept.over(),
            order: Vec::new(),
            place: Vec::new(),
            room,
            added: 0,
            crowded: false,
        };
        let answer = match M::claim(numbers[k]) {
            Some("") => search.answer(dives).map(|answer| match answer {
                Answer::Noticed { .. } | Answer::Undecided(_) | Answer::Unreached | Answer::Refused(_) => answer,
                _ => Answer::Untested,
            }),
            Some(name) => Some(original.with_claim(claims, name)),
            None => search.answer(dives),
        };
        crate::hb::take();
        ON.with(|on| on.set(0));
        answer
    };
    let alone = |claims: &Claims<M::State>, k: usize, times: usize, dives: usize| {
        look(claims, k, times * options.fresh, times * dives, None).expect("a search alone has room")
    };
    let mut answers = in_parallel(numbers.len(), || Claims::of::<M>(), |claims, k| alone(claims, k, 1, if options.quick { 0 } else { DIVES }));
    if !options.quick {
        let open: Vec<usize> = (0..answers.len()).filter(|&k| matches!(answers[k], Answer::Undecided(_))).collect();
        super::memory::give_back_freed();
        let room = AtomicIsize::new((TOGETHER * options.fresh) as isize);
        let again = in_parallel(open.len(), || Claims::of::<M>(), |claims, k| look(claims, open[k], AGAIN * options.fresh, AGAIN * DIVES, Some(&room)));
        let claims = Claims::of::<M>();
        for (k, answer) in open.into_iter().zip(again) {
            answers[k] = answer.unwrap_or_else(|| alone(&claims, k, AGAIN, DIVES));
        }
    }
    let mut gaps = Vec::new();
    for (&number, answer) in numbers.iter().zip(answers) {
        let mut say = |status: &str, detail: &str, run: &[Shown]| {
            out(format!("break\t{number}\t{status}\t{}", field(detail)));
            say_run(number, run, out);
        };
        match answer {
            Answer::Noticed { claim, run } => say("noticed", &claim, &run),
            Answer::Refused(why) => say("refused", &why, &[]),
            Answer::Same => say("same", "", &[]),
            Answer::Fewer(what) => say("fewer", &what, &[]),
            Answer::Unreceived => say("unreceived", "it ends with other messages waiting, and nobody receives them", &[]),
            Answer::Undecided(why) => say("undecided", &why, &[]),
            Answer::Unreached => say("unreached", "", &[]),
            Answer::Untested => say("untested", "the claim holds either way", &[]),
            Answer::Unnoticed(gap) => {
                say("unnoticed", &gap.differs, &gap.run);
                gaps.push((number, gap));
            }
            Answer::Unread(gap) => {
                say("unread", &gap.differs, &gap.run);
                gaps.push((number, gap));
            }
        }
    }
    for (number, gap) in gaps.iter().filter(|(_, gap)| !gap.hint.is_empty()) {
        out(format!("hint\t{number}\t{}", field(&gap.hint)));
    }
    if options.suggest && !gaps.is_empty() {
        for claim in suggest::claims::<M>(&original, &gaps) {
            let numbers: Vec<String> = claim.breaks.iter().map(u32::to_string).collect();
            out(format!("{}\t{}\t{}\t{}\t{}", claim.turn, claim.kind, numbers.join(","), field(&claim.name), field(&claim.expr)));
        }
    }
}

/// Why the original gives no pass that a broken program could be held against.
enum Stop {
    Broken(String),
    Vacuous(String),
}

/// Why a claim whose left side is never true keeps the checker from giving a pass.
fn idle(triggered: &HashMap<&str, bool>) -> Option<String> {
    let name = triggered.iter().filter(|(_, any)| !**any).map(|(name, _)| *name).min()?;
    Some(format!("`{name}` is never triggered, so the checker gives no pass"))
}

/// For each state, those that a step leads from to it.
fn sources(graph: &Graph) -> Result<Vec<Vec<u32>>, String> {
    let mut from = vec![Vec::new(); graph.len()];
    for at in 0..graph.len() {
        for edge in graph.row(at).map_err(|e| e.to_string())?.iter() {
            from[edge.to].push(at as u32);
        }
    }
    Ok(from)
}

/// Whether some run reaches the goal from every state.
fn always_possible(sources: &[Vec<u32>], goal: &Flags) -> bool {
    let mut can: Vec<bool> = (0..sources.len()).map(|at| goal.get(at)).collect();
    let mut open: Vec<u32> = (0..can.len() as u32).filter(|&k| can[k as usize]).collect();
    while let Some(at) = open.pop() {
        for &from in &sources[at as usize] {
            if !std::mem::replace(&mut can[from as usize], true) {
                open.push(from);
            }
        }
    }
    can.iter().all(|&c| c)
}

/// Shared values that a program which never ends may come back to.
fn returning<M: Audited>(original: &Original<M::State>) -> Vec<Goal> {
    let Some(reach) = &original.seen.endless else { return Vec::new() };
    let cells = M::cells(&original.kept.state(0));
    let few = |had: &HashSet<i64>| (2..=RETURNING).contains(&had.len()) && !had.contains(&OPAQUE);
    let mut all: Vec<Goal> = reach
        .cells
        .iter()
        .zip(&reach.had)
        .filter(|(&c, had)| cells[c].nameable && !cells[c].coded && few(had))
        .flat_map(|(&cell, had)| had.iter().map(move |&value| Goal::Value { cell, value }))
        .collect();
    all.sort_by_key(|goal| match goal {
        Goal::Value { cell, value } => (*cell, *value),
        Goal::Done(_) | Goal::At { .. } => (0, 0),
    });
    all.truncate(VALUES);
    all
}

/// The most values of a cell that are goals, and the most goals of that kind.
const RETURNING: usize = 4;
const VALUES: usize = 32;

/// Those that a program must reach, and those that it can only always still reach. With them comes
/// what [`Seen`] keeps of the sides of the claims about whole runs.
#[derive(Default)]
struct Goals {
    reached: Vec<(Goal, Flags)>,
    possible: Vec<(Goal, Flags)>,
    sides: Vec<Flags>,
    asked: HashSet<u32>,
}

/// The goals that every fair run of the original reaches again and again, those that it can only
/// always still reach, or a claim about whole runs that it breaks. Only `compares` asks for goals.
fn progress<M: Audited>(original: &Original<M::State>, compares: bool) -> Result<Result<Goals, Stop>, String> {
    let claims = Claims::of::<M>();
    let graph = graph_of(original)?;
    let sources = if original.seen.endless.is_some() { sources(&graph)? } else { Vec::new() };
    let fair = fair_mask::<M>(original.processes);
    let outside = |id: usize| original.outside[id];
    let mut found = Goals::default();
    let note = |_: &Held<M::State>| ASKED.with(|a| found.asked.extend(a.borrow_mut().drain(..)));
    ASKED.with(|a| a.borrow_mut().clear());
    let sides = sides::<M>(&claims, original.kept.states().inspect(note));
    ASKED.with(|a| found.asked.extend(a.borrow_mut().drain(..)));
    // A claim whose sides cannot be told ends the audit in its turn.
    let mut next = sides.iter().map(|side| side.as_ref().map_err(String::clone));
    let mut next = || next.next().expect("each claim has its sides");
    let mut triggered: HashMap<&str, bool> = HashMap::new();
    let pairs = claims.leads_to.iter().map(|_| Ok((next()?, next()?))).collect::<Result<Vec<_>, String>>()?;
    for (property, (p, q)) in claims.leads_to.iter().zip(&pairs) {
        if super::relied(&property.name) {
            graph.assume(Flags::clone(p), Flags::clone(q));
        }
    }
    for (property, (p, q)) in claims.leads_to.iter().zip(pairs) {
        if super::relied(&property.name) {
            continue;
        }
        if escapes(&graph, p, q, fair, &outside)?.is_some() || late(&graph, p, q, property.within)?.is_some() {
            return Ok(Err(Stop::Broken(property.name.clone())));
        }
        *triggered.entry(property.name.split('[').next().unwrap_or_default()).or_default() |= p.any();
    }
    if let Some(why) = idle(&triggered) {
        return Ok(Err(Stop::Vacuous(why)));
    }
    for property in &claims.persistence {
        let p = next()?;
        if leaves(&graph, p, fair, &outside)?.is_some() {
            return Ok(Err(Stop::Broken(property.name.clone())));
        }
    }
    found.sides = sides.into_iter().collect::<Result<_, _>>()?;
    if !compares {
        return Ok(Ok(found));
    }
    let always = everywhere(original.kept.len());
    let of = |pid: usize| std::iter::once(Goal::Done(pid)).chain((0..M::label_names(pid).len().min(64) as u32).map(move |label| Goal::At { pid, label }));
    let all: Vec<Goal> = (0..original.processes).flat_map(of).chain(returning::<M>(original)).collect();
    for (&goal, q) in all.iter().zip(holding::<M>(original.kept.states(), &all)) {
        if q.any() && escapes(&graph, &always, &q, fair, &outside)?.is_none() {
            found.reached.push((goal, q));
        } else if q.any() && original.seen.endless.is_some() && always_possible(&sources, &q) {
            found.possible.push((goal, q));
        }
    }
    Ok(Ok(found))
}

/// `work(k)` for each `k`, in order, computed on every core. The answers do not depend on which
/// thread computes which.
fn in_parallel<T: Send, C>(count: usize, each: impl Fn() -> C + Sync, work: impl Fn(&C, usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let run = RUN.get();
    let threads = std::env::var("DANGER_CHECK_THREADS")
        .ok()
        .and_then(|n| n.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
        .clamp(1, THREADS)
        .min(count.max(1));
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let _joined = run.join();
                    let context = each();
                    let mut mine = Vec::new();
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= count {
                            return mine;
                        }
                        mine.push((k, work(&context, k)));
                    }
                })
            })
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("an audit thread does not panic")).collect()
    });
    all.sort_by_key(|(k, _)| *k);
    all.into_iter().map(|(_, t)| t).collect()
}

