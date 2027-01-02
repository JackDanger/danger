//! Proves that an answer comes at last, by a measure of what is left to do.
//!
//! While an answer is due, no step makes the measure larger. At every such state some fair process is a
//! helper: it can step, its step makes the measure smaller, and it stays a helper until then or until
//! the measure falls. So the helper moves at last, and the measure cannot fall for ever.
//!
//! The measure is a list, of which the first entry that a step changes counts. An entry is a word, or
//! one number for each process of a set, by where the process is and by some comparisons. Of such
//! numbers no step may raise any. Both, and the helpers, are read off every state of small instances.
//! The solver then shows the four conditions for the steps of the program itself.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::Arc;

use super::super::facts::{view, Shape, View};
use super::super::saved::run::leaves;
use super::super::saved::trail::{self, Needed, Part};
use super::super::saved::written::hidden;
use super::super::solver::{Halt, Verdict};
use super::super::steps::{Stop, Transition, LATE};
use super::super::term::{Env, Known as _, Memo, Scalar, Set, Sort, Value, T};
use super::builtin::Known;
use super::{Keys, Overflow, Search};
use crate::formal::control::eval::Kind;

/// The states of one small instance that are looked at, and the steps of all of them.
const STATES: usize = 8000;
const EDGES: usize = 150_000;
/// How few states a test of the solver's part alone looks at.
#[cfg(test)]
const BLIND: [usize; 4] = [8, 16, 40, 160];
/// How often a step that draws a value is tried from one state.
const DRAWS: usize = 6;
/// The comparisons that tell the processes of one set apart, and those that are also tried in pairs.
const ATOMS: usize = 128;
const PAIRED: usize = 48;
const LEVELS: usize = 40;
/// How often a measure is learned again without what the solver refuted.
const TRIES: usize = 24;
const COUNTERS: usize = 1200;
/// How many steps are asked about at once at first, when one often refutes a measure, and at most.
const FIRST: usize = 4;
const AT_ONCE: usize = 16;
/// The numbers of the program that a word is compared with or measured from.
const NUMBERS: usize = 6;

/// The slots that a table treats alike.
#[derive(Clone)]
struct Group {
    set: usize,
    slots: Vec<usize>,
    atoms: Vec<Vec<T>>,
    priority: usize,
}

/// Where a process is, and what the comparisons of a table say of it.
type Place = (u64, u64);

#[derive(Clone, Debug)]
struct Table {
    group: usize,
    atoms: Vec<usize>,
    ranks: BTreeMap<Place, u64>,
}

/// A word that may count what is left. One that a process owns counts only at some of its places.
#[derive(Clone, Copy)]
struct Counter {
    word: T,
    slot: Option<usize>,
    tier: u8,
}

#[derive(Clone, Debug)]
struct CleanSpec {
    held: crate::ast::Tokens,
    sent: crate::ast::Tokens,
}

#[derive(Clone, Debug)]
enum Level {
    Word(T, Option<(usize, BTreeSet<u64>)>),
    Table(Table),
    Clean(usize),
}

/// What to ask of one step of the program.
struct Ask<'s> {
    step: &'s Transition,
    mover: Option<&'s Stop>,
    given: Vec<T>,
    /// What is given of the step itself, and the messages that it names.
    base: (Vec<T>, Keys),
    roots: Vec<T>,
    /// What has to hold after it, and whether that may rest on the room in a mailbox.
    wanted: Vec<(About, bool, T)>,
}

impl Ask<'_> {
    fn queries(&self) -> Vec<(usize, T)> {
        self.wanted.iter().enumerate().map(|(k, (.., t))| (k, *t)).collect()
    }
}

/// What identifies a level to one that the solver has refuted: a table by what it tells apart.
type Name = (Option<T>, usize, Vec<usize>);

impl Level {
    fn name(&self) -> Name {
        match self {
            Level::Word(t, _) => (Some(*t), 0, Vec::new()),
            Level::Table(table) => (None, table.group, table.atoms.clone()),
            Level::Clean(idx) => (None, usize::MAX - idx, Vec::new()),
        }
    }
}

/// The levels that a step of the program may raise, and the helpers that it may stop, though no small
/// instance shows it.
#[derive(Default)]
struct Refuted {
    levels: BTreeSet<Name>,
    helpers: BTreeSet<(usize, Vec<usize>)>,
    bad_places: BTreeSet<(usize, Vec<usize>, u64)>,
    recv_helpers: BTreeSet<(usize, usize, usize)>,
}

#[derive(Debug)]
enum Falls {
    Always,
    NoHelper,
    /// A step puts the answer off, for all that is shown of these levels and helpers.
    Lost { why: String, from: Option<u64>, levels: Vec<usize>, helpers: Vec<usize>, recv_helpers: Vec<usize> },
}

/// The level chosen after others, and which of the steps that they leave it lowers. What is refuted
/// only grows, so a choice stays the best one until it is refuted itself.
#[derive(Clone)]
struct Choice {
    /// The most comparisons that a table could use.
    most: usize,
    /// No table of any size was of use, so a larger one may be.
    late: bool,
    best: Option<(Level, Vec<bool>)>,
}

/// What the search for one measure leaves for the next one on the same sample.
struct Chosen {
    /// The choices made after each row of levels.
    after: HashMap<Vec<Name>, Vec<Choice>>,
    /// For each counter, the edges on which what it says or the place of its owner changes.
    moves: Vec<Vec<usize>>,
}

impl Chosen {
    fn new(sample: &Sample, words: &[Counter]) -> Chosen {
        let moves = |(word, counter): (usize, &Counter)| {
            let (says, at) = (&sample.words[word], counter.slot.map(|s| &sample.spots[s].1));
            let still = |e: &Edge| says[e.from] == says[e.to] && at.is_none_or(|at| at[e.from] == at[e.to]);
            sample.edges.iter().filter(|e| !still(e)).map(|e| e.id).collect()
        };
        Chosen { after: HashMap::new(), moves: words.iter().enumerate().map(moves).collect() }
    }
}

/// What a condition on a step is about.
#[derive(Clone, Copy)]
enum About {
    Level(usize),
    Helper(usize),
    RecvHelper(usize),
}

/// The processes of a group that are at one of these places and able to step are helpers.
#[derive(Clone, Debug)]
struct Helpers {
    group: usize,
    atoms: Vec<usize>,
    places: BTreeSet<Place>,
}

/// Strong per-sender receive helper on a fair, pairwise-FIFO (`!unordered`) mailbox.
#[derive(Clone, Debug)]
struct ReceiveHelper {
    receiver: usize,
    sender: usize,
    family: usize,
    /// Maps receiver PC -> local return rank (`0` iff at a receive accepting `family`).
    return_ranks: BTreeMap<u64, u64>,
}

struct Edge {
    /// Its place among the edges of the sample.
    id: usize,
    from: usize,
    to: usize,
    slot: usize,
    recv_from: Option<(usize, usize)>,
}

/// The states of small instances in which an answer is due, and the steps between two of them.
struct Sample {
    /// Whether every step from here is among the edges.
    whole: Vec<bool>,
    /// Where each slot is, or nothing if there is no such process.
    at: Vec<Vec<Option<u64>>>,
    able: Vec<Vec<bool>>,
    edges: Vec<Edge>,
    /// What each counter says in every state.
    words: Vec<Vec<u64>>,
    /// Where each slot is in every state, as a number among its locations. The number after them is for
    /// no process.
    spots: Vec<(Vec<u64>, Vec<u32>)>,
    /// Value (`1` = dirty, `0` = clean) of each extracted `CleanSpec` per sampled state.
    cleans: Vec<Vec<u64>>,
    /// Waiting message count for each `(receiver, sender, family)` candidate channel per sampled state.
    channels: Vec<(usize, usize, usize)>,
    channel_counts: Vec<Vec<u64>>,
    /// For each group, the places of its processes in every state.
    stand: Vec<Stand>,
}

/// Where the processes of a group are in every state, one state after the other.
#[derive(Default)]
struct Stand {
    /// The locations at which some process is.
    spots: Vec<u64>,
    /// The number of a location and the comparisons that hold there, for all that a process is ever at.
    kinds: Vec<(u32, u128)>,
    /// The number of its kind for each slot, or [`NOBODY`].
    here: Vec<u32>,
}

/// No process.
const NOBODY: u32 = u32::MAX;

impl Stand {
    fn new(slots: &[usize], at: &[Vec<Option<u64>>], says: &[Vec<Vec<bool>>]) -> Stand {
        let spots: BTreeSet<u64> = at.iter().flat_map(|at| slots.iter().filter_map(|s| at[*s])).collect();
        let spots: Vec<u64> = spots.into_iter().collect();
        let said = |all: &Vec<bool>| all.iter().enumerate().map(|(a, holds)| u128::from(*holds) << a).sum();
        let (mut kinds, mut known) = (Vec::new(), HashMap::new());
        let mut here = Vec::with_capacity(at.len() * slots.len());
        for (at, says) in at.iter().zip(says) {
            for (s, says) in slots.iter().zip(says) {
                let kind = at[*s].and_then(|at| spots.binary_search(&at).ok()).map(|at| (at as u32, said(says)));
                here.push(kind.map_or(NOBODY, |kind| {
                    *known.entry(kind).or_insert_with(|| {
                        kinds.push(kind);
                        kinds.len() as u32 - 1
                    })
                }));
            }
        }
        Stand { spots, kinds, here }
    }

    /// The number of each kind's place as far as `atoms` tell places apart. It is below
    /// [`Stand::places`].
    fn kinds(&self, atoms: &[usize]) -> Vec<u32> {
        let place = |(at, says): &(u32, u128)| (at << atoms.len()) + atoms.iter().enumerate().map(|(n, a)| ((says >> a & 1) as u32) << n).sum::<u32>();
        self.kinds.iter().map(place).collect()
    }

    /// The number of each process's place in every state.
    fn numbers(&self, atoms: &[usize]) -> Vec<u32> {
        let of = self.kinds(atoms);
        self.here.iter().map(|h| of.get(*h as usize).copied().unwrap_or(NOBODY)).collect()
    }

    fn places(&self, atoms: &[usize]) -> usize {
        self.spots.len() << atoms.len()
    }

    fn place(&self, atoms: &[usize], number: usize) -> Place {
        (self.spots[number >> atoms.len()], number as u64 & ((1 << atoms.len()) - 1))
    }
}

/// How far each of the numbered nodes is from the end once each cycle is one node.
fn heights(nodes: usize, edges: &[Vec<usize>]) -> Vec<u64> {
    let (mut index, mut low, mut on) = (vec![usize::MAX; nodes], vec![0; nodes], vec![false; nodes]);
    let (mut stack, mut next) = (Vec::new(), 0);
    let mut component = vec![usize::MAX; nodes];
    let mut height: Vec<u64> = Vec::new();
    for root in 0..nodes {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work = vec![(root, 0)];
        while let Some((n, k)) = work.pop() {
            if k == 0 {
                (index[n], low[n], on[n]) = (next, next, true);
                next += 1;
                stack.push(n);
            } else if on[edges[n][k - 1]] {
                low[n] = low[n].min(low[edges[n][k - 1]]);
            }
            if let Some(&to) = edges[n].get(k) {
                work.push((n, k + 1));
                if index[to] == usize::MAX {
                    work.push((to, 0));
                } else if on[to] {
                    low[n] = low[n].min(index[to]);
                }
                continue;
            }
            if low[n] == index[n] {
                let mut mine = Vec::new();
                while let Some(m) = stack.pop() {
                    on[m] = false;
                    component[m] = height.len();
                    mine.push(m);
                    if m == n {
                        break;
                    }
                }
                let below = mine.iter().flat_map(|m| &edges[*m]).filter(|to| component[**to] != height.len()).map(|to| height[component[*to]] + 1);
                height.push(below.max().unwrap_or(0));
            }
        }
    }
    component.into_iter().map(|c| height[c]).collect()
}

fn choices(count: usize, size: usize) -> Vec<Vec<usize>> {
    match size {
        0 => vec![Vec::new()],
        1 => (0..count).map(|a| vec![a]).collect(),
        _ => (0..count.min(PAIRED)).flat_map(|a| (a + 1..count.min(PAIRED)).map(move |b| vec![a, b])).collect(),
    }
}

impl Search<'_, '_> {
    /// Why no measure proves that the answer comes, or nothing if one does.
    pub(super) fn eventually(&mut self, known: &Known<'_>, overflow: Overflow) -> Result<Option<String>, Halt> {
        // An answer that holds in every state, or a question that none asks, is never due: no measure is needed.
        // A claim guarded by a param that the model holds (`SCEN != 3 || ..`) is such a one outside its scenario.
        let answered = self.system.promise_answers.is_some_and(|q| self.terms.as_bool(q) == Some(true));
        let unasked = self.system.promise_asks.is_some_and(|p| self.terms.as_bool(p) == Some(false));
        if answered || unasked {
            return Ok(None);
        }
        let fair = self.system.fair.clone();
        let able = self.able();
        let cleans = self.clean_specs();
        let (mut groups, mut words) = self.compared();
        // The measure that the claim gives comes last among the words, and is tried first.
        let given = words.len();
        words.extend(self.system.promise_measure.iter().map(|&word| Counter { word, slot: None, tier: 0 }));
        let name = self.measured_by(&groups, &words, &able, overflow);
        let every = groups.clone();
        if let Some(needed) = trail::ask(name) {
            let channels = self.channels();
            let there = |h: &ReceiveHelper| channels.contains(&(h.receiver, h.sender, h.family));
            if let Some((levels, helpers, recv_helpers)) = read(&needed, &every, &words, cleans.len()).filter(|read| read.2.iter().all(there)) {
                let waits_facts = self.waits_facts(known, overflow)?;
                let work = self.meter.spent();
                if matches!(self.falls(known, overflow, &every, &able, (&levels, &helpers, &recv_helpers), &cleans, &waits_facts, AT_ONCE)?, Falls::Always) {
                    let work = (self.meter.spent() - work).max(trail::COSTLY);
                    self.traced(name, None, work, ("as the file says", Verdict::Unsat));
                    self.meter.note((name, needed, work));
                    return Ok(None);
                }
            }
        }
        let Some(sample) = self.sample(&mut groups, &able, &words, &cleans)? else { return Ok(Some("no small instance shows how the answer comes".to_owned())) };
        let waits_facts = self.waits_facts(known, overflow)?;
        if sample.at.is_empty() {
            let never = matches!(self.falls(known, overflow, &groups, &able, (&[], &[], &[]), &cleans, &waits_facts, FIRST)?, Falls::Always);
            return Ok((!never).then(|| "no small run asks for an answer".to_owned()));
        }
        let mut last = "in small instances no simple measure falls until the answer comes".to_owned();
        let mut tried: HashSet<String> = HashSet::new();
        let mut refuted = Refuted::default();
        let mut chosen = Chosen::new(&sample, &words);
        let mut recv_accepts: BTreeMap<(usize, usize), BTreeSet<u64>> = BTreeMap::new();
        let mut given_why = None;
        for &(r, _, f) in &sample.channels {
            let set = self.system.state.slots[r].set;
            let pcs: BTreeSet<u64> = self.system.locations[set]
                .iter()
                .enumerate()
                .filter_map(|(pc, loc)| {
                    let (defers, _) = loc.receive()?;
                    let mut e = super::super::eval::Eval::new(&self.system.world, &mut self.terms, self.system.state.clone());
                    e.never_deferred(f, defers, loc.line).then_some(pc as u64)
                })
                .collect();
            recv_accepts.insert((r, f), pcs);
        }
        // The given measure, with the helpers that the small instances show for the steps it leaves as they
        // were, is checked by the same four conditions as one that is looked for.
        if given < words.len() {
            let mut left: Vec<&Edge> = sample.edges.iter().collect();
            let mut levels = Vec::new();
            for (w, word) in words.iter().enumerate().skip(given) {
                let mut lowers = falls(&sample, &left, w, None).into_iter();
                left.retain(|_| lowers.next() == Some(false));
                levels.push(Level::Word(word.word, None));
            }
            let mut why = "in small instances no helper is seen to lower the given measure".to_owned();
            for size in 0..=2 {
                let Some((helpers, recv_helpers)) = helpers(&groups, &sample, &fair, &left, size, &Refuted::default(), &recv_accepts) else { continue };
                if !tried.insert(format!("{levels:?}{helpers:?}{recv_helpers:?}")) {
                    continue;
                }
                match self.falls(known, overflow, &groups, &able, (&levels, &helpers, &recv_helpers), &cleans, &waits_facts, FIRST)? {
                    Falls::Always => {
                        if let Some(needed) = written(&levels, &helpers, &recv_helpers, &groups, &every, &words) {
                            self.meter.note((name, needed, u64::MAX));
                        }
                        return Ok(None);
                    }
                    Falls::NoHelper => why = "nothing shows that some process can go on that lowers the given measure".to_owned(),
                    Falls::Lost { why: lost, .. } => why = lost,
                }
            }
            given_why = Some(why);
        }
        for sizes in [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)] {
            let mut no_helper_retries = 0usize;
            let mut min_levels = 0usize;
            let mut drain_retries = 0usize;
            for _ in 0..TRIES {
                let Some((levels, helpers, recv_helpers)) = measure(&groups, &sample, &words, &fair, sizes, &refuted, &recv_accepts, min_levels, &mut chosen) else {
                    if min_levels > 0 {
                        min_levels = 0;
                        drain_retries = 4;
                        continue;
                    }
                    break;
                };
                if !tried.insert(format!("{levels:?}{helpers:?}{recv_helpers:?}")) {
                    if min_levels > 0 {
                        min_levels = 0;
                        drain_retries = 4;
                        continue;
                    }
                    break;
                }
                let answer = self.falls(known, overflow, &groups, &able, (&levels, &helpers, &recv_helpers), &cleans, &waits_facts, FIRST)?;
                match answer {
                    Falls::Always => {
                        if let Some(needed) = written(&levels, &helpers, &recv_helpers, &groups, &every, &words) {
                            self.meter.note((name, needed, u64::MAX));
                        }
                        return Ok(None);
                    }
                    Falls::NoHelper => {
                        last = "nothing shows that some process can go on that brings the answer nearer".to_owned();
                        if sizes.0 > 0 && levels.len() < LEVELS && drain_retries < 4 {
                            drain_retries += 1;
                            min_levels = (levels.len() + 2).min(LEVELS);
                            continue;
                        }
                        min_levels = levels.len();
                        let mut added = false;
                        for h in &helpers {
                            if (sizes.1 == 0 || h.atoms.len() == sizes.1) && !groups[h.group].atoms.is_empty() {
                                added |= refuted.helpers.insert((h.group, h.atoms.clone()));
                            }
                        }
                        for rh in &recv_helpers {
                            added |= refuted.recv_helpers.insert((rh.receiver, rh.sender, rh.family));
                        }
                        no_helper_retries += 1;
                        if !added || sizes.1 == 0 || no_helper_retries >= 12 {
                            break;
                        }
                    }
                    Falls::Lost { why, from, levels: grows, helpers: stops, recv_helpers: bad_recv } => {
                        min_levels = 0;
                        drain_retries = 0;
                        last = why;
                        refuted.levels.extend(grows.iter().map(|k| levels[*k].name()));
                        for k in stops {
                            let h = &helpers[k];
                            if let Some(pc) = from {
                                if h.places.iter().any(|&(p, _)| p == pc)
                                    && h.places.iter().any(|&(p, _)| p != pc)
                                    && refuted.bad_places.insert((h.group, h.atoms.clone(), pc))
                                {
                                    continue;
                                }
                            }
                            refuted.helpers.insert((h.group, h.atoms.clone()));
                        }
                        refuted.recv_helpers.extend(bad_recv.iter().map(|k| (recv_helpers[*k].receiver, recv_helpers[*k].sender, recv_helpers[*k].family)));
                    }
                }
            }
        }
        Ok(Some(match given_why {
            Some(given) => format!("the measure it gives does not prove it: {given}; nor does one looked for: {last}"),
            None => last,
        }))
    }

    /// What a file calls the question which measure proves that the answer comes.
    fn measured_by(&mut self, groups: &[Group], words: &[Counter], able: &[T], overflow: Overflow) -> trail::Name {
        let steps = self.system.transitions.iter().flat_map(|t| t.when.iter().copied().chain([t.next.slots[t.slot].pc]));
        let atoms = groups.iter().flat_map(|g| g.atoms.iter().flatten().copied());
        let all: Vec<T> = steps.chain(atoms).chain(words.iter().map(|c| c.word)).chain(able.iter().copied()).chain(self.system.promise_answers).chain(self.system.promise_asks).collect();
        let prints: Vec<u64> = all.iter().map(|t| self.prints.of(&self.terms, *t)).collect();
        prints.into_iter().fold(trail::Name::of(all.len()).and(u64::from(overflow == Overflow::Excluded)), trail::Name::and)
    }

    /// For each slot, whether its process can step.
    fn able(&mut self) -> Vec<T> {
        let system = self.system;
        let state = view(&self.terms, &system.state);
        let mut mine: Set = leaves(&state, &state, &system.state).into_iter().flatten().collect();
        mine.extend(system.params.iter().map(|p| p.1));
        mine.extend(system.state.slots.iter().flat_map(|s| [s.index, s.exists]));
        let has_symbolic_fair = system
            .world
            .procs
            .iter()
            .enumerate()
            .any(|(set, shape)| system.fair[set] && !system.idle[set] && shape.symbolic);
        let has_symbolic_idle = system
            .world
            .procs
            .iter()
            .enumerate()
            .any(|(set, shape)| system.idle[set] && shape.symbolic);
        let mut quiet_parts = Vec::new();
        let mut idle_started_parts = Vec::new();
        for other in 0..system.state.slots.len() {
            let other_set = system.state.slots[other].set;
            if system.idle[other_set] {
                for (at, loc) in system.locations[other_set].iter().enumerate() {
                    if loc.text == "start" {
                        let at_bv = self.terms.bv(16, at as u64);
                        let pc_at = self.terms.eq(system.state.slots[other].pc, at_bv);
                        let at_start = self.terms.and(&[system.state.slots[other].exists, pc_at]);
                        idle_started_parts.push(self.terms.not(at_start));
                    }
                }
            }
            if !system.fair[other_set] || system.idle[other_set] {
                continue;
            }
            for s in system.stops.iter().filter(|s| s.slot == other) {
                let loc = &system.locations[other_set][s.from];
                let en = if let Some((_, timeout)) = loc.receive() {
                    self.receive_may_step(other, timeout)
                } else if s.waits_unseen {
                    self.terms.bool(true)
                } else if self.terms.constants(&[s.enabled]).iter().all(|t| mine.contains(t)) {
                    s.enabled
                } else {
                    self.terms.bool(true)
                };
                let parts: Vec<T> = s
                    .here
                    .iter()
                    .copied()
                    .chain([system.state.slots[other].exists, en])
                    .collect();
                let moves = self.terms.and(&parts);
                quiet_parts.push(self.terms.not(moves));
            }
        }
        let all_fair_quiet = self.terms.and(&quiet_parts);
        let all_idle_started = self.terms.and(&idle_started_parts);
        let mut out = Vec::new();
        for slot in 0..system.state.slots.len() {
            let set = system.state.slots[slot].set;
            if !system.idle[set] && has_symbolic_idle {
                out.push(self.terms.bool(false));
                continue;
            }
            let mut any = Vec::new();
            for stop in system.stops.iter().filter(|s| s.slot == slot) {
                let location = &system.locations[set][stop.from];
                let is_idle_tick = system.idle[set] && location.text != "start";
                if is_idle_tick && has_symbolic_fair {
                    continue;
                }
                let has_step = system
                    .transitions
                    .iter()
                    .chain(&system.mirrored)
                    .any(|t| t.slot == slot && t.from == stop.from);
                if !has_step {
                    continue;
                }
                if let Some((defers, timeout)) = location.receive() {
                    let ready = self.receive_able(slot, defers, timeout, location.line);
                    let mut parts: Vec<T> = stop.here.iter().copied().chain([ready]).collect();
                    if is_idle_tick {
                        parts.push(all_fair_quiet);
                    } else if !system.idle[set] && !idle_started_parts.is_empty() {
                        parts.push(all_idle_started);
                    }
                    any.push(self.terms.and(&parts));
                } else if self.terms.constants(&[stop.enabled]).iter().all(|t| mine.contains(t)) {
                    let mut parts: Vec<T> = stop.here.iter().copied().chain([stop.enabled]).collect();
                    if is_idle_tick {
                        parts.push(all_fair_quiet);
                    } else if !system.idle[set] && !idle_started_parts.is_empty() {
                        parts.push(all_idle_started);
                    }
                    any.push(self.terms.and(&parts));
                }
            }
            out.push(self.terms.or(&any));
        }
        out
    }

    fn receive_may_step(&mut self, slot: usize, timeout: bool) -> T {
        if timeout {
            return self.terms.bool(true);
        }
        let system = self.system;
        let (set, me) = (system.state.slots[slot].set, system.state.slots[slot].index);
        let zero = self.terms.bv(64, 0);
        let mut ready = Vec::new();
        for (family, _) in system.world.mail.families.iter().enumerate().filter(|(_, f)| f.to == set) {
            let total = system
                .world
                .mail
                .tracked
                .iter()
                .position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, super::super::mail::Seen::Waiting, &[0]));
            let Some(total) = total else {
                return self.terms.bool(true);
            };
            let all = system.world.mail.read(&system.world, &mut self.terms, &system.state, total, &[me]);
            let empty = self.terms.eq(all, zero);
            ready.push(self.terms.not(empty));
        }
        self.terms.or(&ready)
    }

    /// Whether the process in `slot` can take a `receive` step in the current state: always when
    /// it has a timeout, otherwise when a non-deferred message family has a waiting message for it.
    fn receive_able(&mut self, slot: usize, defers: &[crate::ast::Tokens], timeout: bool, line: u32) -> T {
        if timeout {
            return self.terms.bool(true);
        }
        let system = self.system;
        let (set, me) = (system.state.slots[slot].set, system.state.slots[slot].index);
        let zero = self.terms.bv(64, 0);
        let mut ready = Vec::new();
        for (family, _) in system.world.mail.families.iter().enumerate().filter(|(_, f)| f.to == set) {
            if !defers.is_empty() {
                let mut e = super::super::eval::Eval::new(&system.world, &mut self.terms, system.state.clone());
                if !e.never_deferred(family, defers, line) {
                    continue;
                }
            }
            let total = system
                .world
                .mail
                .tracked
                .iter()
                .position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, super::super::mail::Seen::Waiting, &[0]));
            if let Some(total) = total {
                let all = system.world.mail.read(&system.world, &mut self.terms, &system.state, total, &[me]);
                let empty = self.terms.eq(all, zero);
                ready.push(self.terms.not(empty));
            }
        }
        self.terms.or(&ready)
    }

    /// The groups, with the comparisons that tell their processes apart, and the words that may count
    /// what is left.
    fn compared(&mut self) -> (Vec<Group>, Vec<Counter>) {
        let system = self.system;
        let state = view(&self.terms, &system.state);
        let mut groups: Vec<Group> = Vec::new();
        for (k, slot) in system.state.slots.iter().enumerate() {
            let mine = system.world.me.as_ref().is_some_and(|(me, _)| *me == slot.index);
            let like = groups.iter_mut().find(|g| system.world.procs[slot.set].symbolic && !mine && g.set == slot.set);
            match like {
                Some(group) => group.slots.push(k),
                None => groups.push(Group { set: slot.set, slots: vec![k], atoms: Vec::new(), priority: 0 }),
            }
        }
        let steps: Vec<T> = system
            .transitions
            .iter()
            .flat_map(|t| t.when.iter().filter(|g| !t.room.contains(g)).copied().chain([t.next.slots[t.slot].pc]))
            .collect();
        let numbers: Vec<(u32, u64)> = self.terms.numbers(&steps).into_iter().filter(|(w, _)| *w != 16).take(NUMBERS).collect();
        let plain = |name: &str| !name.starts_with("__") && !name.contains(".unwrap");
        let mut shared: Vec<(T, Shape)> = state.globals.iter().filter(|(n, _)| !hidden(system, n) && plain(n)).map(|(_, l)| *l).collect();
        let shaped = |terms: &super::Terms, t: T| (t, Shape::Int(terms.width(t), false));
        let mut limit_words: Vec<T> = system.params.iter().filter(|(n, ..)| n != super::super::response::ME).map(|p| p.1).collect();
        shared.extend(limit_words.iter().copied().map(|t| shaped(&self.terms, t)));
        let param_terms = limit_words.clone();
        for lim in self.terms.limits(&steps, &param_terms) {
            if !limit_words.contains(&lim) {
                limit_words.push(lim);
            }
            let entry = shaped(&self.terms, lim);
            if !shared.contains(&entry) {
                shared.push(entry);
            }
        }
        let mut mail_totals: HashSet<T> = HashSet::new();
        for family in 0..system.world.mail.families.len() {
            let total = system
                .world
                .mail
                .tracked
                .iter()
                .position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, super::super::mail::Seen::Waiting, &[]));
            if let Some(total) = total {
                let count = system.world.mail.read(&system.world, &mut self.terms, &system.state, total, &[]);
                shared.push((count, Shape::Int(64, false)));
                mail_totals.insert(count);
            }
        }
        // Boolean payload flags on waiting messages (e.g., stained Token in transit).
        let mut msg_flag_bools: Vec<T> = Vec::new();
        for (k, t) in system.world.mail.tracked.iter().enumerate() {
            if t.seen != super::super::mail::Seen::Waiting || t.keep.len() != 1 || t.keep[0] < super::super::mail::HEADER {
                continue;
            }
            let f = &system.world.mail.families[t.family];
            let part = t.keep[0];
            if super::super::mail::words(&system.world, f).get(part).is_some_and(|(s, _)| *s == Scalar::Bool) {
                let mut key: Vec<T> = super::super::mail::sorts(&system.world, f)
                    .into_iter()
                    .map(|s| match s {
                        Scalar::Bool => self.terms.bool(false),
                        Scalar::Bv(w) => self.terms.bv(w, 0),
                        Scalar::Int => self.terms.int(0),
                    })
                    .collect();
                key[part] = self.terms.bool(true);
                let count = system.world.mail.read(&system.world, &mut self.terms, &system.state, k, &key);
                let zero = self.terms.bv(64, 0);
                let empty = self.terms.eq(count, zero);
                msg_flag_bools.push(self.terms.not(empty));
            }
        }
        // Per-channel `behind` flags when message ordering is tracked.
        let mut behind_bools: Vec<T> = Vec::new();
        if !system.world.mail.behind.is_empty() {
            let zero = self.terms.bv(64, 0);
            for (k, b) in system.world.mail.behind.iter().enumerate() {
                let f = &system.world.mail.families[b.later];
                if let Some(super::super::eval::Val::Map(map)) = system.state.globals.get(&system.world.mail.line(&system.world, k)) {
                    let mut sum = zero;
                    for sender in system.state.slots.iter().filter(|s| f.senders.contains(&s.set)) {
                        let set_bv = self.terms.bv(8, sender.set as u64);
                        for recv in system.state.slots.iter().filter(|r| r.set == f.to) {
                            let may = self.terms.get(*map, &[recv.index, set_bv, sender.index]);
                            behind_bools.push(may);
                            let one = self.terms.bv(64, 1);
                            let bit = self.terms.ite(may, one, zero);
                            sum = self.terms.bin("bvadd", sum, bit);
                        }
                    }
                    if sum != zero {
                        shared.push((sum, Shape::Int(64, false)));
                    }
                }
            }
        }
        // The processes that there is one of say as much to the others as shared state does.
        let single: Vec<usize> = groups.iter().filter(|g| g.slots.len() == 1).map(|g| g.slots[0]).collect();
        let read_arrays: BTreeSet<String> = system
            .locations
            .iter()
            .flatten()
            .filter_map(|l| {
                let op = l.accesses()?;
                let place = op.place()?;
                (place.index.is_some() && matches!(op, crate::ast::Op::Load { order, .. } if *order != crate::ast::Ordering::Relaxed)).then(|| place.name.clone())
            })
            .collect();
        type OwnInfo = (Vec<(T, Shape)>, Vec<T>, BTreeSet<String>);
        let own_triples: Vec<OwnInfo> = (0..state.slots.len()).map(|k| self.own(&state, k, &steps, &read_arrays)).collect();
        let mut own = Vec::with_capacity(own_triples.len());
        let mut own_read_cells = Vec::with_capacity(own_triples.len());
        let mut own_index_names = Vec::with_capacity(own_triples.len());
        for (o, rc, idx_n) in own_triples {
            own.push(o);
            own_read_cells.push(rc);
            own_index_names.push(idx_n);
        }
        let counts = |all: &[(T, Shape)], slot: Option<usize>| -> Vec<Counter> { all.iter().filter(|(_, s)| matches!(s, Shape::Int(_, false))).map(|(word, _)| Counter { word: *word, slot, tier: 0 }).collect() };
        let mut more = Vec::new();
        let mut priority_words: Vec<Counter> = Vec::new();
        for (family, f) in system.world.mail.families.iter().enumerate() {
            if system.world.procs[f.to].symbolic {
                continue;
            }
            let per_recv = system
                .world
                .mail
                .tracked
                .iter()
                .position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, super::super::mail::Seen::Waiting, &[0]));
            if let Some(per_recv) = per_recv {
                for s in system.state.slots.iter().filter(|s| s.set == f.to) {
                    let count = system.world.mail.read(&system.world, &mut self.terms, &system.state, per_recv, &[s.index]);
                    priority_words.push(Counter { word: count, slot: None, tier: 1 });
                }
            }
        }
        let mut words = counts(&shared, None);
        let mut stepped_locals: HashSet<T> = HashSet::new();
        for &k in &single {
            let set = system.state.slots[k].set;
            for (name, (t, shape)) in &state.slots[k].locals {
                if !name.starts_with("__") && !name.contains(".unwrap") && matches!(shape, Shape::Int(_, false)) {
                    words.push(Counter { word: *t, slot: Some(k), tier: 5 });
                    if system.stepped[set].contains(name) {
                        stepped_locals.insert(*t);
                    }
                }
            }
        }
        let base_words = words.clone();
        let saved_priority = priority_words.clone();
        words.append(&mut priority_words);
        // Aggregate boolean sums across explicit slots of each set (e.g., sum active, sum black, sum announced).
        let mut set_slots: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (k, s) in system.state.slots.iter().enumerate() {
            if !system.world.procs[s.set].symbolic {
                set_slots.entry(s.set).or_default().push(k);
            }
        }
        let (zero64, one64) = (self.terms.bv(64, 0), self.terms.bv(64, 1));
        let mut at_start_terms: Vec<T> = Vec::new();
        for slots in set_slots.values() {
            if slots.len() < 2 {
                continue;
            }
            let pc0 = self.terms.bv(16, 0);
            let mut at_start = zero64;
            for &k in slots {
                let here = self.terms.eq(system.state.slots[k].pc, pc0);
                let bit = self.terms.ite(here, one64, zero64);
                at_start = self.terms.bin("bvadd", at_start, bit);
            }
            at_start_terms.push(at_start);
            words.push(Counter { word: at_start, slot: None, tier: 0 });
            let set = system.state.slots[slots[0]].set;
            let done_pc = system.world.procs[set].done;
            for &p in system.graphs[set].keys().filter(|&&p| p != 0 && p != done_pc) {
                let p_bv = self.terms.bv(16, p);
                let mut at_p = zero64;
                for &k in slots {
                    let here = self.terms.eq(system.state.slots[k].pc, p_bv);
                    let bit = self.terms.ite(here, one64, zero64);
                    at_p = self.terms.bin("bvadd", at_p, bit);
                }
                words.push(Counter { word: at_p, slot: None, tier: 1 });
            }
            for (name, _) in state.slots[slots[0]].locals.iter().filter(|(n, (_, s))| !n.starts_with("__") && !n.contains(".unwrap") && *s == Shape::Bool) {
                let mut sum = zero64;
                let mut ok = true;
                for &k in slots {
                    match state.slots[k].locals.get(name) {
                        Some((t, Shape::Bool)) => {
                            let bit = self.terms.ite(*t, one64, zero64);
                            sum = self.terms.bin("bvadd", sum, bit);
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    words.push(Counter { word: sum, slot: None, tier: 0 });
                }
            }
        }
        // Track how many explicit processes hold a stale copy of a `lines` `up` global.
        for (up, _) in &system.witnesses.lines {
            let Some(&(up_t, Shape::Int(64, false))) = state.globals.get(up) else {
                continue;
            };
            for (tset, tw, x) in &system.witnesses.takes {
                if tw != up || system.world.procs[*tset].symbolic {
                    continue;
                }
                let mut sum = zero64;
                let mut count = 0usize;
                for (slot_idx, slot) in system.state.slots.iter().enumerate() {
                    if slot.set != *tset {
                        continue;
                    }
                    if let Some(&(x_t, Shape::Int(64, false))) = state.slots[slot_idx].locals.get(x) {
                        let same = self.terms.eq(x_t, up_t);
                        let stale = self.terms.ite(same, zero64, one64);
                        sum = self.terms.bin("bvadd", sum, stale);
                        count += 1;
                    }
                }
                if count > 0 {
                    words.push(Counter { word: sum, slot: None, tier: 1 });
                }
            }
        }
        // Also add single boolean flags as 0/1 and 1/0 counters so booleans like `black` or `!announced` can be levels.
        let mut single_bool_words: Vec<T> = Vec::new();
        for &k in &single {
            for (name, (t, shape)) in &state.slots[k].locals {
                if !name.starts_with("__") && !name.contains(".unwrap") && *shape == Shape::Bool {
                    let bit = self.terms.ite(*t, one64, zero64);
                    let inv = self.terms.ite(*t, zero64, one64);
                    words.push(Counter { word: bit, slot: None, tier: 1 });
                    words.push(Counter { word: inv, slot: None, tier: 1 });
                    single_bool_words.push(bit);
                    single_bool_words.push(inv);
                }
            }
        }
        for b in &msg_flag_bools {
            let bit = self.terms.ite(*b, one64, zero64);
            words.push(Counter { word: bit, slot: None, tier: 1 });
        }
        for b in &behind_bools {
            let bit = self.terms.ite(*b, one64, zero64);
            words.push(Counter { word: bit, slot: None, tier: 1 });
        }
        let mut quiescent_atom: Option<T> = None;
        if !system.world.mail.families.is_empty() && !system.world.procs.iter().any(|p| p.symbolic) {
            let max64 = self.terms.bv(64, u64::MAX);
            if let Some(p) = system.promise_asks {
                let mut qparts = vec![p];
                for &as_t in &at_start_terms {
                    qparts.push(self.terms.eq(as_t, zero64));
                }
                let quiescent = self.terms.and(&qparts);
                quiescent_atom = Some(quiescent);
                for c in saved_priority.iter().map(|c| c.word).chain(single_bool_words.iter().copied()) {
                    let gated = self.terms.ite(quiescent, c, max64);
                    words.push(Counter { word: gated, slot: None, tier: 2 });
                }
            }
            if quiescent_atom.is_none() {
                let gate_globals: Vec<T> = shared
                    .iter()
                    .filter(|(g, s)| *s == Shape::Int(64, false) && !limit_words.contains(g))
                    .map(|(g, _)| *g)
                    .take(6)
                    .collect();
                for g in gate_globals {
                    let g_zero = self.terms.eq(g, zero64);
                    for c in saved_priority.iter().map(|c| c.word).chain(single_bool_words.iter().copied()) {
                        if g != c {
                            let gated = self.terms.ite(g_zero, c, max64);
                            words.push(Counter { word: gated, slot: None, tier: 3 });
                        }
                    }
                }
            }
        }
        // Saturating differences: `(param / limits / fixed literal) - counter` first so they are never truncated,
        // then counter - counter.
        let push_sat = |other: T, slot: Option<usize>, tier: u8, w: &Counter, terms: &mut super::Terms, more: &mut Vec<Counter>| {
            let width = terms.width(w.word);
            if w.word != other && terms.width(other) == width {
                let diff = terms.bin("bvsub", other, w.word);
                let lt = terms.cmp("bvult", w.word, other);
                let zero = terms.bv(width, 0);
                let word = terms.ite(lt, diff, zero);
                more.push(Counter { word, slot, tier });
            }
        };
        let mut fixed_limits: Vec<T> = numbers.iter().filter(|(_, n)| *n > 0).map(|(w, n)| self.terms.bv(*w, *n)).collect();
        for &pt in &system.pinned {
            if self.terms.width(pt) == 64 && self.terms.as_bv(pt).is_some_and(|n| n > 0) && !fixed_limits.contains(&pt) {
                fixed_limits.push(pt);
            }
        }
        for q in &system.witnesses.quotas {
            let shape = &system.world.procs[q.set];
            let (Some(lo), Some(hi)) = (self.terms.as_bv(shape.lo), self.terms.as_bv(shape.hi)) else {
                continue;
            };
            let Some(size) = hi.checked_sub(lo).filter(|&s| s > 0) else {
                continue;
            };
            let bound = if q.bound.len() == 1 && q.bound[0].is_ident() {
                match system.world.constants.get(&q.bound[0].text) {
                    Some(super::super::eval::Val::Int { t, .. }) => self.terms.as_bv(*t),
                    _ => None,
                }
            } else if q.bound.len() == 1 {
                super::super::syntax::number(&q.bound[0].text).and_then(|(n, _)| u64::try_from(n).ok())
            } else {
                None
            };
            if let Some(total) = bound.filter(|&b| b > 0).and_then(|b| size.checked_mul(b)) {
                let tv = self.terms.bv(64, total);
                if !fixed_limits.contains(&tv) {
                    fixed_limits.push(tv);
                }
            }
        }
        let line_word_terms: HashSet<T> = system
            .witnesses
            .lines
            .iter()
            .flat_map(|(up, down)| [up.as_str(), down.as_str()])
            .filter_map(|name| state.globals.get(name).map(|(t, _)| *t))
            .collect();
        let has_mail = !system.world.mail.families.is_empty();
        for &other in &limit_words {
            if has_mail && self.terms.as_bv(other) == Some(u64::MAX) {
                continue;
            }
            for w in &base_words {
                if !limit_words.contains(&w.word) && !mail_totals.contains(&w.word) {
                    let non_sym_stepped = w.slot.is_some_and(|k| {
                        !system.world.procs[system.state.slots[k].set].symbolic && stepped_locals.contains(&w.word)
                    });
                    let (slot, tier) = if w.slot.is_none() || non_sym_stepped { (None, 0) } else { (w.slot, 3) };
                    push_sat(other, slot, tier, w, &mut self.terms, &mut more);
                }
            }
        }
        for &other in &fixed_limits {
            if has_mail && self.terms.as_bv(other) == Some(u64::MAX) {
                continue;
            }
            for w in &base_words {
                if !limit_words.contains(&w.word) && !mail_totals.contains(&w.word) {
                    let non_sym_stepped = w.slot.is_some_and(|k| {
                        !system.world.procs[system.state.slots[k].set].symbolic && stepped_locals.contains(&w.word)
                    });
                    let (slot, tier) = if (w.slot.is_none() && line_word_terms.contains(&w.word)) || non_sym_stepped {
                        (None, 0)
                    } else {
                        (w.slot, 3)
                    };
                    push_sat(other, slot, tier, w, &mut self.terms, &mut more);
                }
            }
        }
        for b in 0..base_words.len() {
            if limit_words.contains(&base_words[b].word) {
                continue;
            }
            let (other, oslot) = (base_words[b].word, base_words[b].slot);
            if has_mail && self.terms.as_bv(other) == Some(u64::MAX) {
                continue;
            }
            for (a, word_a) in base_words.iter().enumerate() {
                if a != b
                    && !mail_totals.contains(&word_a.word)
                    && (word_a.slot.is_none() || oslot.is_none() || word_a.slot == oslot)
                {
                    let slot = word_a.slot.or(oslot);
                    let tier = if slot.is_none() {
                        if line_word_terms.contains(&other) { 1 } else { 2 }
                    } else {
                        3
                    };
                    push_sat(other, slot, tier, word_a, &mut self.terms, &mut more);
                }
            }
        }
        words.append(&mut more);
        let mut best_tier: HashMap<(T, Option<usize>), u8> = HashMap::new();
        for c in &words {
            best_tier.entry((c.word, c.slot)).and_modify(|t| *t = (*t).min(c.tier)).or_insert(c.tier);
        }
        let mut seen_c: HashSet<(T, Option<usize>)> = HashSet::new();
        words.sort_by_key(|c| c.tier);
        words.retain(|c| best_tier[&(c.word, c.slot)] == c.tier && seen_c.insert((c.word, c.slot)));
        words.truncate(COUNTERS);
        let takes_names: BTreeSet<&str> = system.witnesses.takes.iter().map(|(_, _, x)| x.as_str()).collect();
        let line_names: BTreeSet<&str> = system.witnesses.lines.iter().flat_map(|(a, b)| [a.as_str(), b.as_str()]).collect();
        let priority_shared: Vec<(T, Shape)> = state
            .globals
            .iter()
            .filter(|(n, _)| line_names.contains(n.as_str()))
            .map(|(_, l)| *l)
            .collect();
        for group in &mut groups {
            if let Some(q) = quiescent_atom {
                let qatom = vec![q; group.slots.len()];
                if !group.atoms.contains(&qatom) {
                    group.atoms.push(qatom);
                }
            }
            // Priority 0b: `line_names` global-indexed `read_arrays` cells (e.g., `sequence[dequeue_pos & 1] == dequeue_pos + 1`).
            let one64 = self.terms.bv(64, 1);
            for line_name in &line_names {
                let Some(&(g_t, Shape::Int(64, false))) = state.globals.get(*line_name) else {
                    continue;
                };
                for (path, row) in &state.arrays {
                    let Some(arr_name) = path.strip_suffix("[]") else { continue };
                    if !read_arrays.contains(arr_name) || hidden(system, arr_name) || system.world.weak.iter().any(|w| w == arr_name) {
                        continue;
                    }
                    if !matches!(row.shape, Shape::Bool | Shape::Int(64, false)) {
                        continue;
                    }
                    let cell = match &row.cells {
                        super::super::facts::Cells::Parts(parts) if !parts.is_empty() && parts.len() <= 8 => {
                            let len = parts.len() as u64;
                            let idx = if len.is_power_of_two() {
                                let mask = self.terms.bv(64, len - 1);
                                self.terms.bin("bvand", g_t, mask)
                            } else {
                                let m = self.terms.bv(64, len);
                                self.terms.bin("bvurem", g_t, m)
                            };
                            let mut val = *parts.last().unwrap();
                            for (pos, part) in parts.iter().enumerate().rev().skip(1) {
                                let pos_bv = self.terms.bv(64, pos as u64);
                                let hit = self.terms.eq(idx, pos_bv);
                                val = self.terms.ite(hit, *part, val);
                            }
                            val
                        }
                        super::super::facts::Cells::Words { words, len } if self.terms.width(*len) == 64 => {
                            let idx = match self.terms.as_bv(*len).filter(|&v| v > 0 && v.is_power_of_two()) {
                                Some(v) => {
                                    let mask = self.terms.bv(64, v - 1);
                                    self.terms.bin("bvand", g_t, mask)
                                }
                                None => self.terms.bin("bvurem", g_t, *len),
                            };
                            self.terms.select(*words, idx)
                        }
                        _ => continue,
                    };
                    match row.shape {
                        Shape::Bool => {
                            let atom = vec![cell; group.slots.len()];
                            if !group.atoms.contains(&atom) {
                                group.atoms.push(atom);
                            }
                        }
                        Shape::Int(64, false) => {
                            let eq_g = vec![self.terms.eq(cell, g_t); group.slots.len()];
                            if !group.atoms.contains(&eq_g) {
                                group.atoms.push(eq_g);
                            }
                            let gp1 = self.terms.bin("bvadd", g_t, one64);
                            let eq_gp1 = vec![self.terms.eq(cell, gp1); group.slots.len()];
                            if !group.atoms.contains(&eq_gp1) {
                                group.atoms.push(eq_gp1);
                            }
                        }
                        _ => {}
                    }
                }
            }
            group.priority = group.atoms.len();
            // Priority 0: transition `t.when` guards and `next.slots[slot].pc` `ite` branch conditions.
            let slot0 = group.slots[0];
            let t0s: Vec<usize> = system
                .transitions
                .iter()
                .enumerate()
                .filter(|(_, t)| t.slot == slot0)
                .map(|(i, _)| i)
                .collect();
            for ti in t0s {
                let t0 = &system.transitions[ti];
                let mut matched: Vec<&Transition> = Vec::with_capacity(group.slots.len());
                if group.slots.len() == 1 {
                    matched.push(t0);
                } else {
                    let mut ok = true;
                    for &k in &group.slots {
                        let mut found = system.transitions.iter().filter(|tk| tk.slot == k && tk.from == t0.from && tk.when.len() == t0.when.len());
                        match (found.next(), found.next()) {
                            (Some(tk), None) => matched.push(tk),
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        continue;
                    }
                }
                for gi in 0..t0.when.len() {
                    if t0.room.contains(&t0.when[gi]) || matched.iter().any(|tk| tk.room.contains(&tk.when[gi])) {
                        continue;
                    }
                    let mut candidates: Vec<Vec<T>> = vec![matched.iter().map(|tk| tk.when[gi]).collect()];
                    let split: Option<Vec<&[T]>> = matched
                        .iter()
                        .map(|tk| match self.terms.applied(tk.when[gi]) {
                            Some(("and", parts)) => Some(parts),
                            _ => None,
                        })
                        .collect();
                    if let Some(parts_list) = split {
                        if let Some(first_len) = parts_list.first().map(|p| p.len()) {
                            if parts_list.iter().all(|p| p.len() == first_len) {
                                for ci in 0..first_len {
                                    candidates.push(parts_list.iter().map(|p| p[ci]).collect());
                                }
                            }
                        }
                    }
                    for guards in candidates {
                        let ok = group.slots.iter().zip(&guards).all(|(&slot_idx, &g)| {
                            self.terms.sort(g) == Sort::Scalar(Scalar::Bool)
                                && self.terms.as_bool(g).is_none()
                                && !self.terms.free(g).iter().any(|&v| {
                                    v == system.state.slots[slot_idx].pc
                                        || self.terms.name_of(v).is_some_and(|n| n.starts_with("__"))
                                })
                        });
                        if ok && !group.atoms.contains(&guards) {
                            group.atoms.push(guards);
                        }
                    }
                }
                // Also extract `ite` branch conditions from `next.slots[slot].pc` (up to depth 6).
                fn collect_ite_conds(terms: &super::Terms, t: T, depth: usize, out: &mut Vec<T>) {
                    if depth == 0 {
                        return;
                    }
                    if let Some(("ite", [cond, yes, no])) = terms.applied(t) {
                        out.push(*cond);
                        collect_ite_conds(terms, *yes, depth - 1, out);
                        collect_ite_conds(terms, *no, depth - 1, out);
                    }
                }
                let mut pc_conds: Vec<Vec<T>> = vec![Vec::new(); matched.len()];
                for (mi, tk) in matched.iter().enumerate() {
                    collect_ite_conds(&self.terms, tk.next.slots[tk.slot].pc, 6, &mut pc_conds[mi]);
                }
                if let Some(first_len) = pc_conds.first().map(Vec::len) {
                    if pc_conds.iter().all(|c| c.len() == first_len) {
                        for ci in 0..first_len {
                            let cond_vec: Vec<T> = pc_conds.iter().map(|c| c[ci]).collect();
                            let mut candidates: Vec<Vec<T>> = vec![cond_vec];
                            let split: Option<Vec<&[T]>> = pc_conds
                                .iter()
                                .map(|c| match self.terms.applied(c[ci]) {
                                    Some(("and", parts)) => Some(parts),
                                    _ => None,
                                })
                                .collect();
                            if let Some(parts_list) = split {
                                if let Some(plen) = parts_list.first().map(|p| p.len()) {
                                    if parts_list.iter().all(|p| p.len() == plen) {
                                        for pi in 0..plen {
                                            candidates.push(parts_list.iter().map(|p| p[pi]).collect());
                                        }
                                    }
                                }
                            }
                            for guards in candidates {
                                let ok = group.slots.iter().zip(&guards).all(|(&slot_idx, &g)| {
                                    self.terms.sort(g) == Sort::Scalar(Scalar::Bool)
                                        && self.terms.as_bool(g).is_none()
                                        && !self.terms.free(g).iter().any(|&v| {
                                            v == system.state.slots[slot_idx].pc
                                                || self.terms.name_of(v).is_some_and(|n| n.starts_with("__"))
                                        })
                                });
                                if ok && !group.atoms.contains(&guards) {
                                    group.atoms.push(guards);
                                }
                            }
                        }
                    }
                }
            }
            // Priority 1: own booleans, shared booleans, single-slot booleans from other groups.
            for (a, (_, shape)) in own[group.slots[0]].iter().enumerate() {
                if *shape == Shape::Bool {
                    group.atoms.push(group.slots.iter().map(|k| own[*k][a].0).collect());
                }
            }
            for (w, shape) in &shared {
                if *shape == Shape::Bool {
                    group.atoms.push(vec![*w; group.slots.len()]);
                }
            }
            for &other in &single {
                if group.slots.contains(&other) {
                    continue;
                }
                for (name, (w, shape)) in &state.slots[other].locals {
                    if !name.starts_with("__") && !name.contains(".unwrap") && *shape == Shape::Bool {
                        group.atoms.push(vec![*w; group.slots.len()]);
                    }
                }
            }
            // Priority 1b: `takes` locals vs `lines` globals before `t.when` guards so they stay in `PAIRED`.
            for (name, l) in &state.slots[group.slots[0]].locals {
                if !takes_names.contains(name.as_str()) {
                    continue;
                }
                let Shape::Int(width, false) = l.1 else { continue };
                for (sw, sshape) in &priority_shared {
                    if *sshape == Shape::Int(width, false) {
                        let pairs: Vec<(T, T)> = group
                            .slots
                            .iter()
                            .filter_map(|k| Some((state.slots[*k].locals.get(name)?.0, *sw)))
                            .collect();
                        if pairs.len() == group.slots.len() {
                            group.atoms.push(pairs.iter().map(|(x, y)| self.terms.eq(*x, *y)).collect());
                            group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *x, *y)).collect());
                            group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *y, *x)).collect());
                        }
                    }
                }
            }
            // Priority 1c: slot index `u64` locals vs `read_arrays` `u64` cells (e.g., `pos == seq[pos % CAP]`, `pos + 1 == seq[pos % CAP]`).
            for (name, l) in &state.slots[group.slots[0]].locals {
                if name.starts_with("__") || name.contains(".unwrap") || l.1 != Shape::Int(64, false) || !own_index_names[group.slots[0]].contains(name) {
                    continue;
                }
                let cell_count = own_read_cells[group.slots[0]].len();
                if group.slots.iter().any(|&k| own_read_cells[k].len() != cell_count) {
                    continue;
                }
                #[allow(clippy::needless_range_loop)]
                for ci in 0..cell_count {
                    let pairs: Vec<(T, T)> = group
                        .slots
                        .iter()
                        .filter_map(|&k| Some((state.slots[k].locals.get(name)?.0, own_read_cells[k][ci])))
                        .collect();
                    if pairs.len() == group.slots.len() {
                        group.atoms.push(pairs.iter().map(|(x, y)| self.terms.eq(*x, *y)).collect());
                        group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *x, *y)).collect());
                        group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *y, *x)).collect());
                        let one = self.terms.bv(64, 1);
                        group.atoms.push(
                            pairs
                                .iter()
                                .map(|(x, y)| {
                                    let xp1 = self.terms.bin("bvadd", *x, one);
                                    self.terms.eq(xp1, *y)
                                })
                                .collect(),
                        );
                    }
                }
            }
            // Priority 2: mailbox waiting flags, boolean-field waiting flags, behind flags.
            for (family, _) in system.world.mail.families.iter().enumerate().filter(|(_, f)| f.to == group.set) {
                let total = system
                    .world
                    .mail
                    .tracked
                    .iter()
                    .position(|t| (t.family, t.seen, t.keep.as_slice()) == (family, super::super::mail::Seen::Waiting, &[0]));
                if let Some(total) = total {
                    let zero = self.terms.bv(64, 0);
                    let has: Vec<T> = group
                        .slots
                        .iter()
                        .map(|k| {
                            let me = system.state.slots[*k].index;
                            let count = system.world.mail.read(&system.world, &mut self.terms, &system.state, total, &[me]);
                            let empty = self.terms.eq(count, zero);
                            self.terms.not(empty)
                        })
                        .collect();
                    group.atoms.push(has);
                }
            }
            for b in &msg_flag_bools {
                group.atoms.push(vec![*b; group.slots.len()]);
            }
            for b in &behind_bools {
                group.atoms.push(vec![*b; group.slots.len()]);
            }
            // Priority 3: `own` vs `shared`.
            for a in 0..own[group.slots[0]].len() {
                let (_, shape) = own[group.slots[0]][a];
                if shape == Shape::Bool {
                    continue;
                }
                let of = |k: usize| own[k][a].0;
                let outside = shared.iter().copied().chain(single.iter().filter(|k| !group.slots.contains(k)).flat_map(|k| own[*k].iter().copied()));
                for other in outside.filter(|o| matches!((o.1, shape), (Shape::Int(w, _), Shape::Int(v, false)) if w == v)) {
                    let pairs: Vec<(T, T)> = group.slots.iter().map(|k| (of(*k), other.0)).collect();
                    group.atoms.push(pairs.iter().map(|(x, y)| self.terms.eq(*x, *y)).collect());
                    group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *x, *y)).collect());
                    group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *y, *x)).collect());
                }
            }
            // Priority 4: shared vs shared comparisons (e.g., `next_block < blocks_written`, `dequeue_pos == enqueue_pos`).
            for (i, (a, sa)) in shared.iter().enumerate() {
                let Shape::Int(w, false) = *sa else { continue };
                for (b, sb) in shared.iter().skip(i + 1) {
                    if *sb == Shape::Int(w, false) {
                        group.atoms.push(vec![self.terms.eq(*a, *b); group.slots.len()]);
                        group.atoms.push(vec![self.terms.cmp("bvult", *a, *b); group.slots.len()]);
                        group.atoms.push(vec![self.terms.cmp("bvult", *b, *a); group.slots.len()]);
                    }
                }
            }
            // Priority 5: own == literals, own vs own, shared == literals.
            for (a, (_, shape)) in own[group.slots[0]].iter().enumerate() {
                if let Shape::Int(width, false) = *shape {
                    let of = |k: usize| own[k][a].0;
                    for (w, n) in numbers.iter().filter(|(w, _)| *w == width) {
                        let n = self.terms.bv(*w, *n);
                        group.atoms.push(group.slots.iter().map(|k| self.terms.eq(of(*k), n)).collect());
                    }
                }
            }
            for a in 0..own[group.slots[0]].len() {
                let (_, shape) = own[group.slots[0]][a];
                if shape == Shape::Bool {
                    continue;
                }
                let of = |k: usize| own[k][a].0;
                #[allow(clippy::needless_range_loop)]
                for b in (a + 1)..own[group.slots[0]].len() {
                    if matches!((own[group.slots[0]][b].1, shape), (Shape::Int(w, _), Shape::Int(v, false)) if w == v) {
                        let pairs: Vec<(T, T)> = group.slots.iter().map(|k| (of(*k), own[*k][b].0)).collect();
                        group.atoms.push(pairs.iter().map(|(x, y)| self.terms.eq(*x, *y)).collect());
                        group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *x, *y)).collect());
                        group.atoms.push(pairs.iter().map(|(x, y)| self.terms.cmp("bvult", *y, *x)).collect());
                    }
                }
            }
            for (w, shape) in &shared {
                if let Shape::Int(width, _) = shape {
                    for (_, n) in numbers.iter().filter(|(w, _)| w == width) {
                        let n = self.terms.bv(*width, *n);
                        let same = self.terms.eq(*w, n);
                        group.atoms.push(vec![same; group.slots.len()]);
                    }
                }
            }
        }
        (groups, words)
    }

    /// What one process has to itself: its locals, its index, and the cells of shared arrays (both
    /// symbolic `Cells::Words` and fixed `Cells::Parts`) indexed by its locals or modular expressions.
    /// Also returns the `Int(64, false)` cell expressions from `read_arrays` and index local names for Priority 1c atoms.
    fn own(&mut self, state: &View, k: usize, steps: &[T], read_arrays: &BTreeSet<String>) -> (Vec<(T, Shape)>, Vec<T>, BTreeSet<String>) {
        let index = self.system.state.slots[k].index;
        let locals = state.slots[k].locals.iter().filter(|(n, l)| {
            !n.starts_with("__") && (!n.contains(".unwrap") || l.1 == Shape::Bool) && l.0 != index
        });
        let mut out: Vec<(T, Shape)> = locals.map(|(_, l)| *l).collect();
        let mut read_cells: Vec<T> = Vec::new();
        let named = self.system.world.procs[self.system.state.slots[k].set].domain.is_some();
        let mut at: Vec<T> = out.iter().filter(|(_, s)| *s == Shape::Int(64, false)).map(|(t, _)| *t).collect();
        if named {
            out.push((index, Shape::Int(64, false)));
            at.insert(0, index);
        }
        let set = self.system.state.slots[k].set;
        let system = self.system;
        let mut index_names: BTreeSet<String> = BTreeSet::new();
        let mut direct_index_names: BTreeSet<String> = BTreeSet::new();
        for loc in &system.locations[set] {
            if let Some(op) = loc.accesses() {
                if let Some(place) = op.place() {
                    if let Some(toks) = &place.index {
                        let single_ident = toks.len() == 1 && toks[0].is_ident();
                        for tok in toks {
                            if tok.is_ident()
                                && matches!(state.slots[k].locals.get(&tok.text), Some((_, Shape::Int(64, false))))
                            {
                                index_names.insert(tok.text.clone());
                                if single_ident {
                                    direct_index_names.insert(tok.text.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut has_takes = false;
        for (tset, _, x) in &system.witnesses.takes {
            if *tset == set {
                has_takes = true;
                if matches!(state.slots[k].locals.get(x), Some((_, Shape::Int(64, false)))) {
                    index_names.insert(x.clone());
                }
            }
        }
        if !has_takes {
            for sname in &system.stepped[set] {
                if matches!(state.slots[k].locals.get(sname), Some((_, Shape::Int(64, false)))) {
                    index_names.insert(sname.clone());
                }
            }
        }
        let idx_at: Vec<T> = index_names
            .iter()
            .filter_map(|n| state.slots[k].locals.get(n).map(|(t, _)| *t))
            .collect();
        let direct_idx_terms: HashSet<T> = direct_index_names
            .iter()
            .filter_map(|n| state.slots[k].locals.get(n).map(|(t, _)| *t))
            .collect();
        let use_at: &[T] = if idx_at.is_empty() { &at } else { &idx_at };
        let mut moduli: BTreeSet<T> = BTreeSet::new();
        for (pname, pt, _) in &system.params {
            if pname != super::super::response::ME && self.terms.width(*pt) == 64 {
                moduli.insert(*pt);
            }
        }
        for row in state.arrays.values() {
            match &row.cells {
                super::super::facts::Cells::Parts(parts) if !parts.is_empty() => {
                    moduli.insert(self.terms.bv(64, parts.len() as u64));
                }
                super::super::facts::Cells::Words { len, .. } if self.terms.width(*len) == 64 => {
                    moduli.insert(*len);
                }
                _ => {}
            }
        }
        let _ = steps;
        let extra_bases: Vec<T> = state
            .globals
            .iter()
            .filter(|(n, (_, s))| !hidden(system, n) && !n.starts_with("__") && *s == Shape::Int(64, false))
            .map(|(_, (t, _))| *t)
            .collect();
        for (path, row) in &state.arrays {
            let Some(name) = path.strip_suffix("[]") else { continue };
            if hidden(system, name) || name.starts_with("__") {
                continue;
            }
            let is_read = read_arrays.contains(name);
            if row.shape != Shape::Bool && !is_read {
                continue;
            }
            let own_mod = match &row.cells {
                super::super::facts::Cells::Parts(parts) if !parts.is_empty() => Some(self.terms.bv(64, parts.len() as u64)),
                super::super::facts::Cells::Words { len, .. } if self.terms.width(*len) == 64 => Some(*len),
                _ => None,
            };
            let mut idx_exprs: Vec<T> = Vec::new();
            if let Some(m) = own_mod {
                let pow2_mask = self.terms.as_bv(m).filter(|&v| v > 0 && v.is_power_of_two()).map(|v| v - 1);
                for &x in use_at.iter().take(8) {
                    let r = match pow2_mask {
                        Some(mask) => {
                            let mt = self.terms.bv(64, mask);
                            self.terms.bin("bvand", x, mt)
                        }
                        None => self.terms.bin("bvurem", x, m),
                    };
                    if !idx_exprs.contains(&r) {
                        idx_exprs.push(r);
                    }
                }
            }
            for &x in use_at {
                if (own_mod.is_none() || direct_idx_terms.contains(&x)) && !idx_exprs.contains(&x) {
                    idx_exprs.push(x);
                }
            }
            if idx_at.is_empty() {
                for &m in moduli.iter().take(4) {
                    for &x in extra_bases.iter().take(8) {
                        let r = self.terms.bin("bvurem", x, m);
                        if !idx_exprs.contains(&r) {
                            idx_exprs.push(r);
                        }
                    }
                }
            }
            match &row.cells {
                super::super::facts::Cells::Words { words, .. } => {
                    for &idx in &idx_exprs {
                        let cell = self.terms.select(*words, idx);
                        out.push((cell, row.shape));
                        if is_read && row.shape == Shape::Int(64, false) {
                            read_cells.push(cell);
                        }
                    }
                }
                super::super::facts::Cells::Parts(parts) if !parts.is_empty() && parts.len() <= 8 => {
                    for &idx in &idx_exprs {
                        let mut val = *parts.last().unwrap();
                        for (pos, part) in parts.iter().enumerate().rev().skip(1) {
                            let pos_bv = self.terms.bv(64, pos as u64);
                            let hit = self.terms.eq(idx, pos_bv);
                            val = self.terms.ite(hit, *part, val);
                        }
                        out.push((val, row.shape));
                        if is_read && row.shape == Shape::Int(64, false) {
                            read_cells.push(val);
                        }
                    }
                }
                _ => {}
            }
        }
        (out, read_cells, index_names)
    }

    /// Extracts clean-token / clean-message phase predicates from `forall ... in waiting` lemmas
    /// over non-symbolic process sets.
    fn clean_specs(&self) -> Vec<CleanSpec> {
        let mut out = Vec::new();
        if self.system.world.procs.iter().any(|p| p.symbolic) {
            return out;
        }
        let split_top_or = |toks: &[crate::lexer::Token]| -> Vec<Vec<crate::lexer::Token>> {
            let mut parts = Vec::new();
            let (mut depth, mut start) = (0i32, 0usize);
            for (i, t) in toks.iter().enumerate() {
                match t.text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    "||" if depth == 0 => {
                        parts.push(toks[start..i].to_vec());
                        start = i + 1;
                    }
                    _ => {}
                }
            }
            parts.push(toks[start..].to_vec());
            parts
        };
        let strip_parens = |mut toks: Vec<crate::lexer::Token>| -> Vec<crate::lexer::Token> {
            loop {
                if toks.len() < 2 || !toks[0].is("(") || !toks[toks.len() - 1].is(")") {
                    return toks;
                }
                let mut depth = 0i32;
                let mut wraps = true;
                for (i, t) in toks.iter().enumerate() {
                    if t.is("(") { depth += 1; } else if t.is(")") { depth -= 1; }
                    if depth == 0 && i + 1 < toks.len() { wraps = false; break; }
                }
                if wraps {
                    toks = toks[1..toks.len() - 1].to_vec();
                } else {
                    return toks;
                }
            }
        };
        let extract_clean_body = |body: &[crate::lexer::Token]| -> Option<(String, Vec<crate::ast::Tokens>)> {
            let disj = split_top_or(body);
            if disj.len() < 2 {
                return None;
            }
            let first = strip_parens(disj[0].clone());
            if first.len() != 1 || !first[0].is_ident() {
                return None;
            }
            let stain = first[0].text.clone();
            let last = strip_parens(disj.last()?.clone());
            // Split top-level `&&` inside the final disjunct and keep the last conjunct (the sum check).
            let mut depth = 0i32;
            let mut last_and = None;
            for (i, t) in last.iter().enumerate() {
                match t.text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    "&&" if depth == 0 => last_and = Some(i),
                    _ => {}
                }
            }
            let tail_eq = match last_and {
                Some(i) => last[i + 1..].to_vec(),
                None => last.clone(),
            };
            if !tail_eq.iter().any(|t| t.is("==")) {
                return None;
            }
            let below_any = (disj.len() >= 3)
                .then(|| strip_parens(disj[1].clone()))
                .filter(|toks| toks.iter().any(|t| t.is("..=")) && toks.windows(2).any(|w| w[0].is(".") && w[1].is("any")));
            let mut bodies = Vec::new();
            if let Some(below) = below_any {
                let comp_range = last.windows(2).position(|w| w[0].is(".") && (w[1].is("all") || w[1].is("map"))).and_then(|dot_pos| {
                    let close_pos = dot_pos.checked_sub(1)?;
                    if !last[close_pos].is(")") {
                        return None;
                    }
                    let mut d = 0i32;
                    for j in (0..=close_pos).rev() {
                        if last[j].is(")") {
                            d += 1;
                        } else if last[j].is("(") {
                            d -= 1;
                            if d == 0 {
                                return Some(last[j + 1..close_pos].to_vec());
                            }
                        }
                    }
                    None
                });
                if let (Some(comp), Some(any_dot)) = (comp_range, below.windows(2).position(|w| w[0].is(".") && w[1].is("any"))) {
                    if let Some(close_pos) = any_dot.checked_sub(1).filter(|&p| below[p].is(")")) {
                        let mut d = 0i32;
                        let mut open_pos = None;
                        for j in (0..=close_pos).rev() {
                            if below[j].is(")") {
                                d += 1;
                            } else if below[j].is("(") {
                                d -= 1;
                                if d == 0 {
                                    open_pos = Some(j);
                                    break;
                                }
                            }
                        }
                        if let Some(open) = open_pos {
                            let mut above_any = below[..=open].to_vec();
                            above_any.extend(comp);
                            above_any.extend_from_slice(&below[close_pos..]);
                            if let Ok(toks) = crate::lexer::lex(&format!("!({})", crate::lexer::render(&above_any))) {
                                bodies.push(toks);
                            }
                        }
                    }
                }
                let mut neg_mids: Vec<String> = Vec::new();
                for mid in &disj[1..disj.len() - 1] {
                    let m = strip_parens(mid.clone());
                    neg_mids.push(format!("!({})", crate::lexer::render(&m)));
                }
                let clean_text = if neg_mids.is_empty() {
                    format!("!{stain} && ({})", crate::lexer::render(&tail_eq))
                } else {
                    format!("!{stain} && {} && ({})", neg_mids.join(" && "), crate::lexer::render(&tail_eq))
                };
                bodies.push(crate::lexer::lex(&clean_text).ok()?);
            } else {
                let mut neg_mids: Vec<String> = Vec::new();
                for mid in &disj[1..disj.len() - 1] {
                    let m = strip_parens(mid.clone());
                    neg_mids.push(format!("!({})", crate::lexer::render(&m)));
                }
                let clean_text = if neg_mids.is_empty() {
                    format!("!{stain} && ({})", crate::lexer::render(&tail_eq))
                } else {
                    format!("!{stain} && {} && ({})", neg_mids.join(" && "), crate::lexer::render(&tail_eq))
                };
                bodies.push(crate::lexer::lex(&clean_text).ok()?);
            }
            Some((stain, bodies))
        };
        for sent in self.goals.iter().filter(|g| g.lemma) {
            let expr = sent.expr;
            let line = expr.first().map_or(1, |t| t.line);
            if expr.len() < 4 || !expr[0].is(crate::messages::MACRO) || !expr[1].is("!") || !expr[2].is("(") {
                continue;
            }
            let Some(close) = crate::sugar::matching_close(expr, 2) else { continue };
            let Some(asked) = crate::messages::Asked::read(&expr[3..close], line) else { continue };
            if asked.how != crate::messages::How::Forall || asked.seen != crate::messages::Seen::Waiting {
                continue;
            }
            let Some((stain, sent_clean_bodies)) = extract_clean_body(&asked.body) else {
                continue;
            };
            let (mut depth, mut semis, mut semi4) = (0i32, 0usize, None);
            for (i, t) in expr[3..close].iter().enumerate() {
                match t.text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    ";" if depth == 0 => {
                        semis += 1;
                        if semis == 4 {
                            semi4 = Some(3 + i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let Some(semi4) = semi4 else { continue };
            for held in self.goals.iter().filter(|g| g.lemma) {
                let hexpr = held.expr;
                if hexpr.iter().any(|t| t.is(crate::messages::MACRO)) {
                    continue;
                }
                let Some(arm_idx) = hexpr.windows(2).position(|w| w[0].is("=>") && w[1].is(&stain)) else { continue };
                let mut hdepth = 0i32;
                let Some(comma_idx) = hexpr[arm_idx + 1..].iter().position(|t| {
                    match t.text.as_str() {
                        "(" | "[" | "{" => { hdepth += 1; false }
                        ")" | "]" | "}" => { hdepth -= 1; false }
                        "," => hdepth == 0,
                        _ => false,
                    }
                }).map(|i| arm_idx + 1 + i) else { continue };
                let hbody = &hexpr[arm_idx + 1..comma_idx];
                let Some((hstain, held_clean_bodies)) = extract_clean_body(hbody) else {
                    continue;
                };
                if hstain != stain || held_clean_bodies.len() != sent_clean_bodies.len() {
                    continue;
                }
                for (clean_sent_body, clean_held_body) in sent_clean_bodies.iter().zip(held_clean_bodies) {
                    let mut sent_clean = expr[..=semi4].to_vec();
                    for mut t in clean_sent_body.clone() {
                        t.line = line;
                        sent_clean.push(t);
                    }
                    sent_clean.extend_from_slice(&expr[close..]);
                    let mut held_clean = hexpr[..arm_idx + 1].to_vec();
                    for mut t in clean_held_body {
                        t.line = line;
                        held_clean.push(t);
                    }
                    held_clean.extend_from_slice(&hexpr[comma_idx..]);
                    out.push(CleanSpec { held: held_clean, sent: sent_clean });
                }
                break;
            }
        }
        out
    }

    /// Each process that may help by receiving, with who sends to it and what. Both are one process each.
    fn channels(&self) -> Vec<(usize, usize, usize)> {
        let system = self.system;
        let mut ch = Vec::new();
        for (r, rs) in system.state.slots.iter().enumerate() {
            if system.world.procs[rs.set].symbolic || !system.fair[rs.set] || system.idle[rs.set] {
                continue;
            }
            for (f, fam) in system.world.mail.families.iter().enumerate() {
                if !fam.signed || fam.to != rs.set {
                    continue;
                }
                let has_trk = system
                    .world
                    .mail
                    .tracked
                    .iter()
                    .any(|t| (t.family, t.seen, t.keep.as_slice()) == (f, super::super::mail::Seen::Waiting, &[0, 1, 2]));
                if !has_trk {
                    continue;
                }
                for (s, ss) in system.state.slots.iter().enumerate() {
                    if !system.world.procs[ss.set].symbolic && fam.senders.contains(&ss.set) {
                        ch.push((r, s, f));
                    }
                }
            }
        }
        ch
    }

    /// Every state of small instances in which an answer is due.
    fn sample(&mut self, groups: &mut [Group], able: &[T], words: &[Counter], cleans: &[CleanSpec]) -> Result<Option<Sample>, Halt> {
        let system = self.system;
        let now = view(&self.terms, &system.state);
        let Some(due) = now.globals.get(LATE).map(|l| l.0) else { return Ok(None) };
        let every = || system.transitions.iter().chain(&system.mirrored);
        type CleanEval = (T, T, usize, Vec<T>);
        let terms_snapshot_cleans: Vec<Option<CleanEval>> = cleans
            .iter()
            .map(|spec| {
                let hline = spec.held.first().map_or(1, |t| t.line);
                let sline = spec.sent.first().map_or(1, |t| t.line);
                let mut eh = super::super::eval::Eval::new(&system.world, &mut self.terms, system.state.clone());
                let hv = eh.predicate(&spec.held, hline).ok()?;
                let ht = eh.truth(hv, hline).ok()?;
                let mut es = super::super::eval::Eval::new(&system.world, &mut self.terms, system.state.clone());
                let sv = es.predicate(&spec.sent, sline).ok()?;
                let st = es.truth(sv, sline).ok()?;
                if es.msg_keys.len() != 1 {
                    return None;
                }
                let (fam, key) = es.msg_keys.pop()?;
                Some((ht, st, fam, key))
            })
            .collect();
        let channels = self.channels();
        let channel_maps: Vec<(T, T, u64, T)> = channels
            .iter()
            .filter_map(|&(r, s, f)| {
                let trk = system
                    .world
                    .mail
                    .tracked
                    .iter()
                    .position(|t| (t.family, t.seen, t.keep.as_slice()) == (f, super::super::mail::Seen::Waiting, &[0, 1, 2]))?;
                let map = match system.state.globals.get(&system.world.mail.name(&system.world, trk)) {
                    Some(super::super::eval::Val::Map(m)) => *m,
                    _ => return None,
                };
                Some((map, system.state.slots[r].index, system.state.slots[s].set as u64, system.state.slots[s].index))
            })
            .collect();
        let terms = &self.terms;
        let vars = leaves(&now, &now, &system.state);
        let first = leaves(&now, &view(terms, &system.init), &system.init);
        let steps: Vec<(&Transition, Vec<Option<T>>)> = every().map(|s| (s, leaves(&now, &view(terms, &s.next), &s.next))).collect();
        if system.start_drawn {
            return Ok(None);
        }
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut pick = move |sort: Sort| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            match sort {
                Sort::Scalar(Scalar::Bool) => Value::Word(seed & 1),
                Sort::Scalar(Scalar::Int) => Value::Int(i128::from(seed % 4)),
                Sort::Scalar(_) => Value::Word(seed % 4),
                Sort::Array(_) => Value::Words(Arc::default(), 0),
                Sort::Map(_) => Value::Table(Arc::default(), 0),
            }
        };
        let mut out = Sample {
            whole: Vec::new(),
            at: Vec::new(),
            able: Vec::new(),
            edges: Vec::new(),
            words: vec![Vec::new(); words.len()],
            spots: Vec::new(),
            cleans: Vec::new(),
            channels,
            channel_counts: Vec::new(),
            stand: Vec::new(),
        };
        let mut says: Vec<Vec<Vec<Vec<bool>>>> = groups.iter().map(|_| Vec::new()).collect();
        let me = system.world.me.as_ref().map(|m| m.0);
        let mut memo = Memo::new(terms.len());
        let most = STATES;
        #[cfg(test)]
        let most = if super::super::is_blind() { BLIND[terms.len() % BLIND.len()] } else { most };
        // Build small-first parameter schedules before `(given, given + 1)` so bounded instances
        // finish completely without hitting `STATES`.
        let mut param_schedules: Vec<(Vec<(T, u64)>, usize)> = Vec::new();
        let mut seen_sched: HashSet<(Vec<u64>, usize)> = HashSet::new();
        let base_params: Vec<(T, u64)> = {
            let mut v = Vec::new();
            for (name, t, given) in system.params.iter().filter(|(_, t, _)| Some(*t) != me) {
                let Some(val) = given.filter(|val| *val < u64::MAX - 1 || name.is_empty()) else { return Ok(None) };
                v.push((*t, val));
            }
            v
        };
        let mut push_sched = |vals: Vec<(T, u64)>, role: usize| {
            let key: Vec<u64> = vals.iter().map(|(_, v)| *v).collect();
            if seen_sched.insert((key, role)) {
                param_schedules.push((vals, role));
            }
        };
        #[cfg(test)]
        let add_small = !super::super::is_blind();
        #[cfg(not(test))]
        let add_small = true;
        if add_small {
            // Try the smallest constraint-satisfying instances first (stop once we have a complete graph
            // covering at least one 2-iteration schedule so loops show their back-edges).
            let mut small_candidates: Vec<Vec<(T, u64)>> = Vec::new();
            if base_params.len() <= 4 {
                fn cartesian(base: &[(T, u64)], idx: usize, cur: &mut Vec<(T, u64)>, out: &mut Vec<Vec<(T, u64)>>) {
                    if idx == base.len() {
                        out.push(cur.clone());
                        return;
                    }
                    let (t, max_v) = base[idx];
                    for v in [0u64, 1, 2] {
                        if v <= max_v {
                            cur.push((t, v));
                            cartesian(base, idx + 1, cur, out);
                            cur.pop();
                        }
                    }
                }
                let mut cur = Vec::with_capacity(base_params.len());
                cartesian(&base_params, 0, &mut cur, &mut small_candidates);
            } else {
                for target in [0u64, 1, 2] {
                    for i in 0..base_params.len() {
                        if target < base_params[i].1 {
                            let mut lowered = base_params.clone();
                            lowered[i].1 = target;
                            small_candidates.push(lowered);
                        }
                    }
                }
                for target in [0u64, 1, 2] {
                    small_candidates.push(base_params.iter().map(|&(t, v)| (t, v.min(target))).collect());
                }
            }
            small_candidates.sort_by_key(|vals| {
                (vals.iter().map(|(_, v)| *v).sum::<u64>(), vals.iter().map(|(_, v)| *v).max().unwrap_or(0))
            });
            for vals in small_candidates {
                push_sched(vals, 0);
            }
        }
        for (more, role) in [(0, 0), (0, 1), (1, 1), (1, 0), (0, 2), (1, 2)] {
            if role > 0 && me.is_none() {
                continue;
            }
            let bumped: Vec<(T, u64)> = base_params.iter().map(|&(t, v)| (t, v + more)).collect();
            push_sched(bumped, role);
        }
        let need_two = base_params.iter().any(|(_, v)| *v >= 2);
        let mut has_two = !need_two;
        let mut complete_runs = 0usize;
        let mut total_states = 0usize;
        for (vals, role) in param_schedules {
            let sched_has_two = vals.iter().any(|(_, v)| *v >= 2);
            if total_states >= most || (complete_runs >= 2 && has_two && me.is_none()) {
                break;
            }
            let mut fixed = Env::default();
            for (t, v) in vals {
                fixed.insert(t, Value::Word(v));
            }
            let mut missing = false;
            for set in 0..system.world.procs.len() {
                let shape = &system.world.procs[set];
                if !shape.symbolic {
                    continue;
                }
                let (lo, hi) = (terms.word(shape.lo, &mut fixed, &mut pick), terms.word(shape.hi, &mut fixed, &mut pick));
                let mut free: VecDeque<u64> = (lo..hi.min(lo.saturating_add(8))).collect();
                let slots = || system.state.slots.iter().filter(move |s| s.set == set);
                if let Some(slot) = slots().find(|s| Some(s.index) == me) {
                    let Some(mine) = free.remove(role) else {
                        missing = true;
                        break;
                    };
                    fixed.insert(slot.index, Value::Word(mine));
                    fixed.insert(slot.exists, Value::Word(1));
                }
                for (n, slot) in slots().filter(|s| Some(s.index) != me).enumerate() {
                    let index = free.pop_front();
                    fixed.insert(slot.index, Value::Word(index.unwrap_or(hi.wrapping_add(n as u64))));
                    fixed.insert(slot.exists, Value::Word(u64::from(index.is_some())));
                }
            }
            if missing {
                continue;
            }
            if let Some(me) = me {
                fixed.entry(me).or_insert(Value::Word(role as u64));
            }
            memo.clear();
            fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
            system.state.slots.iter().for_each(|s| memo.put(s.pc, Value::Word(0)));
            if system.start_sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut pick) == 1) {
                continue;
            }
            let mut zero = |sort: Sort| match sort {
                Sort::Scalar(Scalar::Int) => Value::Int(0),
                Sort::Scalar(_) => Value::Word(0),
                Sort::Array(_) => Value::Words(Arc::default(), 0),
                Sort::Map(_) => Value::Table(Arc::default(), 0),
            };
            let start: Vec<Option<Value>> = first.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut zero))).collect();
            let show = |state: &[Option<Value>], memo: &mut Memo| {
                memo.clear();
                fixed.iter().for_each(|(t, v)| memo.put(*t, v.clone()));
                vars.iter().zip(state).filter_map(|(var, v)| Some(((*var)?, v.clone()?))).for_each(|(t, v)| memo.put(t, v));
            };
            show(&start, &mut memo);
            if system.shape.iter().any(|t| terms.word(*t, &mut memo, &mut zero) == 0) {
                continue;
            }
            // The number of a state among those of the sample, if an answer is due there.
            let mut seen: HashMap<Vec<Option<Value>>, Option<usize>> = HashMap::new();
            let mut queue = VecDeque::from([start.clone()]);
            let mut keep = |out: &mut Sample, memo: &mut Memo, pick: &mut dyn FnMut(Sort) -> Value, state_vals: &[Option<Value>]| {
                if terms.word(due, memo, pick) == 0 {
                    return None;
                }
                let slot = |s: &super::super::eval::Slot, memo: &mut Memo, pick: &mut dyn FnMut(Sort) -> Value| (terms.word(s.exists, memo, pick) == 1).then(|| terms.word(s.pc, memo, pick));
                out.at.push(system.state.slots.iter().map(|s| slot(s, memo, pick)).collect());
                out.able.push(able.iter().map(|t| terms.word(*t, memo, pick) == 1).collect());
                out.words.iter_mut().zip(words).for_each(|(said, c)| said.push(terms.word(c.word, memo, pick)));
                let mut clean_vals = Vec::with_capacity(terms_snapshot_cleans.len());
                for c in &terms_snapshot_cleans {
                    let dirty = match c {
                        None => 0u64,
                        Some((ht, st, fam, key)) => {
                            let held_ok = terms.word(*ht, memo, pick) == 1;
                            if !held_ok {
                                1
                            } else {
                                let map_t = system.world.mail.map(&system.state, super::super::mail::Seen::Waiting, *fam);
                                let mut all_ok = true;
                                if let Some(Value::Table(rows, _)) = memo.get(map_t) {
                                    let rows = rows.clone();
                                    for (row, &cnt) in &*rows {
                                        if cnt == 0 || row.len() != key.len() {
                                            continue;
                                        }
                                        let mut cm = Memo::new(terms.len());
                                        fixed.iter().for_each(|(t, v)| cm.put(*t, v.clone()));
                                        vars.iter().zip(state_vals).filter_map(|(var, v)| Some(((*var)?, v.clone()?))).for_each(|(t, v)| cm.put(t, v));
                                        for (kt, rv) in key.iter().zip(row) {
                                            cm.put(*kt, Value::Word(*rv));
                                        }
                                        if terms.word(*st, &mut cm, pick) == 0 {
                                            all_ok = false;
                                            break;
                                        }
                                    }
                                }
                                u64::from(!all_ok)
                            }
                        }
                    };
                    clean_vals.push(dirty);
                }
                out.cleans.push(clean_vals);
                let ch_counts: Vec<u64> = channel_maps
                    .iter()
                    .map(|&(map_t, r_idx, s_set, s_idx)| {
                        let r_v = terms.word(r_idx, memo, pick);
                        let s_v = terms.word(s_idx, memo, pick);
                        match memo.get(map_t) {
                            Some(Value::Table(rows, default)) => rows.get(&vec![r_v, s_set, s_v]).copied().unwrap_or(default),
                            _ => 0,
                        }
                    })
                    .collect();
                out.channel_counts.push(ch_counts);
                out.whole.push(false);
                for (says, group) in says.iter_mut().zip(groups.iter()) {
                    says.push((0..group.slots.len()).map(|k| group.atoms.iter().map(|a| terms.word(a[k], memo, pick) == 1).collect()).collect());
                }
                Some(out.at.len() - 1)
            };
            let n = keep(&mut out, &mut memo, &mut pick, &start);
            seen.insert(start.clone(), n);
            let sched_start_states = out.at.len();
            let mut hit_cap = false;
            let mut node_states: HashMap<usize, Vec<Option<Value>>> = HashMap::new();
            if let Some(idx) = n {
                node_states.insert(idx, start.clone());
            }
            type KeepFn<'a> = dyn FnMut(&mut Sample, &mut Memo, &mut dyn FnMut(Sort) -> Value, &[Option<Value>]) -> Option<usize> + 'a;
            let expand_step = |state: &[Option<Value>],
                               from: Option<usize>,
                               record_edges: bool,
                               memo: &mut Memo,
                               out: &mut Sample,
                               seen: &mut HashMap<Vec<Option<Value>>, Option<usize>>,
                               node_states: &mut HashMap<usize, Vec<Option<Value>>>,
                               mut queue: Option<&mut VecDeque<Vec<Option<Value>>>>,
                               pick: &mut dyn FnMut(Sort) -> Value,
                               keep: &mut KeepFn<'_>|
             -> Vec<Vec<Option<Value>>> {
                let mut succs = Vec::new();
                if record_edges {
                    if let Some(from) = from {
                        out.whole[from] = true;
                    }
                }
                show(state, memo);
                let mark = memo.mark();
                for (step, after) in &steps {
                    if let Some(arr) = &step.arrival {
                        let arrivals = super::messages::arrivals(step, system, memo, terms);
                        for arrival in arrivals {
                            memo.back(mark);
                            for &(t, v) in &arrival {
                                memo.put(t, Value::Word(v));
                            }
                            let recv_from = {
                                let took = terms.as_bool(arr.took) == Some(true)
                                    || arrival.iter().any(|&(t, v)| t == arr.took && v == 1);
                                if !took {
                                    None
                                } else {
                                    let picked_choice = if arr.choices.len() == 1 {
                                        arr.choices.first()
                                    } else {
                                        arr.choices.iter().find(|c| match c.tag {
                                            Some((tag_t, tag_v)) => {
                                                arrival
                                                    .iter()
                                                    .find(|(at, _)| *at == tag_t)
                                                    .map(|(_, v)| *v)
                                                    .unwrap_or_else(|| terms.word(tag_t, memo, pick))
                                                    == tag_v
                                            }
                                            None => true,
                                        })
                                    };
                                    picked_choice.and_then(|c| {
                                        let set_v = c.words.iter().find(|(p, _)| *p == 1).and_then(|(_, t)| arrival.iter().find(|(at, _)| at == t).map(|(_, v)| *v));
                                        let idx_v = c.words.iter().find(|(p, _)| *p == 2).and_then(|(_, t)| arrival.iter().find(|(at, _)| at == t).map(|(_, v)| *v));
                                        set_v.zip(idx_v).and_then(|(sv, iv)| {
                                            let s = system.state.slots.iter().position(|s| {
                                                !system.world.procs[s.set].symbolic
                                                    && s.set as u64 == sv
                                                    && terms.word(s.index, memo, pick) == iv
                                            })?;
                                            Some((s, c.family))
                                        })
                                    })
                                }
                            };
                            let mut choose = |s: Sort| pick(s);
                            let runs = step.when.iter().all(|t| terms.word(*t, memo, &mut choose) == 1)
                                && !step.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, memo, &mut choose) == 1);
                            if runs {
                                let next: Vec<Option<Value>> = after.iter().map(|t| t.map(|t| terms.value(t, memo, &mut choose))).collect();
                                let to = match seen.get(&next) {
                                    Some(to) => *to,
                                    None => {
                                        let mut there = Memo::new(terms.len());
                                        show(&next, &mut there);
                                        let to = keep(out, &mut there, &mut choose, &next);
                                        seen.insert(next.clone(), to);
                                        if let Some(idx) = to {
                                            node_states.insert(idx, next.clone());
                                        }
                                        if let Some(q) = queue.as_deref_mut() {
                                            q.push_back(next.clone());
                                        }
                                        to
                                    }
                                };
                                if record_edges {
                                    if let (Some(from), Some(to)) = (from, to) {
                                        out.edges.push(Edge { id: out.edges.len(), from, to, slot: step.slot, recv_from });
                                    }
                                }
                                succs.push(next);
                            }
                        }
                        continue;
                    }
                    for _ in 0..DRAWS {
                        memo.back(mark);
                        let mut drew = false;
                        let mut choose = |s: Sort| {
                            drew = true;
                            pick(s)
                        };
                        let runs = step.when.iter().all(|t| terms.word(*t, memo, &mut choose) == 1) && !step.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, memo, &mut choose) == 1);
                        if runs {
                            let next: Vec<Option<Value>> = after.iter().map(|t| t.map(|t| terms.value(t, memo, &mut choose))).collect();
                            let to = match seen.get(&next) {
                                Some(to) => *to,
                                None => {
                                    let mut there = Memo::new(terms.len());
                                    show(&next, &mut there);
                                    let to = keep(out, &mut there, &mut choose, &next);
                                    seen.insert(next.clone(), to);
                                    if let Some(idx) = to {
                                        node_states.insert(idx, next.clone());
                                    }
                                    if let Some(q) = queue.as_deref_mut() {
                                        q.push_back(next.clone());
                                    }
                                    to
                                }
                            };
                            if record_edges {
                                if let (Some(from), Some(to)) = (from, to) {
                                    out.edges.push(Edge { id: out.edges.len(), from, to, slot: step.slot, recv_from: None });
                                }
                            }
                            succs.push(next);
                        }
                        if !drew {
                            break;
                        }
                    }
                }
                succs
            };
            while let Some(state) = queue.pop_front() {
                let from = seen[&state];
                if seen.len() >= most || out.edges.len() >= EDGES || total_states + seen.len() >= most * 2 {
                    hit_cap = true;
                    break;
                }
                expand_step(&state, from, true, &mut memo, &mut out, &mut seen, &mut node_states, Some(&mut queue), &mut pick, &mut keep);
                self.meter.charge(20)?;
            }
            if hit_cap {
                let frontier: Vec<Vec<Option<Value>>> = if !queue.is_empty() {
                    queue.iter().cloned().collect()
                } else {
                    let unexpanded: Vec<Vec<Option<Value>>> = node_states
                        .iter()
                        .filter(|&(&idx, _)| !out.whole[idx])
                        .map(|(_, st)| st.clone())
                        .collect();
                    if unexpanded.is_empty() { vec![start.clone()] } else { unexpanded }
                };
                let playout_start = out.at.len();
                let mut prng = 0x517c_c1b7_2722_0a95u64;
                for pi in 0..128 {
                    if out.at.len().saturating_sub(playout_start) >= 4000 || out.edges.len() >= EDGES {
                        break;
                    }
                    prng ^= prng << 13;
                    prng ^= prng >> 7;
                    prng ^= prng << 17;
                    let mut cur = if pi % 4 == 0 {
                        start.clone()
                    } else {
                        frontier[(pi * 97 + (prng as usize)) % frontier.len()].clone()
                    };
                    for _ in 0..160 {
                        let Some(&Some(from)) = seen.get(&cur) else { break };
                        let record = !out.whole[from];
                        let succs = expand_step(&cur, Some(from), record, &mut memo, &mut out, &mut seen, &mut node_states, None, &mut pick, &mut keep);
                        self.meter.charge(20)?;
                        if succs.is_empty() || out.at.len().saturating_sub(playout_start) >= 4000 || out.edges.len() >= EDGES {
                            break;
                        }
                        prng ^= prng << 13;
                        prng ^= prng >> 7;
                        prng ^= prng << 17;
                        let non_self: Vec<&Vec<Option<Value>>> = succs.iter().filter(|s| **s != cur).collect();
                        let pool = if non_self.is_empty() { &succs.iter().collect::<Vec<_>>()[..] } else { &non_self[..] };
                        let chosen = pool[(prng as usize) % pool.len()].clone();
                        cur = chosen;
                    }
                }
            }
            let _ = node_states;
            let added = out.at.len().saturating_sub(sched_start_states);
            total_states += added;
            if !hit_cap && added >= 20 {
                complete_runs += 1;
                if sched_has_two {
                    has_two = true;
                }
            }
        }
        for (says, group) in says.iter_mut().zip(groups) {
            distinct(says, group);
            out.stand.push(Stand::new(&group.slots, &out.at, says));
        }
        out.spots = (0..system.state.slots.len())
            .map(|s| {
                let all: BTreeSet<u64> = out.at.iter().filter_map(|at| at[s]).collect();
                let all: Vec<u64> = all.into_iter().collect();
                let here = out.at.iter().map(|at| at[s].and_then(|at| all.binary_search(&at).ok()).unwrap_or(all.len()) as u32).collect();
                (all, here)
            })
            .collect();
        Ok(Some(out))
    }

    /// Predicates that hold in every waiting state (`__late != 0`): always `!Q` (since `Promise::late`
    /// resets `__late` to `0` whenever `Q` holds), and `P` whenever `P` is proved stable while `!Q`.
    fn waits_facts(&mut self, known: &Known<'_>, overflow: Overflow) -> Result<Vec<T>, Halt> {
        let mut out = Vec::new();
        let not_q = self.system.promise_answers.map(|q| self.terms.not(q));
        if let Some(nq) = not_q {
            out.push(nq);
        }
        if let Some(p) = self.system.promise_asks {
            if self.stable_asks(known, overflow, p, not_q)? {
                out.push(p);
            }
        }
        Ok(out)
    }

    /// Whether `p` is preserved by every step that does not establish `Q` (where `not_q` is `!Q`).
    fn stable_asks(&mut self, known: &Known<'_>, overflow: Overflow, p: T, not_q: Option<T>) -> Result<bool, Halt> {
        let system = self.system;
        let state = view(&self.terms, &system.state);
        let vars = leaves(&state, &state, &system.state);
        for step in system.transitions.iter().chain(&system.mirrored) {
            let after = leaves(&state, &view(&self.terms, &step.next), &step.next);
            let mut into: HashMap<T, T> = HashMap::new();
            for (var, t) in vars.iter().zip(&after) {
                let Some(var) = var else { continue };
                let t = t.unwrap_or_else(|| {
                    let sort = self.terms.sort(*var);
                    self.terms.fresh("unknown", sort)
                });
                into.insert(*var, t);
            }
            let p_next = self.terms.moved(p, &mut into);
            if p_next == p || self.terms.as_bool(p_next) == Some(true) {
                continue;
            }
            let mut given: Vec<T> = step.when.iter().filter(|t| !step.room.contains(t)).copied().collect();
            for site in step.sites.iter().filter(|s| s.kind == Kind::Panic || (s.kind == Kind::Overflow && overflow == Overflow::Excluded)) {
                given.push(self.terms.not(site.when));
            }
            given.push(p);
            if let Some(nq) = not_q {
                given.push(nq);
                given.push(self.terms.moved(nq, &mut into));
            }
            let roots: Vec<T> = given.iter().copied().chain([p_next]).collect();
            let mover = system.stops.iter().find(|s| (s.slot, s.from) == (step.slot, step.from));
            let mut keys = Keys::new();
            for choice in step.arrival.iter().flat_map(|a| &a.choices) {
                keys.entry(super::super::mail::group(choice.family)).or_default().push(choice.key.clone());
            }
            given.extend(self.around(&system.state, mover, known, &roots, overflow, &mut keys)?);
            self.mail_wraps = !step.room.is_empty();
            let g2 = self.around(&step.next, None, known, &roots, overflow, &mut keys);
            self.mail_wraps = false;
            given.extend(g2?);
            let mut z3 = self.solver()?;
            let lost = self.unproved(&mut z3, &given, &[(0, p_next)], 0);
            self.solvers.lock().unwrap().push(z3);
            match lost {
                Ok(lost) if lost.is_empty() => {}
                Ok(_) | Err(Halt::Work) => return Ok(false),
                Err(halt) => return Err(halt),
            }
        }
        Ok(true)
    }

    /// Why the solver does not show that the measure falls, or nothing if it does.
    #[allow(clippy::too_many_arguments)]
    fn falls(
        &mut self,
        known: &Known<'_>,
        overflow: Overflow,
        groups: &[Group],
        able: &[T],
        (levels, helpers, recv_helpers): (&[Level], &[Helpers], &[ReceiveHelper]),
        cleans: &[CleanSpec],
        waits_facts: &[T],
        mut at_once: usize,
    ) -> Result<Falls, Halt> {
        let system = self.system;
        // Nobody has to let any other process go on.
        if helpers.iter().any(|h| !system.fair[groups[h.group].set]) {
            return Ok(Falls::NoHelper);
        }
        let state = view(&self.terms, &system.state);
        let vars = leaves(&state, &state, &system.state);
        let due = state.globals[LATE].0;
        let slots = &system.state.slots;
        let place = |s: &mut Self, group: usize, k: usize, atoms: &[usize], at: Place| {
            let pc = s.terms.bv(16, at.0);
            let mut parts = vec![s.terms.eq(slots[groups[group].slots[k]].pc, pc)];
            for (n, a) in atoms.iter().enumerate() {
                let says = groups[group].atoms[*a][k];
                parts.push(if at.1 >> n & 1 == 1 { says } else { s.terms.not(says) });
            }
            s.terms.and(&parts)
        };
        // The numbers of a level, each with the slot whose process has to exist.
        type LevelNumbers = Vec<(Option<usize>, T)>;
        let mut numbers: Vec<Option<LevelNumbers>> = Vec::new();
        for level in levels {
            numbers.push(match level {
                Level::Word(t, None) => Some(vec![(None, *t)]),
                Level::Word(t, Some((slot, places))) => {
                    let any: Vec<T> = places.iter().map(|at| self.terms.bv(16, *at)).collect();
                    let any: Vec<T> = any.into_iter().map(|at| self.terms.eq(slots[*slot].pc, at)).collect();
                    let there = self.terms.or(&any);
                    let zero = self.terms.bv(self.terms.width(*t), 0);
                    Some(vec![(None, self.terms.ite(there, *t, zero))])
                }
                Level::Table(table) => {
                    let mut all = Vec::new();
                    for (k, slot) in groups[table.group].slots.iter().enumerate() {
                        let mut rank = self.terms.bv(16, 0);
                        for (at, n) in table.ranks.iter().filter(|(_, n)| **n > 0) {
                            let here = place(self, table.group, k, &table.atoms, *at);
                            let n = self.terms.bv(16, *n);
                            rank = self.terms.ite(here, n, rank);
                        }
                        all.push((Some(*slot), rank));
                    }
                    Some(all)
                }
                Level::Clean(_) => None,
            });
        }
        // Whether a slot holds a helper, one term for each kind of them.
        let mut helps: Vec<Vec<(usize, T)>> = Vec::new();
        for h in helpers {
            let mut all = Vec::new();
            for (k, slot) in groups[h.group].slots.iter().enumerate() {
                let any: Vec<T> = h.places.iter().map(|at| place(self, h.group, k, &h.atoms, *at)).collect();
                let any = self.terms.or(&any);
                all.push((*slot, self.terms.and(&[able[*slot], slots[*slot].exists, any])));
            }
            helps.push(all);
        }
        // Guards and return ranks for strong per-sender receive helpers (pairwise-FIFO, fair receiver).
        let recv_nus: Vec<T> = recv_helpers
            .iter()
            .map(|rh| {
                let pc = slots[rh.receiver].pc;
                let mut rank = self.terms.bv(16, u16::MAX as u64);
                for (&loc_pc, &r) in &rh.return_ranks {
                    let at = self.terms.bv(16, loc_pc);
                    let here = self.terms.eq(pc, at);
                    let val = self.terms.bv(16, r);
                    rank = self.terms.ite(here, val, rank);
                }
                rank
            })
            .collect();
        let max16 = self.terms.bv(16, u16::MAX as u64);
        let recv_guards: Vec<T> = recv_helpers
            .iter()
            .enumerate()
            .filter_map(|(n, rh)| {
                let r_set = slots[rh.receiver].set;
                if !system.fair[r_set] || system.idle[r_set] || !system.world.mail.families[rh.family].signed {
                    return None;
                }
                let zero_pcs: Vec<u64> = rh.return_ranks.iter().filter(|&(_, &r)| r == 0).map(|(&pc, _)| pc).collect();
                if zero_pcs.is_empty() {
                    return None;
                }
                for pc in zero_pcs {
                    let loc = system.locations[r_set].get(pc as usize)?;
                    let (defers, _) = loc.receive()?;
                    let mut e = super::super::eval::Eval::new(&system.world, &mut self.terms, system.state.clone());
                    if !e.never_deferred(rh.family, defers, loc.line) {
                        return None;
                    }
                    let has_recv_step = system
                        .transitions
                        .iter()
                        .chain(&system.mirrored)
                        .any(|t| {
                            t.slot == rh.receiver
                                && t.from == pc as usize
                                && t.arrival
                                    .as_ref()
                                    .is_some_and(|a| a.choices.iter().any(|c| c.family == rh.family))
                        });
                    if !has_recv_step {
                        return None;
                    }
                }
                let trk = system
                    .world
                    .mail
                    .tracked
                    .iter()
                    .position(|t| (t.family, t.seen, t.keep.as_slice()) == (rh.family, super::super::mail::Seen::Waiting, &[0, 1, 2]))?;
                let set_bv = self.terms.bv(8, slots[rh.sender].set as u64);
                let cnt = system.world.mail.read(
                    &system.world,
                    &mut self.terms,
                    &system.state,
                    trk,
                    &[slots[rh.receiver].index, set_bv, slots[rh.sender].index],
                );
                let zero = self.terms.bv(64, 0);
                let empty = self.terms.eq(cnt, zero);
                let has = self.terms.not(empty);
                let in_ranks = self.terms.cmp("bvult", recv_nus[n], max16);
                let zero16 = self.terms.bv(16, 0);
                let nu_zero = self.terms.eq(recv_nus[n], zero16);
                let can_step = self.terms.or(&[nu_zero, able[rh.receiver]]);
                Some(self.terms.and(&[slots[rh.receiver].exists, slots[rh.sender].exists, has, in_ranks, can_step]))
            })
            .collect();
        if recv_guards.len() != recv_helpers.len() {
            return Ok(Falls::NoHelper);
        }
        let zero = self.terms.bv(64, 0);
        let answered = self.terms.eq(due, zero);
        let waits = self.terms.not(answered);
        if !self.helped(known, overflow, waits, waits_facts, &helps, &recv_guards)? {
            return Ok(Falls::NoHelper);
        }
        // The arbitrary process takes every step that the first of its set does.
        for (slot, _) in slots.iter().enumerate().filter(|(_, s)| system.world.me.as_ref().is_some_and(|(me, _)| s.index == *me)) {
            let steps = |k: usize| system.transitions.iter().chain(&system.mirrored).filter(|t| t.slot == k).map(|t| t.from).collect::<BTreeSet<usize>>();
            let first = slots.iter().position(|s| s.set == slots[slot].set).unwrap_or(slot);
            if steps(slot) != steps(first) {
                return Ok(Falls::NoHelper);
            }
        }
        let mut mail_consts = Set::default();
        for f in 0..system.world.mail.families.len() {
            for seen in [super::super::mail::Seen::Sent, super::super::mail::Seen::Received, super::super::mail::Seen::Waiting] {
                let m = system.world.mail.map(&system.state, seen, f);
                mail_consts.extend(self.terms.constants(&[m]));
            }
        }
        for k in 0..system.world.mail.tracked.len() {
            if let Some(super::super::eval::Val::Int { t, .. } | super::super::eval::Val::Bool(t) | super::super::eval::Val::Map(t)) =
                system.state.globals.get(&system.world.mail.name(&system.world, k))
            {
                mail_consts.extend(self.terms.constants(&[*t]));
            }
        }
        for k in 0..system.world.mail.behind.len() {
            if let Some(super::super::eval::Val::Map(t)) = system.state.globals.get(&system.world.mail.line(&system.world, k)) {
                mail_consts.extend(self.terms.constants(&[*t]));
            }
        }
        for k in 0..system.world.mail.mono.len() {
            for kind in ["has_sent", "last_sent", "nondec", "strict", "head_known", "head_val"] {
                if let Some(super::super::eval::Val::Map(t)) = system.state.globals.get(&system.world.mail.mono_name(&system.world, k, kind)) {
                    mail_consts.extend(self.terms.constants(&[*t]));
                }
            }
        }
        let helper_uses_mail: Vec<bool> = helpers
            .iter()
            .map(|h| {
                h.atoms.iter().any(|&a| {
                    groups[h.group].atoms[a]
                        .iter()
                        .any(|&t| self.terms.constants(&[t]).iter().any(|c| mail_consts.contains(c)))
                })
            })
            .collect();
        let mine = |t: &&Transition| system.world.me.as_ref().is_some_and(|(me, _)| slots[t.slot].index == *me);
        let steps: Vec<&Transition> = system.transitions.iter().chain(system.mirrored.iter().filter(mine)).collect();
        if steps.is_empty() && !recv_helpers.is_empty() {
            return Ok(Falls::Lost {
                why: "no transition from receive helper".into(),
                from: None,
                levels: Vec::new(),
                helpers: Vec::new(),
                recv_helpers: (0..recv_helpers.len()).collect(),
            });
        }
        let mut asks: Vec<Ask> = Vec::new();
        for (nth, &step) in steps.iter().enumerate() {
            let after = leaves(&state, &view(&self.terms, &step.next), &step.next);
            let mut into: HashMap<T, T> = HashMap::new();
            for (var, t) in vars.iter().zip(&after) {
                let Some(var) = var else { continue };
                let t = t.unwrap_or_else(|| {
                    let sort = self.terms.sort(*var);
                    self.terms.fresh("unknown", sort)
                });
                into.insert(*var, t);
            }
            let mut given: Vec<T> = step.when.iter().filter(|t| !step.room.contains(t)).copied().collect();
            for site in step.sites.iter().filter(|s| s.kind == Kind::Panic || (s.kind == Kind::Overflow && overflow == Overflow::Excluded)) {
                given.push(self.terms.not(site.when));
            }
            given.extend([waits, self.terms.moved(waits, &mut into)]);
            for &wf in waits_facts {
                given.push(wf);
                given.push(self.terms.moved(wf, &mut into));
            }
            let mut fell: Vec<T> = Vec::new();
            let mut wanted = Vec::new();
            let mut keys = Keys::new();
            for choice in step.arrival.iter().flat_map(|a| &a.choices) {
                keys.entry(super::super::mail::group(choice.family)).or_default().push(choice.key.clone());
            }
            for (n, level) in levels.iter().enumerate() {
                if let Level::Clean(idx) = level {
                    let Some(spec) = cleans.get(*idx) else {
                        return Ok(Falls::Lost { why: "missing clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let hline = spec.held.first().map_or(1, |t| t.line);
                    let sline = spec.sent.first().map_or(1, |t| t.line);
                    let mut e_after = super::super::eval::Eval::new(&system.world, &mut self.terms, step.next.clone());
                    e_after.reading = super::super::eval::Reading::Claim(Vec::new());
                    let Ok(hv_a) = e_after.predicate(&spec.held, hline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let Ok(ht_a) = e_after.truth(hv_a, hline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let Ok(sv_a) = e_after.predicate(&spec.sent, sline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let Ok(st_a) = e_after.truth(sv_a, sline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let after_drawn = e_after.drawn;
                    let after_partial = e_after.partial;
                    let after_has_facts = !e_after.facts.is_empty();
                    let after_sites = e_after.sites;
                    let after_risks = e_after.risks;
                    let after_assumed = e_after.assumed;
                    for (fam, key) in e_after.msg_keys {
                        keys.entry(super::super::mail::group(fam)).or_default().push(key);
                    }
                    let clean_after = self.terms.and(&[ht_a, st_a]);
                    let mut e_before = super::super::eval::Eval::new(&system.world, &mut self.terms, system.state.clone());
                    e_before.reading = super::super::eval::Reading::Assume(Vec::new());
                    e_before.known = super::super::eval::Offered::new(&keys);
                    let Ok(hv_b) = e_before.predicate(&spec.held, hline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let Ok(ht_b) = e_before.truth(hv_b, hline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let Ok(sv_b) = e_before.predicate(&spec.sent, sline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let Ok(st_b) = e_before.truth(sv_b, sline) else {
                        return Ok(Falls::Lost { why: "cannot evaluate clean predicate".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    };
                    let before_drawn = e_before.drawn;
                    let before_partial = e_before.partial;
                    let before_has_facts = !e_before.facts.is_empty();
                    let before_sites = e_before.sites;
                    let before_risks = e_before.risks;
                    let before_assumed = e_before.assumed;
                    if after_drawn
                        || before_drawn
                        || after_partial
                        || before_partial
                        || after_has_facts
                        || before_has_facts
                        || self.terms.as_bool(after_assumed) != Some(true)
                        || self.terms.as_bool(before_assumed) != Some(true)
                        || after_sites
                            .iter()
                            .chain(&before_sites)
                            .chain(&after_risks)
                            .chain(&before_risks)
                            .any(|s| s.kind != Kind::Overflow && self.terms.as_bool(s.when) != Some(false))
                    {
                        return Ok(Falls::Lost { why: "clean predicate evaluation may fail or draw".into(), from: None, levels: vec![n], helpers: Vec::new(), recv_helpers: Vec::new() });
                    }
                    let clean_before = self.terms.and(&[ht_b, st_b]);
                    let dirty_before = self.terms.not(clean_before);
                    let mut most = fell.clone();
                    most.extend([dirty_before, clean_after]);
                    wanted.push((About::Level(n), false, self.terms.or(&most)));
                    fell.push(self.terms.and(&[dirty_before, clean_after]));
                    continue;
                }
                let Some(level_nums) = &numbers[n] else { continue };
                let mut falling = Vec::new();
                for (slot, before) in level_nums {
                    let after = self.terms.moved(*before, &mut into);
                    let exists = slot.map_or_else(|| self.terms.bool(true), |s| slots[s].exists);
                    let less = self.terms.cmp("bvult", after, *before);
                    let most = self.terms.cmp("bvule", after, *before);
                    falling.push(self.terms.and(&[exists, less]));
                    let absent = self.terms.not(exists);
                    let mut any = fell.clone();
                    any.extend([absent, most]);
                    wanted.push((About::Level(n), false, self.terms.or(&any)));
                }
                fell.extend(falling);
            }
            for (n, all) in helps.iter().enumerate() {
                for (slot, helps) in all {
                    let not = self.terms.not(*helps);
                    let mut any = fell.clone();
                    any.push(not);
                    if *slot != step.slot {
                        any.push(self.terms.moved(*helps, &mut into));
                    }
                    wanted.push((About::Helper(n), *slot != step.slot && !helper_uses_mail[n], self.terms.or(&any)));
                }
            }
            for (n, rh) in recv_helpers.iter().enumerate() {
                let guard = recv_guards[n];
                let not_guard = self.terms.not(guard);
                let nu = recv_nus[n];
                let nu_after = self.terms.moved(nu, &mut into);
                let zero16 = self.terms.bv(16, 0);
                let nu_is_zero = self.terms.eq(nu, zero16);
                let nu_pos = self.terms.not(nu_is_zero);
                let from_sender = if step.slot == rh.receiver {
                    step.arrival.as_ref().and_then(|arr| {
                        let choice = arr.choices.iter().find(|c| c.family == rh.family)?;
                        let set_t = choice.words.iter().find(|(p, _)| *p == 1).map(|(_, t)| *t)?;
                        let idx_t = choice.words.iter().find(|(p, _)| *p == 2).map(|(_, t)| *t)?;
                        let sbv = self.terms.bv(8, slots[rh.sender].set as u64);
                        let mut parts = vec![arr.took, self.terms.eq(set_t, sbv), self.terms.eq(idx_t, slots[rh.sender].index)];
                        if let Some((tag_t, tag_v)) = choice.tag {
                            let tv = self.terms.bv(self.terms.width(tag_t), tag_v);
                            parts.push(self.terms.eq(tag_t, tv));
                        }
                        Some(self.terms.and(&parts))
                    })
                } else {
                    None
                };
                if let Some(fs) = from_sender {
                    let mut helpful = fell.clone();
                    helpful.extend([not_guard, self.terms.not(fs)]);
                    wanted.push((About::RecvHelper(n), false, self.terms.or(&helpful)));
                    let mut persist = fell.clone();
                    persist.extend([not_guard, fs, self.terms.moved(guard, &mut into)]);
                    wanted.push((About::RecvHelper(n), true, self.terms.or(&persist)));
                } else {
                    let mut persist = fell.clone();
                    persist.extend([not_guard, self.terms.moved(guard, &mut into)]);
                    wanted.push((About::RecvHelper(n), true, self.terms.or(&persist)));
                }
                let mut able_now = fell.clone();
                able_now.extend([not_guard, nu_is_zero, able[rh.receiver]]);
                wanted.push((About::RecvHelper(n), false, self.terms.or(&able_now)));
                let mut prog = fell.clone();
                if step.slot == rh.receiver {
                    prog.extend([not_guard, nu_is_zero, self.terms.cmp("bvult", nu_after, nu)]);
                } else {
                    prog.extend([not_guard, nu_is_zero, self.terms.cmp("bvule", nu_after, nu)]);
                    let mut keep_able = fell.clone();
                    keep_able.extend([not_guard, nu_is_zero, self.terms.moved(able[rh.receiver], &mut into)]);
                    wanted.push((About::RecvHelper(n), true, self.terms.or(&keep_able)));
                }
                let _ = nu_pos;
                wanted.push((About::RecvHelper(n), false, self.terms.or(&prog)));
            }
            let mut pre = system.state.clone();
            pre.slots[step.slot].pc = self.terms.bv(16, step.from as u64);
            wanted.retain(|(_, _, t)| self.terms.as_bool(*t) != Some(true));
            let roots: Vec<T> = given.iter().copied().chain(wanted.iter().map(|w| w.2)).collect();
            let mover = system.stops.iter().find(|s| (s.slot, s.from) == (step.slot, step.from));
            let base_given = given.clone();
            let base_keys = keys.clone();
            let g1 = self.around(&system.state, mover, known, &roots, overflow, &mut keys)?;
            self.mail_wraps = !step.room.is_empty();
            let g2 = self.around(&step.next, None, known, &roots, overflow, &mut keys);
            self.mail_wraps = false;
            given.extend(g1);
            given.extend(g2?);
            asks.push(Ask { step, mover, given, base: (base_given, base_keys), roots, wanted });
            if asks.len() < at_once && nth + 1 < steps.len() {
                continue;
            }
            at_once = (at_once * 2).min(AT_ONCE);
            let found = {
                let this = &*self;
                super::super::side_by_side(&asks, |ask| {
                    let mut z3 = this.solver()?;
                    let lost = this.unproved(&mut z3, &ask.given, &ask.queries(), 0);
                    this.solvers.lock().unwrap().push(z3);
                    lost
                })
            };
            // What one of them may still spend depends on the others, so if the work ran out for one, it did for all.
            let found = found.into_iter().collect::<Result<Vec<BTreeSet<usize>>, Halt>>()?;
            for (ask, mut lost) in asks.drain(..).zip(found) {
                let step = ask.step;
                if !step.room.is_empty() && lost.iter().any(|&k| ask.wanted[k].1) {
                    let retry: Vec<(usize, T)> = ask.queries().into_iter().filter(|&(k, _)| lost.contains(&k) && ask.wanted[k].1).collect();
                    let (mut given, mut keys) = ask.base;
                    given.extend(&step.room);
                    given.extend(self.around(&system.state, ask.mover, known, &ask.roots, overflow, &mut keys)?);
                    given.extend(self.around(&step.next, None, known, &ask.roots, overflow, &mut keys)?);
                    let mut z3 = self.solver()?;
                    let still = self.unproved(&mut z3, &given, &retry, 0);
                    self.solvers.lock().unwrap().push(z3);
                    let still = still?;
                    lost.retain(|k| !ask.wanted[*k].1 || still.contains(k));
                }
                if lost.is_empty() {
                    continue;
                }
                let set = slots[step.slot].set;
                let l = &system.locations[set][step.from];
                let why = format!("nothing shows that the step of `{}` at line {} (`{}`) does not put the answer off", system.world.procs[set].name, l.line, l.text);
                let of = |f: &dyn Fn(About) -> Option<usize>| lost.iter().filter_map(|k| f(ask.wanted[*k].0)).collect::<BTreeSet<usize>>().into_iter().collect();
                let levels = of(&|a| if let About::Level(n) = a { Some(n) } else { None });
                let helpers = of(&|a| if let About::Helper(n) = a { Some(n) } else { None });
                let recv_helpers = of(&|a| if let About::RecvHelper(n) = a { Some(n) } else { None });
                return Ok(Falls::Lost { why, from: Some(step.from as u64), levels, helpers, recv_helpers });
            }
        }
        Ok(Falls::Always)
    }

    /// Whether there is a helper in every state in which an answer is due.
    fn helped(
        &mut self,
        known: &Known<'_>,
        overflow: Overflow,
        waits: T,
        waits_facts: &[T],
        helps: &[Vec<(usize, T)>],
        recv_guards: &[T],
    ) -> Result<bool, Halt> {
        let system = self.system;
        let state = system.state.clone();
        let mut given = vec![waits];
        given.extend_from_slice(waits_facts);
        for (set, p) in system.world.procs.iter().enumerate().filter(|(_, p)| p.symbolic) {
            if let Some(first) = state.slots.iter().find(|s| s.set == set) {
                let non_empty = self.terms.cmp("bvult", p.lo, p.hi);
                given.push(self.terms.implies(non_empty, first.exists));
            }
        }
        for q in &system.witnesses.quotas {
            let slots: Vec<&super::super::eval::Slot> = state.slots.iter().filter(|s| s.set == q.set).collect();
            let ptrs = system.witnesses.pointers.len();
            let me_in_set = system.world.me.as_ref().is_some_and(|(_, sets)| sets.contains(&system.world.procs[q.set].name));
            if let Some(super::super::eval::Val::Int { t: not_done, .. }) =
                state.globals.get(&super::super::steps::witness::count_name(q.count_not_done, q.set))
            {
                let (zero, one) = (self.terms.bv(64, 0), self.terms.bv(64, 1));
                let done_pc = self.terms.bv(16, system.world.procs[q.set].done);
                if !system.world.procs[q.set].symbolic {
                    let mut sum_active = zero;
                    for s in &slots {
                        let is_done = self.terms.eq(s.pc, done_pc);
                        let active = self.terms.not(is_done);
                        let bit = self.terms.ite(active, one, zero);
                        sum_active = self.terms.bin("bvadd", sum_active, bit);
                    }
                    given.push(self.terms.eq(*not_done, sum_active));
                    if let (Some(super::super::eval::Val::Int { t: done_sum, .. }), Some(super::super::eval::Val::Int { t: live_sum, .. })) = (
                        state.globals.get(&q.done_sum()),
                        state.globals.get(&q.live_sum()),
                    ) {
                        let (mut sum_done, mut sum_live) = (zero, zero);
                        let mut ok = true;
                        for s in &slots {
                            let Some(super::super::eval::Val::Int { t: added, .. }) = s.locals.get(&q.added()) else {
                                ok = false;
                                break;
                            };
                            let is_done = self.terms.eq(s.pc, done_pc);
                            let d_part = self.terms.ite(is_done, *added, zero);
                            let l_part = self.terms.ite(is_done, zero, *added);
                            sum_done = self.terms.bin("bvadd", sum_done, d_part);
                            sum_live = self.terms.bin("bvadd", sum_live, l_part);
                        }
                        if ok {
                            given.push(self.terms.eq(*done_sum, sum_done));
                            given.push(self.terms.eq(*live_sum, sum_live));
                        }
                    }
                } else if slots.len() > ptrs + usize::from(me_in_set) {
                    let empty = self.terms.eq(*not_done, zero);
                    let some = self.terms.not(empty);
                    let any_alive: Vec<T> = slots
                        .iter()
                        .map(|s| {
                            let is_done = self.terms.eq(s.pc, done_pc);
                            let active = self.terms.not(is_done);
                            self.terms.and(&[s.exists, active])
                        })
                        .collect();
                    let exists_shown = self.terms.or(&any_alive);
                    given.push(self.terms.implies(some, exists_shown));
                }
            }
        }
        for (_, helps) in helps.iter().flatten() {
            given.push(self.terms.not(*helps));
        }
        for &rg in recv_guards {
            given.push(self.terms.not(rg));
        }
        // Read here, the steps name what the processes wait for.
        let mut roots = given.clone();
        roots.extend(system.stops.iter().map(|s| s.enabled));
        let mut keys = Keys::new();
        given.extend(self.around(&state, None, known, &roots, overflow, &mut keys)?);
        given.extend(system.witnesses.single(&mut self.terms, &state));
        let mut z3 = self.solver()?;
        self.saturate(&mut z3, &mut given)?;
        let mut free = false;
        let mail = !system.world.mail.families.is_empty();
        let no = self.terms.bool(false);
        for extra in self.arrangements(&state) {
            let all: Vec<T> = given.iter().chain(&extra).copied().collect();
            if mail {
                if let Some(broken) = self.refuted_by_numbers(&mut z3, &all, &[no])? {
                    if broken.is_empty() {
                        free = true;
                        break;
                    }
                    continue;
                }
            }
            z3.reset()?;
            let mut declared = Set::default();
            self.assume(&mut z3, &all, &mut declared)?;
            if matches!(self.refute(&mut z3, &[no], &mut declared)?, Verdict::Unsat) {
                free = true;
                break;
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(free)
    }
}

/// A measure as a file keeps it: one number after another, which the places of a part add up. `every` has the
/// comparisons of `groups` and more, since those that count are not known before small instances are looked at.
fn written(levels: &[Level], helpers: &[Helpers], recv_helpers: &[ReceiveHelper], groups: &[Group], every: &[Group], words: &[Counter]) -> Option<Needed> {
    let atoms = |group: usize, atoms: &[usize]| -> Option<Vec<u64>> {
        let place = |a: &usize| every[group].atoms.iter().position(|t| *t == groups[group].atoms[*a]).map(|a| a as u64);
        std::iter::once(Some(atoms.len() as u64)).chain(atoms.iter().map(place)).collect()
    };
    let mut out = vec![levels.len() as u64];
    for level in levels {
        match level {
            Level::Word(t, counts) => {
                let word = words.iter().position(|c| c.word == *t && c.slot == counts.as_ref().map(|c| c.0))?;
                out.extend([0, word as u64]);
                if let Some((_, places)) = counts {
                    out.push(places.len() as u64);
                    out.extend(places);
                }
            }
            Level::Table(table) => {
                out.extend([1, table.group as u64]);
                out.extend(atoms(table.group, &table.atoms)?);
                out.push(table.ranks.len() as u64);
                out.extend(table.ranks.iter().flat_map(|(at, rank)| [at.0, at.1, *rank]));
            }
            Level::Clean(spec) => out.extend([2, *spec as u64]),
        }
    }
    out.push(helpers.len() as u64);
    for h in helpers {
        out.push(h.group as u64);
        out.extend(atoms(h.group, &h.atoms)?);
        out.push(h.places.len() as u64);
        out.extend(h.places.iter().flat_map(|at| [at.0, at.1]));
    }
    out.push(recv_helpers.len() as u64);
    for h in recv_helpers {
        out.extend([h.receiver, h.sender, h.family, h.return_ranks.len()].map(|n| n as u64));
        out.extend(h.return_ranks.iter().flat_map(|(at, rank)| [*at, *rank]));
    }
    let mut next = 0u32;
    let places = out.into_iter().map(|n| {
        let place = next.checked_add(u32::try_from(n).ok()?)?;
        next = place.checked_add(1)?;
        Some(place)
    });
    Some(Needed { parts: vec![Part { way: 0, places: places.collect::<Option<_>>()? }] })
}

/// What [`written`] wrote. Nothing if it names what is not there, as a file may. Whether the measure proves anything is
/// for the solver to say.
#[allow(clippy::type_complexity)]
fn read(needed: &Needed, groups: &[Group], words: &[Counter], cleans: usize) -> Option<(Vec<Level>, Vec<Helpers>, Vec<ReceiveHelper>)> {
    let [Part { way: 0, places }] = &needed.parts[..] else { return None };
    let mut next = 0;
    let mut left = places.iter().map(|place| {
        let n = place - next;
        next = place + 1;
        u64::from(n)
    });
    let mut number = || left.next();
    let below = |n: u64, most: usize| usize::try_from(n).ok().filter(|n| *n < most);
    let atoms = |number: &mut dyn FnMut() -> Option<u64>, group: usize| -> Option<Vec<usize>> { (0..below(number()?, 3)?).map(|_| below(number()?, groups[group].atoms.len())).collect() };
    // No location and no rank is larger.
    let short = |n: u64| Some(n).filter(|n| *n <= u64::from(u16::MAX));
    let mut levels = Vec::new();
    for _ in 0..number()? {
        levels.push(match number()? {
            0 => {
                let counter = words[below(number()?, words.len())?];
                let places = counter.slot.map(|slot| Some((slot, (0..number()?).map(|_| short(number()?)).collect::<Option<_>>()?)));
                Level::Word(counter.word, if counter.slot.is_some() { Some(places??) } else { None })
            }
            1 => {
                let group = below(number()?, groups.len())?;
                let atoms = atoms(&mut number, group)?;
                Level::Table(Table { group, atoms, ranks: (0..number()?).map(|_| Some(((short(number()?)?, number()?), short(number()?)?))).collect::<Option<_>>()? })
            }
            2 => Level::Clean(below(number()?, cleans)?),
            _ => return None,
        });
    }
    let mut helpers = Vec::new();
    for _ in 0..number()? {
        let group = below(number()?, groups.len())?;
        helpers.push(Helpers { group, atoms: atoms(&mut number, group)?, places: (0..number()?).map(|_| Some((short(number()?)?, number()?))).collect::<Option<_>>()? });
    }
    let mut recv_helpers = Vec::new();
    for _ in 0..number()? {
        let (receiver, sender, family) = (number()? as usize, number()? as usize, number()? as usize);
        recv_helpers.push(ReceiveHelper { receiver, sender, family, return_ranks: (0..number()?).map(|_| Some((short(number()?)?, short(number()?)?))).collect::<Option<_>>()? });
    }
    number().is_none().then_some((levels, helpers, recv_helpers))
}

/// Leaves one of the comparisons that say the same in every state, and none that never changes.
fn distinct(says: &mut [Vec<Vec<bool>>], group: &mut Group) {
    let mut seen: HashSet<Vec<bool>> = HashSet::new();
    let mut kept = Vec::new();
    for a in 0..group.atoms.len() {
        let column: Vec<bool> = says.iter().flatten().map(|s| s[a]).collect();
        let against: Vec<bool> = column.iter().map(|b| !b).collect();
        let tells = column.iter().any(|b| *b) && column.iter().any(|b| !*b);
        if tells && kept.len() < ATOMS && !seen.contains(&against) && seen.insert(column) {
            kept.push(a);
        }
    }
    for s in says.iter_mut().flatten() {
        *s = kept.iter().map(|a| s[*a]).collect();
    }
    group.priority = kept.iter().filter(|&&a| a < group.priority).count();
    group.atoms = kept.iter().map(|a| group.atoms[*a].clone()).collect();
}

/// A measure that the sample allows, whose tables use up to `sizes.0` comparisons, with helpers that use
/// up to `sizes.1`.
#[allow(clippy::too_many_arguments)]
fn measure(
    groups: &[Group],
    sample: &Sample,
    words: &[Counter],
    fair: &[bool],
    sizes: (usize, usize),
    refuted: &Refuted,
    recv_accepts: &BTreeMap<(usize, usize), BTreeSet<u64>>,
    min_levels: usize,
    chosen: &mut Chosen,
) -> Option<(Vec<Level>, Vec<Helpers>, Vec<ReceiveHelper>)> {
    let mut left: Vec<&Edge> = sample.edges.iter().collect();
    let mut levels: Vec<Level> = Vec::new();
    loop {
        if levels.len() >= min_levels {
            if let Some((helpers, recv_helpers)) = helpers(groups, sample, fair, &left, sizes.1, refuted, recv_accepts) {
                return Some((levels, helpers, recv_helpers));
            }
        }
        if levels.len() == LEVELS {
            return None;
        }
        let known = chosen.after.entry(levels.iter().map(Level::name).collect()).or_default();
        let still = |c: &&Choice| (c.most == sizes.0 || c.most < sizes.0 && !c.late) && c.best.as_ref().is_none_or(|(level, _)| !refuted.levels.contains(&level.name()));
        let choice = match known.iter().find(still) {
            Some(choice) => choice.clone(),
            None => {
                let (best, late) = choose(groups, sample, words, (&left, &chosen.moves), sizes.0, refuted);
                known.push(Choice { most: sizes.0, late, best });
                known.last()?.clone()
            }
        };
        let (level, falls) = choice.best?;
        let mut falls = falls.into_iter();
        left.retain(|_| falls.next() == Some(false));
        levels.push(level);
    }
}

/// The level that lowers the most of the steps in `left` and raises none, the simplest kinds first, and
/// whether no table did.
#[allow(clippy::type_complexity)]
fn choose(groups: &[Group], sample: &Sample, words: &[Counter], (left, moves): (&[&Edge], &[Vec<usize>]), most: usize, refuted: &Refuted) -> (Option<(Level, Vec<bool>)>, bool) {
    let clean_count = sample.cleans.first().map_or(0, Vec::len);
    let mut is_left = vec![false; sample.edges.len()];
    left.iter().for_each(|e| is_left[e.id] = true);
    let moved = |word: usize| moves[word].iter().filter(|e| is_left[**e]).map(|e| &sample.edges[*e]).collect::<Vec<&Edge>>();
    let mut best: Option<(usize, Level, Vec<bool>)> = None;
    for size in 0..=most {
        if size == 0 {
            // Pass A: tier 0 global Word counters.
            for (w, counter) in words
                .iter()
                .enumerate()
                .filter(|(_, c)| c.slot.is_none() && c.tier == 0 && !refuted.levels.contains(&(Some(c.word), 0, Vec::new())))
            {
                let Some((_, count)) = counted(sample, &moved(w), w, None) else { continue };
                if count > 0 && best.as_ref().is_none_or(|b| b.0 < count) {
                    best = Some((count, Level::Word(counter.word, None), falls(sample, left, w, None)));
                }
            }
            if best.is_some() {
                break;
            }
            // Pass B: Clean predicates in order (Clean(0) above Clean(1)), then tier 1 global Word counters.
            for idx in 0..clean_count {
                let name = (None, usize::MAX - idx, Vec::new());
                if refuted.levels.contains(&name) {
                    continue;
                }
                if left.iter().any(|e| sample.cleans[e.to][idx] > sample.cleans[e.from][idx]) {
                    continue;
                }
                let falls: Vec<bool> = left.iter().map(|e| sample.cleans[e.to][idx] < sample.cleans[e.from][idx]).collect();
                let count = falls.iter().filter(|f| **f).count();
                if count > 0 {
                    best = Some((count, Level::Clean(idx), falls));
                    break;
                }
            }
            if best.is_some() {
                break;
            }
            for (w, counter) in words
                .iter()
                .enumerate()
                .filter(|(_, c)| c.slot.is_none() && c.tier == 1 && !refuted.levels.contains(&(Some(c.word), 0, Vec::new())))
            {
                let Some((_, count)) = counted(sample, &moved(w), w, None) else { continue };
                if count > 0 && best.as_ref().is_none_or(|b| b.0 < count) {
                    best = Some((count, Level::Word(counter.word, None), falls(sample, left, w, None)));
                }
            }
            if best.is_some() {
                break;
            }
            // Pass C: tier 2 gated global counters.
            for (w, counter) in words
                .iter()
                .enumerate()
                .filter(|(_, c)| c.slot.is_none() && c.tier == 2 && !refuted.levels.contains(&(Some(c.word), 0, Vec::new())))
            {
                let Some((_, count)) = counted(sample, &moved(w), w, None) else { continue };
                if count > 0 && best.as_ref().is_none_or(|b| b.0 < count) {
                    best = Some((count, Level::Word(counter.word, None), falls(sample, left, w, None)));
                }
            }
            if best.is_some() {
                break;
            }
            // Pass D: tier 3 global Word counters.
            for (w, counter) in words
                .iter()
                .enumerate()
                .filter(|(_, c)| c.slot.is_none() && c.tier == 3 && !refuted.levels.contains(&(Some(c.word), 0, Vec::new())))
            {
                let Some((_, count)) = counted(sample, &moved(w), w, None) else { continue };
                if count > 0 && best.as_ref().is_none_or(|b| b.0 < count) {
                    best = Some((count, Level::Word(counter.word, None), falls(sample, left, w, None)));
                }
            }
            if best.is_some() {
                break;
            }
            // Pass E: size-0 Tables.
            for (g, group) in groups.iter().enumerate() {
                for atoms in choices(group.atoms.len(), 0).into_iter().filter(|a| !refuted.levels.contains(&(None, g, a.clone()))) {
                    let Some((table, falls)) = table(groups, sample, left, g, atoms) else { continue };
                    let count = falls.iter().filter(|f| **f).count();
                    if best.as_ref().is_none_or(|b| b.0 < count) {
                        best = Some((count, Level::Table(table), falls));
                    }
                }
            }
            if best.is_some() {
                break;
            }
            continue;
        }
        for (g, group) in groups.iter().enumerate() {
            for atoms in choices(group.priority, size).into_iter().filter(|a| !refuted.levels.contains(&(None, g, a.clone()))) {
                let Some((table, falls)) = table(groups, sample, left, g, atoms) else { continue };
                let count = falls.iter().filter(|f| **f).count();
                if best.as_ref().is_none_or(|b| b.0 < count) {
                    best = Some((count, Level::Table(table), falls));
                }
            }
        }
        if best.is_none() {
            for (g, group) in groups.iter().enumerate() {
                for atoms in choices(group.atoms.len().min(20), size).into_iter().filter(|a| !refuted.levels.contains(&(None, g, a.clone()))) {
                    let Some((table, falls)) = table(groups, sample, left, g, atoms) else { continue };
                    let count = falls.iter().filter(|f| **f).count();
                    if best.as_ref().is_none_or(|b| b.0 < count) {
                        best = Some((count, Level::Table(table), falls));
                    }
                }
            }
        }
        if best.is_none() {
            for (g, group) in groups.iter().enumerate() {
                for atoms in choices(group.atoms.len(), size).into_iter().filter(|a| !refuted.levels.contains(&(None, g, a.clone()))) {
                    let Some((table, falls)) = table(groups, sample, left, g, atoms) else { continue };
                    let count = falls.iter().filter(|f| **f).count();
                    if best.as_ref().is_none_or(|b| b.0 < count) {
                        best = Some((count, Level::Table(table), falls));
                    }
                }
            }
        }
        if best.is_some() {
            break;
        }
    }
    let late = best.is_none();
    if late {
        // Pass F: slot-owned Word counters after all Table sizes.
        for (w, counter) in words
            .iter()
            .enumerate()
            .filter(|(_, c)| c.slot.is_some() && !refuted.levels.contains(&(Some(c.word), 0, Vec::new())))
        {
            let Some((counts, count)) = counted(sample, &moved(w), w, counter.slot) else { continue };
            if count > 0 && best.as_ref().is_none_or(|b| b.0 < count) {
                let places = counter.slot.map(|s| {
                    let (locations, at) = &sample.spots[s];
                    let met: BTreeSet<u32> = left.iter().flat_map(|e| [at[e.from], at[e.to]]).filter(|at| counts[*at as usize]).collect();
                    (s, met.into_iter().map(|at| locations[at as usize]).collect())
                });
                best = Some((count, Level::Word(counter.word, places), falls(sample, left, w, counter.slot.map(|s| (s, &counts[..])))));
            }
        }
    }
    (best.map(|(_, level, falls)| (level, falls)), late)
}

/// What a counter says in a state, which is nothing where its owner is at a place that does not count.
fn said(sample: &Sample, word: usize, counts: Option<(usize, &[bool])>, n: usize) -> u64 {
    if counts.is_none_or(|(slot, counts)| counts[sample.spots[slot].1[n] as usize]) {
        sample.words[word][n]
    } else {
        0
    }
}

/// Which of the places of its owner count, so that a counter never grows, coming from another place
/// counting as from nothing, and how many of the steps in `left` lower it. Of these it needs only those
/// on which something changes.
fn counted(sample: &Sample, left: &[&Edge], word: usize, slot: Option<usize>) -> Option<(Vec<bool>, usize)> {
    let mut counts = Vec::new();
    if let Some(slot) = slot {
        let (locations, at) = &sample.spots[slot];
        counts = vec![true; locations.len() + 1];
        counts[locations.len()] = false;
        // A step that grows does so until the place it leads to is gone, so their order does not matter.
        let mut same = false;
        while !same {
            same = true;
            for e in left {
                if said(sample, word, Some((slot, &counts)), e.to) > said(sample, word, Some((slot, &counts)), e.from) {
                    counts[at[e.to] as usize] = false;
                    same = false;
                }
            }
        }
    } else if left.iter().any(|e| sample.words[word][e.to] > sample.words[word][e.from]) {
        return None;
    }
    let count = falls(sample, left, word, slot.map(|s| (s, &counts[..]))).into_iter().filter(|f| *f).count();
    Some((counts, count))
}

/// Which of the steps in `left` lower a counter.
fn falls(sample: &Sample, left: &[&Edge], word: usize, counts: Option<(usize, &[bool])>) -> Vec<bool> {
    left.iter().map(|e| said(sample, word, counts, e.to) < said(sample, word, counts, e.from)).collect()
}

/// The table that ranks the processes of a group by how far the steps in `left` let them go on, and
/// which of these steps lower it.
fn table(groups: &[Group], sample: &Sample, left: &[&Edge], group: usize, atoms: Vec<usize>) -> Option<(Table, Vec<bool>)> {
    let (stand, slots) = (&sample.stand[group], groups[group].slots.len());
    let (at, places) = (stand.numbers(&atoms), stand.places(&atoms));
    let row = places.div_ceil(64);
    let (mut met, mut leads) = (vec![false; places], vec![0u64; places * row]);
    let moves = |e: &Edge| {
        let both = at[e.from * slots..][..slots].iter().zip(&at[e.to * slots..][..slots]);
        both.filter(|(a, b)| **a != NOBODY && **b != NOBODY).map(|(a, b)| (*a as usize, *b as usize))
    };
    for (a, b) in left.iter().flat_map(|e| moves(e)) {
        (met[a], met[b]) = (true, true);
        if a != b {
            leads[a * row + b / 64] |= 1 << (b % 64);
        }
    }
    let edges: Vec<Vec<usize>> = (0..places).map(|a| (0..places).filter(|b| leads[a * row + b / 64] >> (b % 64) & 1 == 1).collect()).collect();
    let heights = heights(places, &edges);
    let falls: Vec<bool> = left.iter().map(|e| moves(e).any(|(a, b)| heights[b] < heights[a])).collect();
    if !falls.contains(&true) {
        return None;
    }
    let ranks = (0..places).filter(|n| met[*n]).map(|n| (stand.place(&atoms, n), heights[n])).collect();
    Some((Table { group, atoms, ranks }, falls))
}

/// Helpers for every state of the sample, where the steps in `left` do not lower the measure.
fn helpers(
    groups: &[Group],
    sample: &Sample,
    fair: &[bool],
    left: &[&Edge],
    size: usize,
    refuted: &Refuted,
    recv_accepts: &BTreeMap<(usize, usize), BTreeSet<u64>>,
) -> Option<(Vec<Helpers>, Vec<ReceiveHelper>)> {
    let mut bare: Vec<bool> = sample.whole.clone();
    let mut out = Vec::new();
    let mut recv_out = Vec::new();
    let mut moves: Vec<Vec<bool>> = sample.able.iter().map(|a| vec![false; a.len()]).collect();
    left.iter().for_each(|e| moves[e.from][e.slot] = true);
    let able = helpable(sample, left, &moves);
    let helped = |n: usize| groups.iter().filter(|g| fair[g.set]).flat_map(|g| &g.slots).any(|k| able[n][*k]);
    let mut weak_ok = (0..able.len()).all(|n| !sample.whole[n] || helped(n));
    let mut recv_candidates: Vec<(ReceiveHelper, Vec<usize>)> = Vec::new();
    let mut valid_recv: Vec<ReceiveHelper> = Vec::new();
    let mut rf_ranks: BTreeMap<(usize, usize), BTreeMap<u64, u64>> = BTreeMap::new();
    for (&(r, f), accepts) in recv_accepts {
        if accepts.is_empty() {
            continue;
        }
        let cis: Vec<usize> = sample
            .channels
            .iter()
            .enumerate()
            .filter_map(|(ci, &(cr, _, cf))| (cr == r && cf == f).then_some(ci))
            .collect();
        if cis.is_empty() {
            continue;
        }
        let mut pc_edges: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
        let mut seen_pcs: BTreeSet<u64> = accepts.clone();
        for e in left {
            if e.slot != r || !cis.iter().any(|&ci| sample.channel_counts[e.from][ci] > 0) {
                continue;
            }
            if let (Some(fp), Some(tp)) = (sample.at[e.from][r], sample.at[e.to][r]) {
                seen_pcs.insert(fp);
                seen_pcs.insert(tp);
                if !accepts.contains(&fp) {
                    pc_edges.entry(fp).or_default().insert(tp);
                }
            }
        }
        let mut ranks: BTreeMap<u64, u64> = accepts.iter().map(|&pc| (pc, 0)).collect();
        loop {
            let mut changed = false;
            for &pc in &seen_pcs {
                if ranks.contains_key(&pc) {
                    continue;
                }
                let Some(nexts) = pc_edges.get(&pc) else { continue };
                if !nexts.is_empty() && nexts.iter().all(|tp| ranks.contains_key(tp)) {
                    let h = nexts.iter().map(|tp| ranks[tp] + 1).max().unwrap();
                    ranks.insert(pc, h);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        rf_ranks.insert((r, f), ranks);
    }
    for (ci, &(r, s, f)) in sample.channels.iter().enumerate() {
        if refuted.recv_helpers.contains(&(r, s, f)) {
            continue;
        }
        let Some(ranks) = rf_ranks.get(&(r, f)) else { continue };
        let bad = left.iter().any(|e| sample.channel_counts[e.from][ci] > 0 && e.slot == r && e.recv_from == Some((s, f)));
        if bad {
            continue;
        }
        let persists = left.iter().all(|e| {
            sample.channel_counts[e.from][ci] == 0
                || (e.slot == r && e.recv_from == Some((s, f)))
                || sample.channel_counts[e.to][ci] > 0
        });
        if !persists {
            continue;
        }
        let stays_in = left.iter().all(|e| {
            if sample.channel_counts[e.from][ci] == 0 || e.slot != r || e.recv_from == Some((s, f)) {
                return true;
            }
            let Some(fp) = sample.at[e.from][r] else { return true };
            let Some(&fr) = ranks.get(&fp) else { return true };
            let Some(tp) = sample.at[e.to][r] else { return false };
            let Some(&tr) = ranks.get(&tp) else { return false };
            fr == 0 || (sample.able[e.from][r] && tr < fr && (tr == 0 || sample.able[e.to][r]))
        });
        if !stays_in {
            continue;
        }
        let rh = ReceiveHelper { receiver: r, sender: s, family: f, return_ranks: ranks.clone() };
        let states: Vec<usize> = (0..bare.len())
            .filter(|&n| {
                sample.whole[n]
                    && sample.channel_counts[n][ci] > 0
                    && sample.at[n][r].is_some_and(|pc| ranks.get(&pc).is_some_and(|&rk| rk == 0 || sample.able[n][r]))
            })
            .collect();
        if !states.is_empty() {
            weak_ok = true;
            recv_candidates.push((rh.clone(), states));
        }
        valid_recv.push(rh);
    }
    if !weak_ok {
        return None;
    }
    let goes: Vec<Option<Goes>> = groups.iter().zip(&sample.stand).map(|(g, stand)| fair[g.set].then(|| Goes::new(&g.slots, stand, sample, left, &moves, &able))).collect();
    'sizes: for size in 0..=size {
        // Those of each choice, with the states that have one. More helpers change neither.
        let mut all: Vec<(Helpers, Vec<u64>)> = Vec::new();
        for (g, group) in groups.iter().enumerate() {
            let Some(goes) = &goes[g] else { continue };
            for atoms in choices(group.atoms.len(), size).into_iter().filter(|a| !refuted.helpers.contains(&(g, a.clone()))) {
                let (stand, slots) = (&sample.stand[g], group.slots.len());
                let banned: Vec<u64> = refuted.bad_places.iter().filter(|(bg, ba, _)| *bg == g && *ba == atoms).map(|(_, _, pc)| *pc).collect();
                let good = goes.steady(stand, &atoms, &banned);
                if !good.contains(&true) {
                    continue;
                }
                let kinds: Vec<bool> = stand.kinds(&atoms).iter().map(|at| good[*at as usize]).collect();
                let helped = |n: &usize| bare[*n] && goes.at[n * slots..][..slots].iter().any(|kind| *kind != NOBODY && kinds[*kind as usize]);
                let mut states = vec![0u64; bare.len().div_ceil(64)];
                (0..bare.len()).filter(helped).for_each(|n| states[n / 64] |= 1 << (n % 64));
                if states.iter().any(|s| *s != 0) {
                    let places = (0..good.len()).filter(|n| good[*n]).map(|n| stand.place(&atoms, n)).collect();
                    all.push((Helpers { group: g, atoms, places }, states));
                }
            }
        }
        let complete_siblings = |out: &mut Vec<Helpers>, all: &[(Helpers, Vec<u64>)]| {
            if size > 0 {
                let mut present: BTreeSet<usize> = out.iter().filter(|h| h.atoms.len() == size).map(|h| h.group).collect();
                let snapshot: Vec<(usize, Vec<usize>)> = out
                    .iter()
                    .filter(|h| h.atoms.len() == size)
                    .map(|h| (h.group, h.atoms.clone()))
                    .collect();
                for (g_done, atoms_done) in snapshot {
                    let set = groups[g_done].set;
                    for (g2, group2) in groups.iter().enumerate() {
                        if group2.set != set || present.contains(&g2) {
                            continue;
                        }
                        let match_h = all
                            .iter()
                            .find(|(h2, _)| h2.group == g2 && h2.atoms == atoms_done)
                            .or_else(|| all.iter().find(|(h2, _)| h2.group == g2 && h2.atoms.len() == size));
                        if let Some((h2, _)) = match_h {
                            out.push(h2.clone());
                            present.insert(g2);
                        }
                    }
                }
            }
        };
        while bare.contains(&true) {
            let counts: Vec<usize> = all.iter().map(|(_, states)| states.iter().map(|s| s.count_ones() as usize).sum()).collect();
            let prio_most = if size > 0 {
                all.iter()
                    .zip(&counts)
                    .filter(|((h, _), _)| h.atoms.iter().all(|&a| a < groups[h.group].priority))
                    .map(|(_, count)| *count)
                    .max()
                    .unwrap_or(0)
            } else {
                0
            };
            let best = if prio_most > 0 {
                all.iter().zip(&counts).position(|((h, _), count)| {
                    *count == prio_most && h.atoms.iter().all(|&a| a < groups[h.group].priority)
                })
            } else {
                if size > 0 && !recv_candidates.is_empty() {
                    let all_recv_covered = bare
                        .iter()
                        .enumerate()
                        .filter(|(_, &b)| b)
                        .all(|(n, _)| recv_candidates.iter().any(|(_, states)| states.contains(&n)));
                    if all_recv_covered {
                        complete_siblings(&mut out, &all);
                        break 'sizes;
                    }
                }
                let Some(most) = counts.iter().copied().max().filter(|most| *most > 0) else { break };
                counts.iter().position(|count| *count == most)
            };
            let Some(best) = best else { break };
            let now = all[best].1.clone();
            (0..bare.len()).filter(|n| now[n / 64] >> (n % 64) & 1 == 1).for_each(|n| bare[n] = false);
            all.iter_mut().for_each(|(_, states)| states.iter_mut().zip(&now).for_each(|(s, now)| *s &= !now));
            out.push(all[best].0.clone());
            if !bare.contains(&true) {
                complete_siblings(&mut out, &all);
                return Some((out, recv_out));
            }
        }
    }
    while bare.contains(&true) {
        recv_candidates.iter_mut().for_each(|(_, states)| states.retain(|n| bare[*n]));
        let Some(most) = recv_candidates.iter().map(|a| a.1.len()).max().filter(|most| *most > 0) else { break };
        let Some(best) = recv_candidates.iter().position(|a| a.1.len() == most) else { break };
        recv_candidates[best].1.iter().for_each(|n| bare[*n] = false);
        recv_out.push(recv_candidates[best].0.clone());
        if !bare.contains(&true) {
            let fams: BTreeSet<usize> = recv_out.iter().map(|rh| rh.family).collect();
            for rh in valid_recv {
                if fams.contains(&rh.family) && !recv_out.iter().any(|x| (x.receiver, x.sender, x.family) == (rh.receiver, rh.sender, rh.family)) {
                    recv_out.push(rh);
                }
            }
            return Some((out, recv_out));
        }
    }
    None
}

/// The slots that would be helpers in each state if each process at each state were a place of its own.
/// Places that many share ask for more, so no others are helpers of any size.
fn helpable(sample: &Sample, left: &[&Edge], moves: &[Vec<bool>]) -> Vec<Vec<bool>> {
    let mut good: Vec<Vec<bool>> = sample.able.iter().zip(moves).zip(&sample.whole).map(|((able, moves), whole)| able.iter().zip(moves).map(|(able, moves)| *able && !(*whole && *moves)).collect()).collect();
    #[cfg(test)]
    let mut same = super::super::is_blind();
    #[cfg(not(test))]
    let mut same = false;
    while !same {
        same = true;
        // What fails at a state fails before it, and most steps lead to a later state.
        for e in left.iter().rev() {
            for k in (0..good[e.from].len()).filter(|k| *k != e.slot) {
                if good[e.from][k] && !good[e.to][k] {
                    good[e.from][k] = false;
                    same = false;
                }
            }
        }
    }
    good
}

/// What the able processes of a group do while they wait for their turn, by the kinds of [`Stand`].
struct Goes {
    /// The kind of each process that is able, in every state.
    at: Vec<u32>,
    /// Whether every process of a kind would be a helper by itself, see [`helpable`].
    able: Vec<bool>,
    /// Whether every step of some process of a kind lowers the measure.
    lowers: Vec<bool>,
    /// The kinds that a step of another process leads from and to.
    leads: Vec<(u32, u32)>,
}

impl Goes {
    fn new(slots: &[usize], stand: &Stand, sample: &Sample, left: &[&Edge], moves: &[Vec<bool>], able: &[Vec<bool>]) -> Goes {
        let count = slots.len();
        let mut goes = Goes { at: stand.here.clone(), able: vec![true; stand.kinds.len()], lowers: vec![false; stand.kinds.len()], leads: Vec::new() };
        for n in 0..able.len() {
            for (slot, kind) in slots.iter().zip(&mut goes.at[n * count..]).filter(|(_, kind)| **kind != NOBODY) {
                if !sample.able[n][*slot] {
                    *kind = NOBODY;
                    continue;
                }
                goes.able[*kind as usize] &= able[n][*slot];
                goes.lowers[*kind as usize] |= sample.whole[n] && !moves[n][*slot];
            }
        }
        let mut leads = HashSet::new();
        for e in left {
            for (k, _) in slots.iter().enumerate().filter(|(_, slot)| **slot != e.slot) {
                let (here, there) = (goes.at[e.from * count + k], goes.at[e.to * count + k]);
                // Where a process is able to help, it still is after the step.
                if here != there && here != NOBODY && there != NOBODY && goes.able[here as usize] {
                    leads.insert((here, there));
                }
            }
        }
        goes.leads = leads.into_iter().collect();
        goes
    }

    /// The places at which every able process of the group lowers the measure by its next step, and
    /// stays at such a place and able until something lowers it. At those in `banned` none does.
    fn steady(&self, stand: &Stand, atoms: &[usize], banned: &[u64]) -> Vec<bool> {
        let (places, at) = (stand.places(atoms), stand.kinds(atoms));
        let (mut good, mut bad) = (vec![false; places], vec![false; places]);
        bad.iter_mut().enumerate().for_each(|(p, bad)| *bad = banned.contains(&stand.place(atoms, p).0));
        for (kind, at) in at.iter().enumerate() {
            good[*at as usize] |= self.lowers[kind];
            bad[*at as usize] |= !self.able[kind];
        }
        good.iter_mut().zip(&bad).for_each(|(good, bad)| *good &= !bad);
        // The solver alone then tells a helper that does not stay one.
        #[cfg(test)]
        let mut same = super::super::is_blind();
        #[cfg(not(test))]
        let mut same = false;
        while !same {
            same = true;
            for (here, there) in &self.leads {
                let (here, there) = (at[*here as usize] as usize, at[*there as usize] as usize);
                if good[here] && !good[there] {
                    good[here] = false;
                    same = false;
                }
            }
        }
        good
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_measure_reads_back_as_it_was_written_and_nothing_else_does() {
        let group = |atoms: &[T]| Group { set: 0, slots: vec![0], atoms: atoms.iter().map(|t| vec![*t]).collect(), priority: 0 };
        // The comparisons that count are the last two of three.
        let (every, groups) = ([group(&[5, 6, 7]), group(&[8])], [group(&[6, 7]), group(&[8])]);
        let words = [Counter { word: 3, slot: None, tier: 0 }, Counter { word: 4, slot: Some(0), tier: 0 }];
        let levels = [
            Level::Word(4, Some((0, BTreeSet::from([2, 9])))),
            Level::Table(Table { group: 0, atoms: vec![0, 1], ranks: BTreeMap::from([((1, 0), 4), ((1, 3), 0)]) }),
            Level::Word(3, None),
            Level::Clean(1),
        ];
        let helpers = [Helpers { group: 1, atoms: vec![0], places: BTreeSet::from([(0, 1), (7, 0)]) }];
        let receives = [ReceiveHelper { receiver: 1, sender: 0, family: 2, return_ranks: BTreeMap::from([(3, 0), (4, 1)]) }];
        let needed = written(&levels, &helpers, &receives, &groups, &every, &words).unwrap();
        let (l, h, r) = read(&needed, &every, &words, 2).unwrap();
        let said = format!("{levels:?}{helpers:?}{receives:?}").replacen("atoms: [0, 1]", "atoms: [1, 2]", 1);
        assert_eq!(format!("{l:?}{h:?}{r:?}"), said);
        assert!(read(&needed, &every, &words, 1).is_none() && read(&needed, &every, &words[..1], 2).is_none() && read(&needed, &groups[..1], &words, 2).is_none());
        let places = &needed.parts[0].places;
        let of = |places: Vec<u32>| Needed { parts: vec![Part { way: 0, places }] };
        for k in 0..places.len() {
            assert!(read(&of(places[..k].to_vec()), &every, &words, 2).is_none(), "{k}");
            let far: Vec<u32> = places.iter().enumerate().map(|(n, p)| if n < k { *p } else { p + 70_000 }).collect();
            let _ = read(&of(far), &every, &words, 2);
        }
        assert!(read(&of([places.clone(), vec![places[places.len() - 1] + 1]].concat()), &every, &words, 2).is_none());
        assert!(read(&Needed::default(), &every, &words, 2).is_none());
    }

    #[test]
    fn a_cycle_counts_as_one_place() {
        assert_eq!(heights(5, &[vec![1], vec![2], vec![1, 3], vec![], vec![0]]), [2, 1, 1, 0, 3]);
    }
}
