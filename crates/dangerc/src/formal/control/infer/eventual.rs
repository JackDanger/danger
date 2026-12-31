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
use super::super::saved::written::hidden;
use super::super::solver::{Halt, Verdict};
use super::super::steps::{Transition, LATE};
use super::super::term::{Env, Known as _, Memo, Scalar, Set, Sort, Value, T};
use super::builtin::Known;
use super::{Keys, Overflow, Search};
use crate::formal::control::eval::Kind;

/// The states of one small instance that are looked at, and the steps of all of them.
const STATES: usize = 1200;
const EDGES: usize = 30_000;
/// How few states a test of the solver's part alone looks at.
#[cfg(test)]
const BLIND: [usize; 4] = [8, 16, 40, 160];
/// How often a step that draws a value is tried from one state.
const DRAWS: usize = 6;
/// The comparisons that tell the processes of one set apart, and those that are also tried in pairs.
const ATOMS: usize = 120;
const PAIRED: usize = 36;
const LEVELS: usize = 12;
/// How often a measure is learned again without what the solver refuted.
const TRIES: usize = 16;
const COUNTERS: usize = 400;
/// The numbers of the program that a word is compared with or measured from.
const NUMBERS: usize = 6;

/// The slots that a table treats alike.
struct Group {
    set: usize,
    slots: Vec<usize>,
    atoms: Vec<Vec<T>>,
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
struct Counter {
    word: T,
    slot: Option<usize>,
}

#[derive(Clone, Debug)]
enum Level {
    Word(T, Option<(usize, BTreeSet<u64>)>),
    Table(Table),
}

/// What identifies a level to one that the solver has refuted: a table by what it tells apart.
type Name = (Option<T>, usize, Vec<usize>);

impl Level {
    fn name(&self) -> Name {
        match self {
            Level::Word(t, _) => (Some(*t), 0, Vec::new()),
            Level::Table(table) => (None, table.group, table.atoms.clone()),
        }
    }
}

/// The levels that a step of the program may raise, and the helpers that it may stop, though no small
/// instance shows it.
#[derive(Default)]
struct Refuted {
    levels: BTreeSet<Name>,
    helpers: BTreeSet<(usize, Vec<usize>)>,
}

#[derive(Debug)]
enum Falls {
    Always,
    NoHelper,
    /// A step puts the answer off, for all that is shown of these levels and helpers.
    Lost { why: String, levels: Vec<usize>, helpers: Vec<usize> },
}

/// What a condition on a step is about.
#[derive(Clone, Copy)]
enum About {
    Level(usize),
    Helper(usize),
}

/// The processes of a group that are at one of these places and able to step are helpers.
#[derive(Clone, Debug)]
struct Helpers {
    group: usize,
    atoms: Vec<usize>,
    places: BTreeSet<Place>,
}

struct Edge {
    from: usize,
    to: usize,
    slot: usize,
}

/// The states of small instances in which an answer is due, and the steps between two of them.
struct Sample {
    /// Whether every step from here is among the edges.
    whole: Vec<bool>,
    /// Where each slot is, or nothing if there is no such process.
    at: Vec<Vec<Option<u64>>>,
    able: Vec<Vec<bool>>,
    edges: Vec<Edge>,
    /// What each counter says.
    words: Vec<Vec<u64>>,
    /// For each group, the places of its processes in every state.
    stand: Vec<Stand>,
}

/// Where the processes of a group are in every state, one state after the other.
#[derive(Default)]
struct Stand {
    /// The locations at which some process is.
    spots: Vec<u64>,
    /// The number of its location and the comparisons that hold there, for each slot.
    here: Vec<Option<(u32, u128)>>,
}

/// No process.
const NOBODY: u32 = u32::MAX;

impl Stand {
    fn new(slots: &[usize], at: &[Vec<Option<u64>>], says: &[Vec<Vec<bool>>]) -> Stand {
        let spots: BTreeSet<u64> = at.iter().flat_map(|at| slots.iter().filter_map(|s| at[*s])).collect();
        let spots: Vec<u64> = spots.into_iter().collect();
        let said = |all: &Vec<bool>| all.iter().enumerate().map(|(a, holds)| u128::from(*holds) << a).sum();
        let here = |(at, says): (&Vec<Option<u64>>, &Vec<Vec<bool>>)| -> Vec<_> {
            slots.iter().zip(says).map(|(s, says)| Some((spots.binary_search(&at[*s]?).ok()? as u32, said(says)))).collect()
        };
        let here = at.iter().zip(says).flat_map(here).collect();
        Stand { spots, here }
    }

    /// The number of each process's place as far as `atoms` tell places apart. It is below
    /// [`Stand::places`].
    fn numbers(&self, atoms: &[usize]) -> Vec<u32> {
        let place = |(at, says): (u32, u128)| (at << atoms.len()) + atoms.iter().enumerate().map(|(n, a)| ((says >> a & 1) as u32) << n).sum::<u32>();
        self.here.iter().map(|h| h.map_or(NOBODY, place)).collect()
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
        let fair = self.system.fair.clone();
        let able = self.able();
        let (mut groups, words) = self.compared();
        let Some(sample) = self.sample(&mut groups, &able, &words)? else { return Ok(Some("no small instance shows how the answer comes".to_owned())) };
        let waits_facts = self.waits_facts(known, overflow)?;
        if sample.at.is_empty() {
            let never = matches!(self.falls(known, overflow, &groups, &able, (&[], &[]), &waits_facts)?, Falls::Always);
            return Ok((!never).then(|| "no small run asks for an answer".to_owned()));
        }
        let mut last = "in small instances no simple measure falls until the answer comes".to_owned();
        let mut tried: HashSet<String> = HashSet::new();
        let mut refuted = Refuted::default();
        for sizes in [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)] {
            for _ in 0..TRIES {
                let Some((levels, helpers)) = measure(&groups, &sample, &words, &fair, sizes, &refuted) else { break };
                if !tried.insert(format!("{levels:?}{helpers:?}")) {
                    break;
                }
                let answer = self.falls(known, overflow, &groups, &able, (&levels, &helpers), &waits_facts)?;
                match answer {
                    Falls::Always => return Ok(None),
                    Falls::NoHelper => {
                        last = "nothing shows that some process can go on that brings the answer nearer".to_owned();
                        for h in &helpers {
                            if h.atoms.len() < 2 && !groups[h.group].atoms.is_empty() {
                                refuted.helpers.insert((h.group, h.atoms.clone()));
                            }
                        }
                        break;
                    }
                    Falls::Lost { why, levels: grows, helpers: stops } => {
                        last = why;
                        refuted.levels.extend(grows.iter().map(|k| levels[*k].name()));
                        refuted.helpers.extend(stops.iter().map(|k| (helpers[*k].group, helpers[*k].atoms.clone())));
                    }
                }
            }
        }
        Ok(Some(last))
    }

    /// For each slot, whether its process can step.
    fn able(&mut self) -> Vec<T> {
        let system = self.system;
        let state = view(&self.terms, &system.state);
        let mut mine: Set = leaves(&state, &state, &system.state).into_iter().flatten().collect();
        mine.extend(system.params.iter().map(|p| p.1));
        mine.extend(system.state.slots.iter().flat_map(|s| [s.index, s.exists]));
        let mut out = Vec::new();
        for slot in 0..system.state.slots.len() {
            let set = system.state.slots[slot].set;
            let mut any = Vec::new();
            for stop in system.stops.iter().filter(|s| s.slot == slot) {
                let location = &system.locations[set][stop.from];
                if let Some((defers, timeout)) = location.receive() {
                    let ready = self.receive_able(slot, defers, timeout, location.line);
                    let parts: Vec<T> = stop.here.iter().copied().chain([ready]).collect();
                    any.push(self.terms.and(&parts));
                } else if self.terms.constants(&[stop.enabled]).iter().all(|t| mine.contains(t)) {
                    // What a step draws may differ from one moment to the next.
                    let parts: Vec<T> = stop.here.iter().copied().chain([stop.enabled]).collect();
                    any.push(self.terms.and(&parts));
                }
            }
            out.push(self.terms.or(&any));
        }
        out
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
                None => groups.push(Group { set: slot.set, slots: vec![k], atoms: Vec::new() }),
            }
        }
        let steps: Vec<T> = system.transitions.iter().flat_map(|t| t.when.iter().copied().chain([t.next.slots[t.slot].pc])).collect();
        let numbers: Vec<(u32, u64)> = self.terms.numbers(&steps).into_iter().filter(|(w, _)| *w != 16).take(NUMBERS).collect();
        let plain = |name: &str| !name.starts_with("__") && !name.contains(".unwrap");
        let mut shared: Vec<(T, Shape)> = state.globals.iter().filter(|(n, _)| !hidden(system, n) && plain(n)).map(|(_, l)| *l).collect();
        let shaped = |terms: &super::Terms, t: T| (t, Shape::Int(terms.width(t), false));
        shared.extend(system.params.iter().filter(|(n, ..)| n != super::super::response::ME).map(|p| shaped(&self.terms, p.1)));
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
            }
        }
        // The processes that there is one of say as much to the others as shared state does.
        let single: Vec<usize> = groups.iter().filter(|g| g.slots.len() == 1).map(|g| g.slots[0]).collect();
        let own: Vec<Vec<(T, Shape)>> = (0..state.slots.len()).map(|k| self.own(&state, k)).collect();
        let counts = |all: &[(T, Shape)], slot: Option<usize>| -> Vec<Counter> { all.iter().filter(|(_, s)| matches!(s, Shape::Int(_, false))).map(|(word, _)| Counter { word: *word, slot }).collect() };
        let mut more = Vec::new();
        let mut words = counts(&shared, None);
        words.extend(single.iter().flat_map(|k| counts(&own[*k], Some(*k))));
        for a in 0..words.len() {
            let width = self.terms.width(words[a].word);
            let others: Vec<(T, Option<usize>)> = words.iter().enumerate().filter(|(b, _)| *b != a).map(|(_, w)| (w.word, w.slot)).collect();
            let fixed: Vec<(T, Option<usize>)> = numbers.iter().filter(|(w, n)| *w == width && *n > 0).map(|(w, n)| (self.terms.bv(*w, *n), None)).collect();
            for (other, slot) in others.into_iter().chain(fixed) {
                if self.terms.width(other) == width {
                    let word = self.terms.bin("bvsub", other, words[a].word);
                    more.push(Counter { word, slot: words[a].slot.or(slot) });
                }
            }
        }
        words.append(&mut more);
        words.truncate(COUNTERS);
        for group in &mut groups {
            // Put boolean flags (own, shared, mailbox) first so they stay within PAIRED.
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
                let mut others: Vec<Vec<(T, Shape)>> = Vec::new();
                let outside = shared.iter().copied().chain(single.iter().filter(|k| !group.slots.contains(k)).flat_map(|k| own[*k].iter().copied()));
                others.extend(outside.map(|w| vec![w; group.slots.len()]));
                for (w, n) in &numbers {
                    let n = self.terms.bv(*w, *n);
                    others.push(vec![(n, Shape::Int(*w, false)); group.slots.len()]);
                }
                others.extend((0..own[group.slots[0]].len()).filter(|b| *b > a).map(|b| group.slots.iter().map(|k| own[*k][b]).collect()));
                for other in others.into_iter().filter(|o| matches!((o[0].1, shape), (Shape::Int(w, _), Shape::Int(v, false)) if w == v)) {
                    let pairs: Vec<(T, T)> = group.slots.iter().zip(&other).map(|(k, o)| (of(*k), o.0)).collect();
                    group.atoms.push(pairs.iter().map(|(a, b)| self.terms.eq(*a, *b)).collect());
                    group.atoms.push(pairs.iter().map(|(a, b)| self.terms.cmp("bvult", *a, *b)).collect());
                    group.atoms.push(pairs.iter().map(|(a, b)| self.terms.cmp("bvult", *b, *a)).collect());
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

    /// What one process has to itself: its locals, its index, and the cells of shared arrays that these
    /// name.
    fn own(&mut self, state: &View, k: usize) -> Vec<(T, Shape)> {
        let index = self.system.state.slots[k].index;
        let locals = state.slots[k].locals.iter().filter(|(n, l)| {
            !n.starts_with("__") && (!n.contains(".unwrap") || l.1 == Shape::Bool) && l.0 != index
        });
        let mut out: Vec<(T, Shape)> = locals.map(|(_, l)| *l).collect();
        let named = self.system.world.procs[self.system.state.slots[k].set].domain.is_some();
        let mut at: Vec<T> = out.iter().filter(|(_, s)| *s == Shape::Int(64, false)).map(|(t, _)| *t).collect();
        if named {
            out.push((index, Shape::Int(64, false)));
            at.insert(0, index);
        }
        let system = self.system;
        for (array, shape) in state.whole().iter().filter(|(n, _)| !hidden(system, n)).map(|(_, l)| *l).collect::<Vec<_>>() {
            for at in &at {
                out.push((self.terms.select(array, *at), shape));
            }
        }
        out
    }

    /// Every state of small instances in which an answer is due.
    fn sample(&mut self, groups: &mut [Group], able: &[T], words: &[Counter]) -> Result<Option<Sample>, Halt> {
        let system = self.system;
        let now = view(&self.terms, &system.state);
        let Some(due) = now.globals.get(LATE).map(|l| l.0) else { return Ok(None) };
        let every = || system.transitions.iter().chain(&system.mirrored);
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
        let mut out = Sample { whole: Vec::new(), at: Vec::new(), able: Vec::new(), edges: Vec::new(), words: Vec::new(), stand: Vec::new() };
        let mut says: Vec<Vec<Vec<Vec<bool>>>> = groups.iter().map(|_| Vec::new()).collect();
        let me = system.world.me.as_ref().map(|m| m.0);
        let mut memo = Memo::new(terms.len());
        let most = STATES;
        #[cfg(test)]
        let most = if super::super::is_blind() { BLIND[terms.len() % BLIND.len()] } else { most };
        for (more, role) in [(0, 0), (0, 1), (1, 1), (1, 0), (0, 2), (1, 2)] {
            if role > 0 && me.is_none() && more == 0 {
                continue;
            }
            let mut fixed = Env::default();
            for (name, t, given) in system.params.iter().filter(|(_, t, _)| Some(*t) != me) {
                let Some(v) = given.filter(|v| *v < u64::MAX - 1 || name.is_empty()) else { return Ok(None) };
                fixed.insert(*t, Value::Word(v + more));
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
            let mut keep = |out: &mut Sample, memo: &mut Memo, pick: &mut dyn FnMut(Sort) -> Value| {
                if terms.word(due, memo, pick) == 0 {
                    return None;
                }
                let slot = |s: &super::super::eval::Slot, memo: &mut Memo, pick: &mut dyn FnMut(Sort) -> Value| (terms.word(s.exists, memo, pick) == 1).then(|| terms.word(s.pc, memo, pick));
                out.at.push(system.state.slots.iter().map(|s| slot(s, memo, pick)).collect());
                out.able.push(able.iter().map(|t| terms.word(*t, memo, pick) == 1).collect());
                out.words.push(words.iter().map(|c| terms.word(c.word, memo, pick)).collect());
                out.whole.push(false);
                for (says, group) in says.iter_mut().zip(groups.iter()) {
                    says.push((0..group.slots.len()).map(|k| group.atoms.iter().map(|a| terms.word(a[k], memo, pick) == 1).collect()).collect());
                }
                Some(out.at.len() - 1)
            };
            let n = keep(&mut out, &mut memo, &mut pick);
            seen.insert(start, n);
            while let Some(state) = queue.pop_front() {
                let from = seen[&state];
                if seen.len() >= most || out.edges.len() >= EDGES {
                    break;
                }
                if let Some(from) = from {
                    out.whole[from] = true;
                }
                show(&state, &mut memo);
                let mark = memo.mark();
                for (step, after) in &steps {
                    if step.arrival.is_some() {
                        let arrivals = super::messages::arrivals(step, system, &memo, terms);
                        for arrival in arrivals {
                            memo.back(mark);
                            for (t, v) in arrival {
                                memo.put(t, Value::Word(v));
                            }
                            let mut choose = |s: Sort| pick(s);
                            let runs = step.when.iter().all(|t| terms.word(*t, &mut memo, &mut choose) == 1)
                                && !step.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut choose) == 1);
                            if runs {
                                let next: Vec<Option<Value>> = after.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut choose))).collect();
                                let to = match seen.get(&next) {
                                    Some(to) => *to,
                                    None => {
                                        let mut there = Memo::new(terms.len());
                                        show(&next, &mut there);
                                        let to = keep(&mut out, &mut there, &mut choose);
                                        seen.insert(next.clone(), to);
                                        queue.push_back(next);
                                        to
                                    }
                                };
                                if let (Some(from), Some(to)) = (from, to) {
                                    out.edges.push(Edge { from, to, slot: step.slot });
                                }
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
                        let runs = step.when.iter().all(|t| terms.word(*t, &mut memo, &mut choose) == 1) && !step.sites.iter().any(|s| s.kind.ends() && terms.word(s.when, &mut memo, &mut choose) == 1);
                        if runs {
                            let next: Vec<Option<Value>> = after.iter().map(|t| t.map(|t| terms.value(t, &mut memo, &mut choose))).collect();
                            let to = match seen.get(&next) {
                                Some(to) => *to,
                                None => {
                                    let mut there = Memo::new(terms.len());
                                    show(&next, &mut there);
                                    let to = keep(&mut out, &mut there, &mut choose);
                                    seen.insert(next.clone(), to);
                                    queue.push_back(next);
                                    to
                                }
                            };
                            if let (Some(from), Some(to)) = (from, to) {
                                out.edges.push(Edge { from, to, slot: step.slot });
                            }
                        }
                        if !drew {
                            break;
                        }
                    }
                }
                self.meter.charge(memo.work())?;
            }
        }
        for (says, group) in says.iter_mut().zip(groups) {
            distinct(says, group);
            out.stand.push(Stand::new(&group.slots, &out.at, says));
        }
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
            let mut given = step.when.clone();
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
            given.extend(self.around(&system.state, mover, known, &roots, overflow, &mut Keys::new())?);
            given.extend(self.around(&step.next, None, known, &roots, overflow, &mut Keys::new())?);
            let mut z3 = self.solver()?;
            let lost = self.unproved(&mut z3, &given, &[(0, p_next)]);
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
    fn falls(&mut self, known: &Known<'_>, overflow: Overflow, groups: &[Group], able: &[T], (levels, helpers): (&[Level], &[Helpers]), waits_facts: &[T]) -> Result<Falls, Halt> {
        let system = self.system;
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
        let mut numbers: Vec<Vec<(Option<usize>, T)>> = Vec::new();
        for level in levels {
            numbers.push(match level {
                Level::Word(t, None) => vec![(None, *t)],
                Level::Word(t, Some((slot, places))) => {
                    let any: Vec<T> = places.iter().map(|at| self.terms.bv(16, *at)).collect();
                    let any: Vec<T> = any.into_iter().map(|at| self.terms.eq(slots[*slot].pc, at)).collect();
                    let there = self.terms.or(&any);
                    let zero = self.terms.bv(self.terms.width(*t), 0);
                    vec![(None, self.terms.ite(there, *t, zero))]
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
                    all
                }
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
        let zero = self.terms.bv(64, 0);
        let answered = self.terms.eq(due, zero);
        let waits = self.terms.not(answered);
        if !self.helped(known, overflow, waits, waits_facts, &helps)? {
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
        let mine = |t: &&Transition| system.world.me.as_ref().is_some_and(|(me, _)| slots[t.slot].index == *me);
        for step in system.transitions.iter().chain(system.mirrored.iter().filter(mine)) {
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
            let mut given = step.when.clone();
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
            for (n, level) in numbers.iter().enumerate() {
                let mut falling = Vec::new();
                for (slot, before) in level {
                    let after = self.terms.moved(*before, &mut into);
                    let exists = slot.map_or_else(|| self.terms.bool(true), |s| slots[s].exists);
                    let less = self.terms.cmp("bvult", after, *before);
                    let most = self.terms.cmp("bvule", after, *before);
                    falling.push(self.terms.and(&[exists, less]));
                    let absent = self.terms.not(exists);
                    let mut any = fell.clone();
                    any.extend([absent, most]);
                    wanted.push((About::Level(n), self.terms.or(&any)));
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
                    wanted.push((About::Helper(n), self.terms.or(&any)));
                }
            }
            let mut pre = system.state.clone();
            pre.slots[step.slot].pc = self.terms.bv(16, step.from as u64);
            wanted.retain(|(_, t)| self.terms.as_bool(*t) != Some(true));
            let roots: Vec<T> = given.iter().copied().chain(wanted.iter().map(|w| w.1)).collect();
            let mover = system.stops.iter().find(|s| (s.slot, s.from) == (step.slot, step.from));
            given.extend(self.around(&system.state, mover, known, &roots, overflow, &mut Keys::new())?);
            given.extend(self.around(&step.next, None, known, &roots, overflow, &mut Keys::new())?);
            let (about, wanted): (Vec<About>, Vec<T>) = wanted.into_iter().unzip();
            let wanted: Vec<(usize, T)> = wanted.into_iter().enumerate().collect();
            let mut z3 = self.solver()?;
            let lost = self.unproved(&mut z3, &given, &wanted);
            self.solvers.lock().unwrap().push(z3);
            let lost = lost?;
            if !lost.is_empty() {
                let set = slots[step.slot].set;
                let l = &system.locations[set][step.from];
                let why = format!("nothing shows that the step of `{}` at line {} (`{}`) does not put the answer off", system.world.procs[set].name, l.line, l.text);
                let of = |f: &dyn Fn(About) -> Option<usize>| lost.iter().filter_map(|k| f(about[*k])).collect::<BTreeSet<usize>>().into_iter().collect();
                let levels = of(&|a| if let About::Level(n) = a { Some(n) } else { None });
                let helpers = of(&|a| if let About::Helper(n) = a { Some(n) } else { None });
                return Ok(Falls::Lost { why, levels, helpers });
            }
        }
        Ok(Falls::Always)
    }

    /// Whether there is a helper in every state in which an answer is due.
    fn helped(&mut self, known: &Known<'_>, overflow: Overflow, waits: T, waits_facts: &[T], helps: &[Vec<(usize, T)>]) -> Result<bool, Halt> {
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
        for (_, helps) in helps.iter().flatten() {
            given.push(self.terms.not(*helps));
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
        for extra in self.arrangements(&state) {
            z3.reset()?;
            let mut declared = Set::default();
            let all: Vec<T> = given.iter().chain(&extra).copied().collect();
            self.assume(&mut z3, &all, &mut declared)?;
            let no = self.terms.bool(false);
            match self.refute(&mut z3, &[no], &mut declared) {
                Ok(Verdict::Unsat) => {
                    free = true;
                    break;
                }
                Ok(_) | Err(Halt::Work) => {}
                Err(halt) => return Err(halt),
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(free)
    }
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
    group.atoms = kept.iter().map(|a| group.atoms[*a].clone()).collect();
}

/// A measure that the sample allows, whose tables use up to `sizes.0` comparisons, with helpers that use
/// up to `sizes.1`.
fn measure(groups: &[Group], sample: &Sample, words: &[Counter], fair: &[bool], sizes: (usize, usize), refuted: &Refuted) -> Option<(Vec<Level>, Vec<Helpers>)> {
    let mut left: Vec<&Edge> = sample.edges.iter().collect();
    let mut levels = Vec::new();
    loop {
        if let Some(helpers) = helpers(groups, sample, fair, &left, sizes.1, refuted) {
            return Some((levels, helpers));
        }
        if levels.len() == LEVELS {
            return None;
        }
        let mut best: Option<(usize, Level, Vec<bool>)> = None;
        for size in 0..=sizes.0 {
            for (g, group) in groups.iter().enumerate() {
                for atoms in choices(group.atoms.len(), size).into_iter().filter(|a| !refuted.levels.contains(&(None, g, a.clone()))) {
                    let Some((table, falls)) = table(groups, sample, &left, g, atoms) else { continue };
                    let count = falls.iter().filter(|f| **f).count();
                    if best.as_ref().is_none_or(|b| b.0 < count) {
                        best = Some((count, Level::Table(table), falls));
                    }
                }
            }
            if best.is_some() {
                break;
            }
            if size == 0 {
                for (w, counter) in words.iter().enumerate().filter(|(_, c)| !refuted.levels.contains(&(Some(c.word), 0, Vec::new()))) {
                    let Some((places, falls)) = counted(sample, &left, w, counter.slot) else { continue };
                    let count = falls.iter().filter(|f| **f).count();
                    if count > 0 && best.as_ref().is_none_or(|b| b.0 < count) {
                        best = Some((count, Level::Word(counter.word, counter.slot.map(|s| (s, places))), falls));
                    }
                }
                if best.is_some() {
                    break;
                }
            }
        }
        let (_, level, falls) = best?;
        let mut falls = falls.into_iter();
        left.retain(|_| falls.next() == Some(false));
        levels.push(level);
    }
}

/// The places of its owner at which a counter never grows, coming from another place counting as from
/// nothing, and which of the steps in `left` lower it.
fn counted(sample: &Sample, left: &[&Edge], word: usize, slot: Option<usize>) -> Option<(BTreeSet<u64>, Vec<bool>)> {
    let at = |n: usize| slot.map_or(Some(0), |s| sample.at[n][s]);
    let mut places: BTreeSet<u64> = left.iter().flat_map(|e| [at(e.from), at(e.to)]).flatten().collect();
    let says = |places: &BTreeSet<u64>, n: usize| if at(n).is_some_and(|at| places.contains(&at)) { sample.words[n][word] } else { 0 };
    loop {
        let grows = left.iter().find(|e| says(&places, e.to) > says(&places, e.from));
        let Some(edge) = grows else { break };
        if slot.is_none() || !at(edge.to).is_some_and(|at| places.remove(&at)) {
            return None;
        }
    }
    let falls = left.iter().map(|e| says(&places, e.to) < says(&places, e.from)).collect();
    Some((places, falls))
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
fn helpers(groups: &[Group], sample: &Sample, fair: &[bool], left: &[&Edge], size: usize, refuted: &Refuted) -> Option<Vec<Helpers>> {
    let mut bare: Vec<bool> = sample.whole.clone();
    let mut out = Vec::new();
    let mut moves: Vec<Vec<bool>> = sample.able.iter().map(|a| vec![false; a.len()]).collect();
    left.iter().for_each(|e| moves[e.from][e.slot] = true);
    if !helpable(groups, sample, fair, left, &moves) {
        return None;
    }
    for size in 0..=size {
        // Those of each choice, with the states that have one. More helpers change neither.
        let mut all: Vec<(Helpers, Vec<usize>)> = Vec::new();
        for (g, group) in groups.iter().enumerate().filter(|(_, g)| fair[g.set]) {
            for atoms in choices(group.atoms.len(), size).into_iter().filter(|a| !refuted.helpers.contains(&(g, a.clone()))) {
                let (stand, slots) = (&sample.stand[g], group.slots.len());
                let mut at = stand.numbers(&atoms);
                for (n, able) in sample.able.iter().enumerate() {
                    group.slots.iter().zip(&mut at[n * slots..]).filter(|(s, _)| !able[**s]).for_each(|(_, at)| *at = NOBODY);
                }
                let good = steady(&group.slots, sample, left, &moves, &at, stand.places(&atoms));
                let helped = |n: &usize| bare[*n] && at[n * slots..][..slots].iter().any(|at| *at != NOBODY && good[*at as usize]);
                let states: Vec<usize> = (0..bare.len()).filter(helped).collect();
                if !states.is_empty() {
                    let places = (0..good.len()).filter(|n| good[*n]).map(|n| stand.place(&atoms, n)).collect();
                    all.push((Helpers { group: g, atoms, places }, states));
                }
            }
        }
        while bare.contains(&true) {
            all.iter_mut().for_each(|(_, states)| states.retain(|n| bare[*n]));
            // The first of those that help most.
            let Some(most) = all.iter().map(|a| a.1.len()).max().filter(|most| *most > 0) else { break };
            let Some(best) = all.iter().position(|a| a.1.len() == most) else { break };
            all[best].1.iter().for_each(|n| bare[*n] = false);
            out.push(all[best].0.clone());
            if !bare.contains(&true) {
                return Some(out);
            }
        }
    }
    None
}

/// Whether each state would have a helper if each process at each state were a place of its own. Places
/// that many share ask for more, so otherwise there are no helpers of any size.
fn helpable(groups: &[Group], sample: &Sample, fair: &[bool], left: &[&Edge], moves: &[Vec<bool>]) -> bool {
    let mut good: Vec<Vec<bool>> = sample.able.iter().zip(moves).zip(&sample.whole).map(|((able, moves), whole)| able.iter().zip(moves).map(|(able, moves)| *able && !(*whole && *moves)).collect()).collect();
    #[cfg(test)]
    let mut same = super::super::is_blind();
    #[cfg(not(test))]
    let mut same = false;
    while !same {
        same = true;
        for e in left {
            for k in (0..good[e.from].len()).filter(|k| *k != e.slot) {
                if good[e.from][k] && !good[e.to][k] {
                    good[e.from][k] = false;
                    same = false;
                }
            }
        }
    }
    let helped = |n: usize| groups.iter().filter(|g| fair[g.set]).flat_map(|g| &g.slots).any(|k| good[n][*k]);
    (0..good.len()).all(|n| !sample.whole[n] || helped(n))
}

/// The places at which every able process of the group lowers the measure by its next step, and stays at
/// such a place and able until something lowers it. `at` has the place of each process that is able.
fn steady(slots: &[usize], sample: &Sample, left: &[&Edge], moves: &[Vec<bool>], at: &[u32], places: usize) -> Vec<bool> {
    let (mut good, mut bad) = (vec![false; places], vec![false; places]);
    for (n, moves) in moves.iter().enumerate().filter(|(n, _)| sample.whole[*n]) {
        for (slot, at) in slots.iter().zip(&at[n * slots.len()..]).filter(|(_, at)| **at != NOBODY) {
            if moves[*slot] { bad[*at as usize] = true } else { good[*at as usize] = true };
        }
    }
    good.iter_mut().zip(&bad).for_each(|(good, bad)| *good &= !bad);
    // The solver alone then tells a helper that does not stay one.
    #[cfg(test)]
    if super::super::is_blind() {
        return good;
    }
    let is = |good: &[bool], at: u32| at != NOBODY && good[at as usize];
    loop {
        let mut same = true;
        for e in left {
            for (k, _) in slots.iter().enumerate().filter(|(_, slot)| **slot != e.slot) {
                let (here, there) = (at[e.from * slots.len() + k], at[e.to * slots.len() + k]);
                if is(&good, here) && !is(&good, there) {
                    good[here as usize] = false;
                    same = false;
                }
            }
        }
        if same {
            return good;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::heights;

    #[test]
    fn a_cycle_counts_as_one_place() {
        assert_eq!(heights(5, &[vec![1], vec![2], vec![1, 3], vec![], vec![0]]), [2, 1, 1, 0, 3]);
    }
}
