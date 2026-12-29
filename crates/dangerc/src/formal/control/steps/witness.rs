//! State the engine adds to the program to say which process another one waits for.
//!
//! "Some process holds the lock" ranges over a set of any size, which no fact about a few
//! arbitrary processes can state. So each step records who took it: a pointer to the last process
//! that changed a word, or that took a value from a counter. A count of the processes between
//! two counters bounds their distance. None of it can change what the program does.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::super::eval::{Eval, State, Val, World};
use super::super::sets::Filter;
use super::super::syntax::Result;
use super::super::term::{Scalar, Sort, Terms, T};
use super::late::Late;
use super::{element, held, Head, Location, Locks, Term};
use crate::ast::{FetchOp, Op, Program, SharedKind};

/// Starts the name of everything here, which no source name can.
const MARK: char = '~';
/// The local that holds a process's own index.
pub const INDEX: &str = "~index";
const LITERALS: usize = 8;
const POINTERS: usize = 8;
const COUNTS: usize = 6;
const LINES: usize = 2;
/// At most how many places that a step writes to are looked at for each count.
const PLACES: usize = 4;

pub fn ghostly(name: &str) -> bool {
    name.starts_with(MARK)
}

/// Processes of each set that are at certain locations: as many as `up` is ahead of `down`.
#[derive(Clone, Debug)]
pub struct Count {
    pub up: Option<String>,
    pub down: Option<String>,
    pub scale: u64,
    /// The locations, for each set that the count covers.
    pub within: BTreeMap<usize, BTreeSet<u64>>,
}

/// The last process to do something to `word`.
#[derive(Clone, Debug)]
pub struct Pointer {
    pub word: String,
    /// It took the value named by [`Pointer::pick`]. Otherwise it changed the word.
    pub took: bool,
    /// The array of locks of which `word` says whether the one at [`Pointer::pick`] is taken.
    pub array: Option<String>,
}

/// The word that says whether the lock of `array` at an arbitrary index is taken.
fn picked(array: &str) -> String {
    format!("{MARK}one of {array}")
}

impl Pointer {
    fn name(&self) -> String {
        format!("{MARK}{} {}", if self.took { "took" } else { "wrote" }, self.word)
    }

    /// The index of the process.
    pub fn index(&self) -> String {
        self.name()
    }

    /// Whether there is such a process, and it is of this set.
    pub fn of(&self, set: usize) -> String {
        format!("{} in {set}", self.name())
    }

    /// An arbitrary value that never changes, so a fact about it holds of every value.
    pub fn pick(&self) -> String {
        format!("{MARK}pick {}", self.word)
    }
}

/// What holds of a count if a question about the processes shown has no answer. They stand for any
/// others, so what none of them can do none of the set does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Side {
    pub unless: T,
    pub gives: T,
}

/// What the counts of a step are known to do.
#[derive(Clone, Debug, Default)]
pub struct Tallied {
    /// What holds whatever the claims say.
    pub bounds: Vec<T>,
    /// Of each of these, the first whose question has no answer is worth knowing.
    pub sides: Vec<Vec<Side>>,
}

#[derive(Default)]
pub struct Witnesses {
    /// The numbers that the program mentions, smallest first.
    pub literals: Vec<u64>,
    pub counts: Vec<Count>,
    pub pointers: Vec<Pointer>,
    /// A word that steps only raise by one, and one that is waited for and moves in another way. The
    /// values from the second up to the first belong to processes that may still wait.
    pub lines: Vec<(String, String)>,
    /// The local in which each set keeps a value it took from a word.
    pub takes: Vec<(usize, String, String)>,
    /// Counts of the processes of a set that pass a filter on their locals (and optionally globals).
    pub passing: Vec<(usize, Filter)>,
    /// The words that steps only raise by one.
    raised: Vec<String>,
    sets: usize,
}

fn passing_name(count: usize) -> String {
    format!("{MARK}passing {count}")
}

pub fn count_name(count: usize, set: usize) -> String {
    format!("{MARK}count {count} in {set}")
}

/// For each location a process can reach, the ones its step can end at. A branch that the selected
/// variants decide has one side.
pub type Graph = BTreeMap<u64, BTreeSet<u64>>;

pub fn graph(world: &World, terms: &mut Terms, locations: &[Location<'_>], late: &Late<'_>) -> Graph {
    let (mut out, mut open) = (Graph::new(), vec![0]);
    while let Some(from) = open.pop() {
        if from == locations.len() || out.contains_key(&(from as u64)) {
            continue;
        }
        let (mut ends, mut seen, mut inner) = (BTreeSet::new(), BTreeSet::new(), vec![(from, Vec::new())]);
        while let Some((at, mut left)) = inner.pop() {
            left.extend(late.defers(&locations[at]));
            let next = match &locations[at].term {
                Term::Open => vec![],
                Term::Done => vec![locations.len()],
                Term::Goto(to) => vec![*to],
                Term::Branch(cond, yes, no) => {
                    let known = Eval::new(world, terms, State::default()).tokens(cond, locations[at].line);
                    match known {
                        Ok(Val::Bool(t)) if terms.as_bool(t) == Some(true) => vec![*yes],
                        Ok(Val::Bool(t)) if terms.as_bool(t) == Some(false) => vec![*no],
                        _ => vec![*yes, *no],
                    }
                }
            };
            for to in next {
                if to == locations.len() || locations[to].boundary {
                    ends.extend(late.end(Some(to).filter(|to| *to < locations.len()), &left).map(|at| at.unwrap_or(locations.len()) as u64));
                } else if late.begins(&left) && seen.insert((to, left.clone())) {
                    inner.push((to, left.clone()));
                }
            }
        }
        open.extend(ends.iter().map(|to| *to as usize));
        out.insert(from as u64, ends);
    }
    out
}

/// The words that the processes of a set may read again and again, doing nothing else.
fn spun(locations: &[Location<'_>], graph: &Graph) -> BTreeSet<String> {
    let load = |at: &u64| match locations.get(*at as usize).map(|l| &l.head) {
        Some(Head::Op(Op::Load { place, .. }, _)) => Some(place),
        _ => None,
    };
    let again = |at: u64| {
        let (mut seen, mut open) = (BTreeSet::new(), vec![at]);
        while let Some(from) = open.pop() {
            for to in graph.get(&from).into_iter().flatten().filter(|to| load(to).is_some()) {
                if *to == at {
                    return true;
                }
                if seen.insert(*to) {
                    open.push(*to);
                }
            }
        }
        false
    };
    let words = graph.keys().filter_map(|at| Some((at, load(at)?)));
    words.filter(|(at, place)| place.index.is_none() && again(**at)).map(|(_, place)| place.name.clone()).collect()
}

/// What each location of a set adds to each word, when only constants are ever added.
type Effects = BTreeMap<u64, (String, i64)>;

fn effects(world: &World, terms: &mut Terms, locations: &[Location<'_>], graph: &Graph, words: &mut BTreeSet<&str>) -> Effects {
    let mut out = Effects::new();
    for (at, l) in locations.iter().enumerate().filter(|(at, _)| graph.contains_key(&(*at as u64))) {
        let Head::Op(Op::Fetch { place, kind: kind @ (FetchOp::Add | FetchOp::Sub), value, .. }, _) = &l.head else { continue };
        if place.index.is_some() {
            continue;
        }
        let by = match Eval::new(world, terms, State::default()).tokens(value, l.line) {
            Ok(Val::Lit(n, _)) => i32::try_from(n).ok(),
            Ok(Val::Int { t, .. }) => terms.as_bv(t).and_then(|n| i32::try_from(n).ok()),
            _ => None,
        };
        let Some(by) = by.map(i64::from) else {
            words.remove(place.name.as_str());
            continue;
        };
        out.insert(at as u64, (place.name.clone(), if *kind == FetchOp::Add { by } else { -by }));
    }
    out
}

/// The amount by which the words counted by `sign` have grown at each location, if that depends
/// on the location alone.
fn potential(graph: &Graph, effects: &Effects, sign: &dyn Fn(&str) -> i64) -> Option<BTreeMap<u64, i64>> {
    let mut out = BTreeMap::from([(0u64, 0i64)]);
    let mut open = VecDeque::from([0u64]);
    while let Some(at) = open.pop_front() {
        let Some(ends) = graph.get(&at) else { continue };
        let after = out[&at] + effects.get(&at).map_or(0, |(word, by)| sign(word) * by);
        for to in ends {
            match out.get(to) {
                Some(known) if *known != after => return None,
                Some(_) => {}
                None => {
                    out.insert(*to, after);
                    open.push_back(*to);
                }
            }
        }
    }
    Some(out)
}

impl Witnesses {
    /// The width of the narrowest counter, if more processes could wait than it can tell apart.
    pub fn narrow(&self, world: &World, terms: &Terms, state: &State) -> Option<u32> {
        let counts = self.counts.iter().filter(|c| c.within.keys().any(|set| terms.as_bv(world.procs[*set].hi).is_none()));
        let words = counts.flat_map(|c| c.up.iter().chain(&c.down));
        let widths = words.filter_map(|w| match state.globals.get(w) {
            Some(Val::Int { t, .. }) => Some(terms.width(*t)),
            _ => None,
        });
        widths.min().filter(|w| *w < 64)
    }

    pub fn plan(program: &Program, world: &World, locations: &[Vec<Location<'_>>], graphs: &[Graph], init: &State, terms: &mut Terms, spins: bool) -> Self {
        let mut out = Witnesses { sets: world.procs.len(), literals: literals(program), ..Witnesses::default() };
        out.count(program, world, locations, graphs, init, terms);
        let mut waited: BTreeSet<String> = BTreeSet::new();
        let mut long: BTreeSet<String> = BTreeSet::new();
        for l in locations.iter().flatten() {
            match &l.head {
                Head::Lock { .. } => {
                    let Some(guard) = l.guards.last() else { continue };
                    match Locks::of(init, &guard.lock) {
                        Some(Locks::Each(each)) => waited.extend((0..each.len()).map(|k| held(&element(&guard.lock, k)))),
                        Some(Locks::Long { .. }) => drop(long.insert(guard.lock.clone())),
                        _ => drop(waited.insert(held(&guard.lock))),
                    }
                }
                Head::Op(Op::Load { place, until: Some(_), .. }, _) if place.index.is_none() => drop(waited.insert(place.name.clone())),
                _ => {}
            }
        }
        if spins {
            waited.extend(locations.iter().zip(graphs).flat_map(|(all, graph)| spun(all, graph)));
        }
        waited.retain(|w| matches!(init.globals.get(w), Some(Val::Int { .. } | Val::Bool(_))));
        let kind = |w: &String| match init.globals.get(w) {
            Some(Val::Int { signed: false, t }) => Some(terms.width(*t)),
            _ => None,
        };
        let mut ups: Vec<&String> = out.counts.iter().filter(|c| c.down.is_none() && c.scale == 1).filter_map(|c| c.up.as_ref()).collect();
        if spins {
            ups.extend(out.raised.iter().filter(|w| !ups.contains(w)).collect::<Vec<_>>());
        }
        for up in ups {
            let paired = |w: &String| out.counts.iter().any(|c| c.up.as_ref() == Some(up) && c.down.as_ref() == Some(w));
            let moves = waited.iter().filter(|w| *w != up && kind(w).is_some() && kind(w) == kind(up) && !paired(w));
            out.lines.extend(moves.map(|w| (up.clone(), w.clone())));
        }
        out.lines.truncate(LINES);
        let paired = out.counts.iter().filter(|c| c.down.is_some()).filter_map(|c| c.up.clone());
        let taken: BTreeSet<String> = paired.chain(out.lines.iter().map(|(up, _)| up.clone())).collect();
        for (set, l) in locations.iter().enumerate().flat_map(|(set, all)| all.iter().map(move |l| (set, l))) {
            if let Head::Op(Op::Fetch { place, .. }, Some(local)) = &l.head {
                if taken.contains(&place.name) && !out.takes.iter().any(|t| (t.0, &t.1, &t.2) == (set, &place.name, local)) {
                    out.takes.push((set, place.name.clone(), local.clone()));
                }
            }
        }
        out.pointers.extend(taken.into_iter().map(|word| Pointer { word, took: true, array: None }));
        out.pointers.extend(long.into_iter().map(|array| Pointer { word: picked(&array), took: false, array: Some(array) }));
        out.pointers.extend(waited.into_iter().map(|word| Pointer { word, took: false, array: None }));
        out.pointers.truncate(POINTERS);
        out
    }

    fn count(&mut self, program: &Program, world: &World, locations: &[Vec<Location<'_>>], graphs: &[Graph], init: &State, terms: &mut Terms) {
        let mut words: BTreeSet<&str> = program
            .shared
            .iter()
            .filter(|s| matches!(&s.kind, SharedKind::Atomic { prim } if prim != "bool") && !world.weak.contains(&s.name))
            .map(|s| s.name.as_str())
            .collect();
        for (set, shape) in world.procs.iter().enumerate() {
            for at in graphs[set].keys() {
                let Head::Op(op, _) = &locations[set][*at as usize].head else { continue };
                let Some(place) = op.place() else { continue };
                let counts = shape.symbolic && matches!(op, Op::Fetch { kind: FetchOp::Add | FetchOp::Sub, .. });
                if !counts && !matches!(op, Op::Load { .. }) {
                    words.remove(place.name.as_str());
                }
            }
        }
        let mut all: BTreeMap<usize, Effects> = BTreeMap::new();
        for (set, shape) in world.procs.iter().enumerate().filter(|(_, shape)| shape.symbolic) {
            debug_assert!(shape.done as usize == locations[set].len());
            all.insert(set, effects(world, terms, &locations[set], &graphs[set], &mut words));
        }
        let changed: BTreeSet<&str> = all.values().flat_map(|e| e.values().map(|(w, _)| w.as_str())).filter(|w| words.contains(w)).collect();
        let by_one = |w: &&&str| all.values().flat_map(|e| e.values()).all(|(word, by)| word != **w || *by == 1);
        self.raised = changed.iter().filter(by_one).map(|w| (*w).to_owned()).collect();
        let kinds: BTreeMap<&str, _> = changed
            .iter()
            .filter_map(|w| match init.globals.get(*w) {
                Some(Val::Int { signed, t }) => Some((*w, (*signed, terms.width(*t)))),
                _ => None,
            })
            .collect();
        let mut pairs: Vec<(Option<&str>, Option<&str>)> = Vec::new();
        for a in &changed {
            pairs.extend([(Some(*a), None), (None, Some(*a))]);
            pairs.extend(changed.iter().filter(|b| b != &a && kinds.get(*a) == kinds.get(*b)).map(|b| (Some(*a), Some(*b))));
        }
        for (up, down) in pairs {
            let sign = |w: &str| i64::from(up == Some(w)) - i64::from(down == Some(w));
            let found: Option<BTreeMap<usize, BTreeMap<u64, i64>>> =
                all.iter().map(|(set, e)| Some((*set, potential(&graphs[*set], e, &sign)?))).collect();
            let Some(found) = found else { continue };
            let amounts: BTreeSet<i64> = found.values().flat_map(|p| p.values().copied()).filter(|n| *n != 0).collect();
            let (1, Some(scale @ 1..=4)) = (amounts.len(), amounts.first().copied()) else { continue };
            let within = found
                .into_iter()
                .map(|(set, p)| (set, p.into_iter().filter(|(_, n)| *n != 0).map(|(at, _)| at).collect::<BTreeSet<u64>>()))
                .filter(|(_, at)| !at.is_empty())
                .collect();
            self.counts.push(Count { up: up.map(str::to_owned), down: down.map(str::to_owned), scale: scale as u64, within });
        }
        self.counts.truncate(COUNTS);
    }

    /// Keeps a count of the processes of `set` at the places `within`, and names the word that has it.
    pub fn keep(&mut self, set: usize, within: BTreeSet<u64>) -> String {
        let known = self.counts.iter().position(|c| c.within.get(&set) == Some(&within));
        let k = known.unwrap_or_else(|| {
            self.counts.push(Count { up: None, down: None, scale: 1, within: BTreeMap::from([(set, within)]) });
            self.counts.len() - 1
        });
        count_name(k, set)
    }

    /// Keeps a count of the processes of `set` that pass `filter`, and names the word that has it.
    pub fn pass(&mut self, set: usize, filter: Filter) -> String {
        self.passing.push((set, filter));
        passing_name(self.passing.len() - 1)
    }

    /// State variables for kept counts whose filter reads globals (recounted with symbolic flip bounds).
    pub fn global_count_vars(&self, state: &State) -> Vec<T> {
        self.passing
            .iter()
            .enumerate()
            .filter(|(_, (_, f))| f.uses_globals)
            .filter_map(|(k, _)| match state.globals.get(&passing_name(k)) {
                Some(Val::Int { t, .. }) => Some(*t),
                _ => None,
            })
            .collect()
    }

    /// Gives the first state its witnesses: nobody has done anything yet.
    pub fn begin(&self, world: &World, terms: &mut Terms, init: &mut State) {
        let (none, zero) = (terms.bool(false), terms.bv(64, 0));
        for p in &self.pointers {
            init.globals.insert(p.index(), Val::Int { signed: false, t: zero });
            for set in 0..world.procs.len() {
                init.globals.insert(p.of(set), Val::Bool(none));
            }
            if let Some(array) = &p.array {
                let t = terms.fresh(&format!("any lock of {array}"), Sort::Scalar(Scalar::Bv(64)));
                init.globals.insert(p.pick(), Val::Int { signed: false, t });
                init.globals.insert(p.word.clone(), Val::Bool(none));
            }
            if let (true, Some(Val::Int { signed, t })) = (p.took, init.globals.get(&p.word)) {
                let (signed, sort) = (*signed, terms.sort(*t));
                let t = terms.fresh(&format!("any value of {}", p.word), sort);
                init.globals.insert(p.pick(), Val::Int { signed, t });
            }
        }
        for (k, count) in self.counts.iter().enumerate() {
            for (set, within) in &count.within {
                let t = if within.contains(&0) { size(world, terms, *set) } else { zero };
                init.globals.insert(count_name(k, *set), Val::Int { signed: false, t });
            }
        }
    }

    /// Counts in `init` the processes that pass each filter, where all of a set are alike.
    pub fn assemble(&self, world: &World, terms: &mut Terms, init: &mut State) -> Result<()> {
        for (k, (set, filter)) in self.passing.iter().enumerate() {
            let Some(slot) = init.slots.iter().position(|s| s.set == *set) else { continue };
            let (all, none) = (size(world, terms, *set), terms.bv(64, 0));
            let passes = filter.passes(world, terms, init, slot)?;
            let t = terms.ite(passes, all, none);
            init.globals.insert(passing_name(k), Val::Int { signed: false, t });
        }
        Ok(())
    }

    /// Records in `next` what the process in `slot` did by stepping from `from`.
    #[allow(clippy::too_many_arguments)]
    pub fn step(&self, world: &World, terms: &mut Terms, old: &State, next: &mut State, slot: usize, from: usize, takes: Option<&str>) -> Tallied {
        let (set, me) = (old.slots[slot].set, old.slots[slot].index);
        for p in &self.pointers {
            if let (Some(array), Some(Val::Int { t: pick, .. })) = (&p.array, old.globals.get(&p.pick())) {
                if let Some(Locks::Long { words, .. }) = Locks::of(next, array) {
                    next.globals.insert(p.word.clone(), Val::Bool(terms.select(words, *pick)));
                }
            }
            let hit = if p.took {
                if takes != Some(p.word.as_str()) {
                    continue;
                }
                let (Some(Val::Int { t: value, .. }), Some(Val::Int { t: pick, .. })) = (old.globals.get(&p.word), old.globals.get(&p.pick()))
                else {
                    continue;
                };
                terms.eq(*value, *pick)
            } else {
                let kept = match (&old.globals[&p.word], &next.globals[&p.word]) {
                    (Val::Int { t: a, .. }, Val::Int { t: b, .. }) | (Val::Bool(a), Val::Bool(b)) => terms.eq(*a, *b),
                    _ => continue,
                };
                terms.not(kept)
            };
            if let Val::Int { t, .. } = old.globals[&p.index()] {
                let t = terms.ite(hit, me, t);
                next.globals.insert(p.index(), Val::Int { signed: false, t });
            }
            for other in 0..world.procs.len() {
                let name = p.of(other);
                if let Val::Bool(t) = old.globals[&name] {
                    let now = terms.bool(other == set);
                    let t = terms.ite(hit, now, t);
                    next.globals.insert(name, Val::Bool(t));
                }
            }
        }
        for (k, count) in self.counts.iter().enumerate() {
            let Some(within) = count.within.get(&set) else { continue };
            let name = count_name(k, set);
            let Val::Int { t, .. } = old.globals[&name] else { continue };
            let arrived = inside(terms, next.slots[slot].pc, within);
            let (one, zero) = (terms.bv(64, 1), terms.bv(64, 0));
            let more = terms.ite(arrived, one, zero);
            let less = if within.contains(&(from as u64)) { one } else { zero };
            let t = terms.bin("bvadd", t, more);
            let t = terms.bin("bvsub", t, less);
            next.globals.insert(name, Val::Int { signed: false, t });
        }
        self.recount(world, terms, old, next, slot, from)
    }

    /// Counts the process in `slot` anew after its step from `from`, and for filters that also read
    /// globals tracks any non-mover flips on every transition. Where that is not certain, nothing is
    /// known of the count.
    fn recount(&self, world: &World, terms: &mut Terms, old: &State, next: &mut State, slot: usize, from: usize) -> Tallied {
        let mover_set = old.slots[slot].set;
        let mut before = old.clone();
        before.slots[slot].pc = terms.bv(16, from as u64);
        let mut next_nm = old.clone();
        next_nm.globals = next.globals.clone();
        let pinned_me = world.me.as_ref().map(|(t, _)| *t);
        let mut out = Tallied::default();
        let named = written(terms, old, next);
        for (k, (target_set, filter)) in self.passing.iter().enumerate() {
            if !filter.uses_globals {
                if *target_set != mover_set {
                    continue;
                }
                let name = passing_name(k);
                let Val::Int { t, .. } = old.globals[&name] else { continue };
                let passes = [&before, &*next].map(|state| filter.passes(world, terms, state, slot));
                let t = if let [Ok(before), Ok(after)] = passes {
                    let (one, zero) = (terms.bv(64, 1), terms.bv(64, 0));
                    let (more, less) = (terms.ite(after, one, zero), terms.ite(before, one, zero));
                    let t = terms.bin("bvadd", t, more);
                    terms.bin("bvsub", t, less)
                } else {
                    terms.fresh("a count", Sort::Scalar(Scalar::Bv(64)))
                };
                next.globals.insert(name, Val::Int { signed: false, t });
                continue;
            }
            let name = passing_name(k);
            let Val::Int { t: count, .. } = old.globals[&name] else { continue };
            let (one, zero) = (terms.bv(64, 1), terms.bv(64, 0));
            let mover_delta = if mover_set == *target_set {
                match (filter.passes(world, terms, &before, slot), filter.passes(world, terms, next, slot)) {
                    (Ok(m_before), Ok(m_after)) => Some((terms.ite(m_after, one, zero), terms.ite(m_before, one, zero))),
                    _ => None,
                }
            } else {
                Some((zero, zero))
            };
            let Some((mover_more, mover_less)) = mover_delta else {
                let t = terms.fresh("a count", Sort::Scalar(Scalar::Bv(64)));
                next.globals.insert(name, Val::Int { signed: false, t });
                continue;
            };
            let non_movers: Vec<usize> = (0..old.slots.len()).filter(|&s| s != slot && old.slots[s].set == *target_set).collect();
            let nm_passes: Option<Vec<(usize, T, T)>> = non_movers
                .iter()
                .map(|&s| {
                    let p_old = filter.passes(world, terms, &before, s).ok()?;
                    let p_new = filter.passes(world, terms, &next_nm, s).ok()?;
                    Some((s, p_old, p_new))
                })
                .collect();
            let Some(nm_passes) = nm_passes else {
                let t = terms.fresh("a count", Sort::Scalar(Scalar::Bv(64)));
                next.globals.insert(name, Val::Int { signed: false, t });
                continue;
            };
            if nm_passes.is_empty() || nm_passes.iter().all(|(_, p_old, p_new)| p_old == p_new) {
                // Case A: non-mover predicate is identically unchanged, so no non-mover can flip.
                let t = if mover_set == *target_set {
                    let t = terms.bin("bvadd", count, mover_more);
                    terms.bin("bvsub", t, mover_less)
                } else {
                    count
                };
                next.globals.insert(name, Val::Int { signed: false, t });
                continue;
            }
            // Case B: non-mover predicate changed; introduce exact non-mover gain/loss counts.
            let gained_n = terms.fresh("gained", Sort::Scalar(Scalar::Bv(64)));
            let lost_n = terms.fresh("lost", Sort::Scalar(Scalar::Bv(64)));
            let base = if mover_set == *target_set { terms.bin("bvsub", count, mover_less) } else { count };
            let total = size(world, terms, *target_set);
            let nm_total = if mover_set == *target_set { terms.bin("bvsub", total, one) } else { total };
            let nm_absent = terms.bin("bvsub", nm_total, base);
            out.bounds.extend([terms.cmp("bvule", lost_n, base), terms.cmp("bvule", gained_n, nm_absent)]);
            let (mut shown_gained, mut shown_not_gained) = (zero, zero);
            let (mut shown_lost, mut shown_not_lost) = (zero, zero);
            let (mut gained_preds, mut lost_preds) = (Vec::new(), Vec::new());
            let (mut mine_gained, mut mine_lost) = (zero, zero);
            for &(s, p_old, p_new) in &nm_passes {
                let exists = old.slots[s].exists;
                let not_old = terms.not(p_old);
                let not_new = terms.not(p_new);
                let g = terms.and(&[exists, not_old, p_new]);
                let not_g = terms.not(g);
                let ng = terms.and(&[exists, not_g]);
                let l = terms.and(&[exists, p_old, not_new]);
                let not_l = terms.not(l);
                let nl = terms.and(&[exists, not_l]);
                let g_bit = terms.ite(g, one, zero);
                let ng_bit = terms.ite(ng, one, zero);
                let l_bit = terms.ite(l, one, zero);
                let nl_bit = terms.ite(nl, one, zero);
                shown_gained = terms.bin("bvadd", shown_gained, g_bit);
                shown_not_gained = terms.bin("bvadd", shown_not_gained, ng_bit);
                shown_lost = terms.bin("bvadd", shown_lost, l_bit);
                shown_not_lost = terms.bin("bvadd", shown_not_lost, nl_bit);
                if pinned_me == Some(old.slots[s].index) {
                    (mine_gained, mine_lost) = (g_bit, l_bit);
                } else if gained_preds.len() < 2 {
                    gained_preds.push(g);
                    lost_preds.push(l);
                }
            }
            let max_gained = terms.bin("bvsub", nm_total, shown_not_gained);
            let max_lost = terms.bin("bvsub", nm_total, shown_not_lost);
            out.bounds.extend([
                terms.cmp("bvule", shown_gained, gained_n),
                terms.cmp("bvule", gained_n, max_gained),
                terms.cmp("bvule", shown_lost, lost_n),
                terms.cmp("bvule", lost_n, max_lost),
            ]);
            let t = terms.bin("bvsub", base, lost_n);
            let t = terms.bin("bvadd", t, gained_n);
            let t = if mover_set == *target_set { terms.bin("bvadd", t, mover_more) } else { t };
            next.globals.insert(name, Val::Int { signed: false, t });
            for (n, by, mine) in [(gained_n, &gained_preds, mine_gained), (lost_n, &lost_preds, mine_lost)] {
                let Some(&one_does) = by.first() else { continue };
                let mut group = vec![Side { unless: one_does, gives: terms.eq(n, mine) }];
                if let Some(&other) = by.get(1) {
                    let most = terms.bin("bvadd", mine, one);
                    group.push(Side { unless: terms.and(&[one_does, other]), gives: terms.cmp("bvule", n, most) });
                }
                out.sides.push(group);
                let none = terms.eq(n, zero);
                let some = terms.not(none);
                for &w in &named {
                    let real = within(world, terms, *target_set, w);
                    let mut shown = Vec::new();
                    for slot in non_movers.iter().map(|s| &old.slots[*s]) {
                        let this = terms.eq(slot.index, w);
                        shown.push(terms.and(&[slot.exists, this]));
                    }
                    let me = if mover_set == *target_set { terms.eq(old.slots[slot].index, w) } else { terms.bool(false) };
                    let (here, other) = (terms.or(&shown), terms.not(me));
                    let unless = terms.and(&[none, here]);
                    let told = terms.and(&[real, other]);
                    out.sides.push(vec![Side { unless, gives: terms.implies(told, some) }]);
                }
            }
        }
        out.sides.extend(self.related(world, terms, next));
        out
    }

    /// Whether two counts of the same set have no process in common, so that they fit in it
    /// together, or whether one has every process of the other. Two majorities thus share a member.
    pub fn related(&self, world: &World, terms: &mut Terms, state: &State) -> Vec<Vec<Side>> {
        let mut out = Vec::new();
        for (k, (set, filter)) in self.passing.iter().enumerate() {
            for (j, (_, other)) in self.passing.iter().enumerate().skip(k + 1).filter(|(_, (s, _))| s == set) {
                let words = [k, j].map(|k| state.globals.get(&passing_name(k)));
                let [Some(Val::Int { t: a, .. }), Some(Val::Int { t: b, .. })] = words else { continue };
                let shown: Vec<usize> = (0..state.slots.len()).filter(|s| state.slots[*s].set == *set).collect();
                let passes: Option<Vec<[T; 3]>> =
                    shown.iter().map(|s| Some([state.slots[*s].exists, filter.passes(world, terms, state, *s).ok()?, other.passes(world, terms, state, *s).ok()?])).collect();
                let Some(passes) = passes else { continue };
                let size = size(world, terms, *set);
                let room = terms.bin("bvsub", size, *b);
                for (least, most, met) in [(*a, room, [true, true]), (*a, *b, [true, false]), (*b, *a, [false, true])] {
                    let any: Vec<T> = passes
                        .iter()
                        .map(|[exists, a, b]| {
                            let a = if met[0] { *a } else { terms.not(*a) };
                            let b = if met[1] { *b } else { terms.not(*b) };
                            terms.and(&[*exists, a, b])
                        })
                        .collect();
                    let (any, gives) = (terms.or(&any), terms.cmp("bvule", least, most));
                    let more = terms.not(gives);
                    out.push(vec![Side { unless: terms.and(&[more, any]), gives }]);
                }
            }
        }
        out
    }

    /// What is true of a count because it counts: every process shown is in it or not, and the
    /// set has no others than its size allows.
    pub fn counted(&self, world: &World, terms: &mut Terms, state: &State) -> Vec<T> {
        let mut out = Vec::new();
        for (k, count) in self.counts.iter().enumerate() {
            for (set, within) in &count.within {
                between(world, terms, state, (*set, &count_name(k, *set)), &mut |terms, slot| Some(inside(terms, state.slots[slot].pc, within)), &mut out);
            }
        }
        for (k, (set, filter)) in self.passing.iter().enumerate() {
            between(world, terms, state, (*set, &passing_name(k)), &mut |terms, slot| filter.passes(world, terms, state, slot).ok(), &mut out);
        }
        self.apart(world, terms, state, &mut out);
        out
    }

    /// Processes counted at different places are different ones, and none of them is a process shown
    /// elsewhere. So together they are no more than the set has beside those.
    fn apart(&self, world: &World, terms: &mut Terms, state: &State, out: &mut Vec<T>) {
        for set in 0..world.procs.len() {
            let mut met: BTreeSet<u64> = BTreeSet::new();
            let mut counts = Vec::new();
            for (k, count) in self.counts.iter().enumerate().filter(|(_, c)| c.up.is_none() && c.down.is_none()) {
                let Some(within) = count.within.get(&set).filter(|w| w.is_disjoint(&met)) else { continue };
                let Val::Int { t: n, .. } = state.globals[&count_name(k, set)] else { continue };
                counts.push(n);
                met.extend(within);
            }
            if counts.len() < 2 {
                continue;
            }
            let mut left = size(world, terms, set);
            for slot in state.slots.iter().filter(|s| s.set == set) {
                let counted = inside(terms, slot.pc, &met);
                let elsewhere = terms.not(counted);
                let shown = terms.and(&[slot.exists, elsewhere]);
                let (one, zero) = (terms.bv(64, 1), terms.bv(64, 0));
                let taken = terms.ite(shown, one, zero);
                left = terms.bin("bvsub", left, taken);
            }
            for n in counts {
                out.push(terms.cmp("bvule", n, left));
                left = terms.bin("bvsub", left, n);
            }
        }
    }

    /// A pointer names at most one process.
    pub fn single(&self, terms: &mut Terms, state: &State) -> Vec<T> {
        let mut out = Vec::new();
        for p in &self.pointers {
            for a in 0..self.sets {
                for b in a + 1..self.sets {
                    if let (Val::Bool(a), Val::Bool(b)) = (&state.globals[&p.of(a)], &state.globals[&p.of(b)]) {
                        let both = terms.and(&[*a, *b]);
                        out.push(terms.not(both));
                    }
                }
            }
        }
        out
    }
}

/// That the count `name` of processes of `set` includes those shown that are `inside`, and none of
/// the others. It says nothing if that is not certain.
fn between(world: &World, terms: &mut Terms, state: &State, (set, name): (usize, &str), inside: &mut dyn FnMut(&mut Terms, usize) -> Option<T>, out: &mut Vec<T>) {
    let Val::Int { t: n, .. } = state.globals[name] else { return };
    let size = size(world, terms, set);
    let (one, zero) = (terms.bv(64, 1), terms.bv(64, 0));
    let (mut least, mut most) = (zero, size);
    for (k, slot) in state.slots.iter().enumerate().filter(|(_, s)| s.set == set) {
        let Some(here) = inside(terms, k) else { return };
        let away = terms.not(here);
        let (here, away) = (terms.and(&[slot.exists, here]), terms.and(&[slot.exists, away]));
        let (here, away) = (terms.ite(here, one, zero), terms.ite(away, one, zero));
        least = terms.bin("bvadd", least, here);
        most = terms.bin("bvsub", most, away);
    }
    out.extend([terms.cmp("bvule", least, n), terms.cmp("bvule", n, most)]);
}

/// Whether `index` is that of a process of `set`.
fn within(world: &World, terms: &mut Terms, set: usize, index: T) -> T {
    let (above, below) = (terms.cmp("bvule", world.procs[set].lo, index), terms.cmp("bvult", index, world.procs[set].hi));
    terms.and(&[above, below])
}

/// The places at which a step writes to long arrays and to what is known of messages, a few of them.
fn written(terms: &Terms, old: &State, next: &State) -> Vec<T> {
    let of = |state: &State, name: &String| match state.globals.get(name) {
        Some(Val::Words { words, .. }) => Some((*words, true)),
        Some(Val::Map(map)) => Some((*map, false)),
        _ => None,
    };
    let changed = next.globals.keys().filter_map(|name| of(next, name).filter(|now| of(old, name) != Some(*now)));
    let (arrays, maps): (Vec<_>, Vec<_>) = changed.partition(|(_, array)| *array);
    let roots = |all: Vec<(T, bool)>| all.into_iter().map(|(t, _)| t).collect::<Vec<T>>();
    let mut out = terms.indexes(&roots(arrays));
    for t in terms.written(&roots(maps)).into_iter().flatten().filter(|t| terms.sort(**t) == Sort::Scalar(Scalar::Bv(64))) {
        if !out.contains(t) {
            out.push(*t);
        }
    }
    out.truncate(PLACES);
    out
}

/// How many processes a set has.
pub fn size(world: &World, terms: &mut Terms, set: usize) -> T {
    let (lo, hi) = (world.procs[set].lo, world.procs[set].hi);
    let some = terms.cmp("bvult", lo, hi);
    let (size, zero) = (terms.bin("bvsub", hi, lo), terms.bv(64, 0));
    terms.ite(some, size, zero)
}

pub fn inside(terms: &mut Terms, pc: T, within: &BTreeSet<u64>) -> T {
    let at: Vec<T> = within
        .iter()
        .map(|n| {
            let n = terms.bv(16, *n);
            terms.eq(pc, n)
        })
        .collect();
    terms.or(&at)
}

fn literals(program: &Program) -> Vec<u64> {
    let tokens = super::super::sources(program);
    let numbers = tokens.iter().filter(|t| t.kind == crate::lexer::Kind::Literal);
    let numbers = numbers.filter_map(|t| super::super::syntax::number(&t.text).and_then(|(n, _)| u64::try_from(n).ok()));
    let all: BTreeSet<u64> = numbers.chain([0, 1]).collect();
    all.into_iter().take(LITERALS).collect()
}
