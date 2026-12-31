//! The claims every program makes: no step panics or overflows, and some process can always step.
//!
//! They are read off the finished induction, so each is proved together with the facts it uses:
//! if every fact holds at a state, no step from it goes wrong, and so every fact holds after it.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex};

use super::super::both;
use super::super::eval::{Eval, Kind, Reading, Site, State, Val};
use super::super::mail::{group, Seen};
use super::super::saved::{stuck::shrink, trail};
use super::super::solver::{died, Ask, Halt, Solver, Verdict};
use super::super::steps::witness::{count_name, ghostly, inside, size, INDEX};
use super::super::response::ME;
use super::super::steps::{element, held, Locks, Stop, System, LATE};
use super::super::term::{Env, Scalar, Set, Sort, Terms, Value, T};
use super::super::facts::{view, watched, Atom, Fact, Keys, Order, Shape, Who, Word};
use super::{all_instances, claim, instances, parts, Assumed, Case, Goal, Leans, Overflow, Search};
use super::ask::{Prepared, Question};

/// The numbers that a word is compared with while an answer is due.
const LITERALS: usize = 6;
/// Orders of two processes that a stuck state must show beside the one that waits.
const BESIDE: usize = 2;
/// The words of a process that may say which lock of a long array it takes.
const INDEXES: usize = 8;
const PICKS: usize = 4;
/// The most guesses that relate a process waiting for a message to another.
const PAIRS: usize = 4000;
/// The most places and counts in a guess about all processes.
const TOGETHER: usize = 60;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Id {
    Panic,
    Overflow,
    Deadlock,
}

/// Something that keeps a claim from being proved.
#[derive(Clone, Debug)]
pub struct Gap {
    pub line: Option<u32>,
    pub kind: Option<Kind>,
    /// A run reaches it.
    pub real: bool,
    /// That run is far too long to explore.
    pub pumped: bool,
    /// The prover cannot read what is there, and a run gets there, so no fact closes it.
    pub sure: bool,
    pub reason: String,
    pub example: Option<String>,
    /// The values of the params in that run.
    pub values: Vec<(String, u64)>,
}

/// One claim, proved when nothing stands in its way.
#[derive(Clone, Debug)]
pub struct Builtin {
    pub id: Id,
    pub gaps: Vec<Gap>,
    /// The program has no place at which it could fail.
    pub trivial: bool,
}

/// Whether what happens at such a site breaks the claim.
pub fn breaks(kind: Kind, id: Id) -> bool {
    match kind {
        Kind::Overflow => id == Id::Overflow,
        Kind::Panic | Kind::Ghost => id == Id::Panic,
        Kind::Unread => id != Id::Deadlock,
    }
}

fn what(kind: Kind) -> &'static str {
    match kind {
        Kind::Overflow => "the arithmetic may overflow",
        Kind::Panic => "the step may panic",
        Kind::Ghost => "the check in `aux` code may fail",
        Kind::Unread => "the code here may overflow or panic: the prover cannot read it, or only a build runs it",
    }
}

const BOUNDS: [Order; 5] = [Order::Eq, Order::Ne, Order::Le, Order::Lt, Order::Ge];

/// The locks of arrays that a process of `set` has at `at`, each with the local that keeps its index.
fn regions<'s>(system: &'s System<'_>, set: usize, at: u64) -> impl Iterator<Item = (&'s str, Word)> {
    let holds = system.locations[set].get(at as usize).map_or(&[][..], |l| l.holds());
    holds.iter().filter_map(|g| Some((g.lock.as_str(), Word::Local(0, g.at.clone()?))))
}

/// One name for each explicit process, and one for each set of unknown size.
fn whos(system: &System<'_>) -> Vec<(usize, Who)> {
    let mut seen = BTreeSet::new();
    let who = |(k, set): (usize, usize)| (set, if system.world.procs[set].symbolic { Who::Any(set) } else { Who::Slot(k) });
    system.state.slots.iter().map(|s| s.set).enumerate().map(who).filter(|w| seen.insert(*w)).collect()
}

pub(super) fn places(system: &System<'_>, set: usize) -> Vec<u64> {
    let boundary = system.locations[set].iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64);
    boundary.chain([system.world.procs[set].done]).collect()
}

/// A process has the locks of its regions, and no two have the same lock of an array.
pub(super) fn exclusion(system: &System<'_>) -> Vec<Fact> {
    let mut out = Vec::new();
    let mut put = |who: &[Who], at: &[u64], any: &[Atom]| {
        let places = at.iter().enumerate().map(|(role, at)| Atom::Here(role, *at, false));
        out.push(Fact::new(who.to_vec(), Vec::new(), places.chain(any.iter().cloned()).collect()));
    };
    let whos = whos(system);
    let places = |set: usize| places(system, set);
    for (set, who) in &whos {
        for at in places(*set) {
            let mine: Vec<(&str, Word)> = regions(system, *set, at).collect();
            for (k, (lock, index)) in mine.iter().enumerate() {
                match Locks::of(&system.state, lock) {
                    Some(Locks::Each(each)) => {
                        put(std::slice::from_ref(who), &[at], &[Atom::Compare(Order::Lt, index.clone(), Word::Number(each.len() as u64))]);
                        for n in 0..each.len() {
                            let other = Atom::Compare(Order::Ne, index.clone(), Word::Number(n as u64));
                            put(std::slice::from_ref(who), &[at], &[other, Atom::Is(Word::Global(held(&element(lock, n))), true)]);
                        }
                    }
                    Some(Locks::Long { .. }) => {
                        let taken = Word::At(format!("{}[]", held(lock)), Box::new(index.clone()));
                        put(std::slice::from_ref(who), &[at], &[Atom::Is(taken, true)]);
                    }
                    _ => {}
                }
                let next = system.locations[*set].get(at as usize).and_then(|l| l.awaits()).filter(|g| g.lock == *lock);
                if let Some(next) = next.and_then(|g| g.at.clone()) {
                    for order in [Order::Lt, Order::Gt] {
                        put(std::slice::from_ref(who), &[at], &[Atom::Compare(order, index.clone(), Word::Local(0, next.clone()))]);
                    }
                }
                for (_, inner) in mine[k + 1..].iter().filter(|(l, _)| l == lock) {
                    put(std::slice::from_ref(who), &[at], &[Atom::Compare(Order::Ne, index.clone(), inner.clone())]);
                }
                for (other, beside) in whos.iter().filter(|(_, w)| w != who || matches!(w, Who::Any(_))) {
                    for by in places(*other).into_iter().filter(|by| other != set || at <= *by) {
                        for theirs in regions(system, *other, by).filter(|(l, _)| l == lock).map(|(_, w)| w) {
                            let Word::Local(_, theirs) = theirs else { continue };
                            put(&[*who, *beside], &[at, by], &[Atom::Compare(Order::Ne, index.clone(), Word::Local(1, theirs))]);
                        }
                    }
                }
            }
        }
    }
    out
}

/// Whether `pc` can evaluate to any location in `needed` (handling `ite` branches).
fn can_reach_any(terms: &Terms, pc: T, needed: &BTreeSet<u64>) -> bool {
    if let Some(v) = terms.as_bv(pc) {
        return needed.contains(&v);
    }
    if let Some(("ite", [_, a, b])) = terms.applied(pc) {
        return can_reach_any(terms, *a, needed) || can_reach_any(terms, *b, needed);
    }
    false
}

/// Whether two scalar local values refer to the same underlying term.
fn same_local(a: Option<&Val>, b: Option<&Val>) -> bool {
    match (a, b) {
        (Some(Val::Int { t: x, .. }), Some(Val::Int { t: y, .. })) => x == y,
        (Some(Val::Bool(x)), Some(Val::Bool(y))) => x == y,
        _ => false,
    }
}

/// Candidate orderings between `ensures`-generated `__old_<var>` locals and their current `<var>`.
pub(super) fn old_clauses(terms: &Terms, system: &System<'_>) -> Vec<Fact> {
    let shown = view(terms, &system.state);
    let mut out = Vec::new();
    for (set, who) in whos(system) {
        let slot = match who {
            Who::Slot(k) => k,
            Who::Any(s) => match system.state.slots.iter().position(|sl| sl.set == s) {
                Some(k) => k,
                None => continue,
            },
        };
        let done = system.world.procs[set].done;
        let locals = &shown.slots[slot].locals;
        for (old_name, (old_leaf, old_shape)) in locals {
            let Some(var_name) = old_name.strip_prefix("__old_") else { continue };
            let Some((_, var_shape)) = locals.get(var_name) else { continue };
            if old_shape != var_shape {
                continue;
            }
            let mut needed: BTreeSet<u64> = system
                .stops
                .iter()
                .filter(|stop| {
                    stop.slot == slot
                        && stop.from != 0
                        && stop.from as u64 != done
                        && stop.sites.iter().any(|s| s.kind == Kind::Ghost && terms.free(s.when).contains(old_leaf))
                })
                .map(|stop| stop.from as u64)
                .collect();
            loop {
                let mut grew = false;
                for tr in system.transitions.iter().filter(|tr| tr.slot == slot && tr.from != 0 && tr.from as u64 != done) {
                    let from = tr.from as u64;
                    if needed.contains(&from) {
                        continue;
                    }
                    let unchanged = same_local(
                        tr.next.slots[slot].locals.get(old_name),
                        system.state.slots[slot].locals.get(old_name),
                    );
                    if unchanged && can_reach_any(terms, tr.next.slots[slot].pc, &needed) {
                        needed.insert(from);
                        grew = true;
                    }
                }
                if !grew {
                    break;
                }
            }
            for at in needed {
                match old_shape {
                    Shape::Int(..) => {
                        let ops = system
                            .ensured_olds
                            .get(set)
                            .and_then(|m| m.get(&(old_name.clone(), var_name.to_owned())))
                            .filter(|ops| !ops.is_empty())
                            .cloned()
                            .unwrap_or_else(|| vec![Order::Eq, Order::Le, Order::Ge]);
                        for op in ops {
                            out.push(Fact::new(
                                vec![who],
                                Vec::new(),
                                vec![
                                    Atom::Here(0, at, false),
                                    Atom::Compare(op, Word::Local(0, old_name.clone()), Word::Local(0, var_name.to_owned())),
                                ],
                            ));
                        }
                    }
                    Shape::Bool => {
                        for b1 in [false, true] {
                            for b2 in [false, true] {
                                out.push(Fact::new(
                                    vec![who],
                                    Vec::new(),
                                    vec![
                                        Atom::Here(0, at, false),
                                        Atom::Is(Word::Local(0, old_name.clone()), b1),
                                        Atom::Is(Word::Local(0, var_name.to_owned()), b2),
                                    ],
                                ));
                            }
                        }
                    }
                    Shape::MathInt => {}
                }
            }
        }
    }
    out
}

/// Guesses, for a program with a long array of locks, about which words of a process are below which
/// others and below the lengths: so the locks that it takes next are there, and in order.
pub(super) fn indexed(terms: &Terms, system: &System<'_>) -> Vec<Fact> {
    let mut out = Vec::new();
    let arrays: Vec<&String> = system.witnesses.pointers.iter().filter_map(|p| p.array.as_ref()).collect();
    let lengths: BTreeSet<T> = arrays.iter().filter_map(|a| if let Some(Locks::Long { len, .. }) = Locks::of(&system.state, a) { Some(len) } else { None }).collect();
    for (set, who) in whos(system) {
        let locations = &system.locations[set];
        let locks: BTreeSet<&str> = locations.iter().flat_map(|l| l.holds().iter().chain(l.awaits())).filter(|g| arrays.contains(&&g.lock)).filter_map(|g| g.at.as_deref()).collect();
        let Some(slot) = system.state.slots.iter().find(|s| s.set == set).filter(|_| !locks.is_empty()) else { continue };
        let number = |v: &Val| matches!(v, Val::Int { signed: false, t } if terms.width(*t) == 64);
        let named = slot.locals.iter().filter(|(n, v)| number(v) && (locks.contains(n.as_str()) || !n.starts_with("__") && !ghostly(n)));
        let mine: Vec<Word> = named.take(INDEXES).map(|(n, _)| Word::Local(0, n.clone())).collect();
        let most = |t: &T| system.params.iter().find(|p| p.1 == *t).map(|p| Word::Param(p.0.clone())).or_else(|| terms.as_bv(*t).map(Word::Number));
        let above: Vec<Word> = mine.iter().cloned().chain(lengths.iter().filter_map(most)).collect();
        for at in places(system, set) {
            for a in &mine {
                for b in above.iter().filter(|b| *b != a) {
                    out.push(Fact::new(vec![who], Vec::new(), vec![Atom::Here(0, at, false), Atom::Compare(Order::Lt, a.clone(), b.clone())]));
                }
            }
        }
    }
    out
}

/// Guesses that nothing is due while the process that a promise speaks of is at some place, or while
/// a shared word has some value.
pub(super) fn due(terms: &Terms, system: &System<'_>) -> Vec<Fact> {
    let late = || Atom::Compare(Order::Eq, Word::Global(LATE.to_owned()), Word::Number(0));
    let mut out = vec![Fact::new(Vec::new(), Vec::new(), vec![late()])];
    for (name, (_, shape)) in view(terms, &system.state).globals.iter().filter(|(n, _)| !ghostly(n) && *n != LATE) {
        let word = Word::Global(name.clone());
        let told: Vec<Atom> = match shape {
            Shape::Bool => [true, false].map(|on| Atom::Is(word.clone(), on)).into(),
            Shape::Int(width, _) => {
                let numbers = system.witnesses.literals.iter().filter(|n| *width == 64 || **n < 1 << *width).take(LITERALS);
                numbers.flat_map(|n| [Order::Eq, Order::Ne].map(|op| Atom::Compare(op, word.clone(), Word::Number(*n)))).collect()
            }
            Shape::MathInt => Vec::new(),
        };
        out.extend(told.into_iter().map(|told| Fact::new(Vec::new(), Vec::new(), vec![late(), told])));
    }
    for (set, who) in whos(system) {
        let mine = system.world.me.as_ref().filter(|(_, sets)| sets.contains(&system.world.procs[set].name));
        let other = mine.map(|_| Atom::Compare(Order::Ne, Word::Local(0, INDEX.into()), Word::Param(ME.to_owned())));
        for at in places(system, set) {
            out.push(Fact::new(vec![who], Vec::new(), [Atom::Here(0, at, false), late()].into_iter().chain(other.clone()).collect()));
        }
    }
    out
}

/// Guesses about the processes in a line: each has a number of its own, from the one that is served up
/// to the last one given.
pub(super) fn queued(system: &System<'_>) -> Vec<Fact> {
    let mut out = Vec::new();
    let whos = whos(system);
    let global = |name: &str| Word::Global(name.to_owned());
    for (up, down) in &system.witnesses.lines {
        out.push(Fact::new(Vec::new(), Vec::new(), vec![Atom::Compare(Order::Le, global(down), global(up))]));
        let takes: Vec<(usize, &String)> = system.witnesses.takes.iter().filter(|(_, w, _)| w == up).map(|(set, _, x)| (*set, x)).collect();
        for (set, who) in &whos {
            for (_, x) in takes.iter().filter(|(s, _)| s == set) {
                let mine = Word::Local(0, (*x).clone());
                for at in places(system, *set) {
                    for told in [Atom::Compare(Order::Lt, mine.clone(), global(up)), Atom::Compare(Order::Le, global(down), mine.clone()), Atom::Compare(Order::Eq, mine.clone(), global(down))] {
                        out.push(Fact::new(vec![*who], Vec::new(), vec![Atom::Here(0, at, false), told]));
                    }
                    for (other, beside) in &whos {
                        for (_, y) in takes.iter().filter(|(s, _)| s == other) {
                            for by in places(system, *other).into_iter().filter(|by| other != set || at <= *by) {
                                let apart = Atom::Compare(Order::Ne, mine.clone(), Word::Local(1, (*y).clone()));
                                out.push(Fact::new(vec![*who, *beside], Vec::new(), vec![Atom::Here(0, at, false), Atom::Here(1, by, false), apart]));
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// Guesses about the numbers that the program mentions, and about the witnesses that [`super::super::steps::witness`] adds.
pub(super) fn witnessed(terms: &mut Terms, system: &System<'_>) -> Vec<Fact> {
    let mut out = Vec::new();
    let global = |name: &str| Word::Global(name.to_owned());
    let mut put = |who: &[Who], at: &[u64], any: &[Atom]| {
        let places = at.iter().enumerate().map(|(role, at)| Atom::Here(role, *at, false));
        out.push(Fact::new(who.to_vec(), Vec::new(), places.chain(any.iter().cloned()).collect()));
    };
    let sets = system.world.procs.len();
    let whos = whos(system);
    let places = |set: usize| places(system, set);
    let word = |state: &State, name: &str| match state.globals.get(name) {
        Some(Val::Int { t, .. }) => Some(*t),
        _ => None,
    };
    let absent = |pointer: &super::super::steps::witness::Pointer, set: usize| {
        [Atom::Is(global(&pointer.of(set)), false), Atom::Compare(Order::Ne, global(&pointer.index()), Word::Local(0, INDEX.into()))]
    };
    for (k, count) in system.witnesses.counts.iter().enumerate() {
        let Some(first) = count.up.as_ref().or(count.down.as_ref()) else { continue };
        let Some(width) = word(&system.state, first).map(|t| terms.width(t)) else { continue };
        let starts = |name: &Option<String>| -> Vec<Word> {
            name.iter().filter_map(|n| word(&system.init, n)).map(Word::Fixed).collect()
        };
        let named = |name: &Option<String>| -> Vec<Word> { name.iter().map(|n| global(n)).collect() };
        let counted: Vec<Word> = count.within.keys().map(|set| global(&count_name(k, *set))).collect();
        let total = Word::Sum(counted.clone(), Vec::new());
        let narrow: Vec<Word> = counted.iter().map(|c| Word::Sized(Box::new(c.clone()), width)).collect();
        let mut more: Vec<Word> = (0..count.scale).flat_map(|_| narrow.clone()).collect();
        more.extend(named(&count.down));
        more.extend(starts(&count.up));
        let mut less = named(&count.up);
        less.extend(starts(&count.down));
        let zero = terms.bv(width, 0);
        put(&[], &[], &[Atom::Compare(Order::Eq, Word::Sum(more, less), Word::Fixed(zero))]);
        let wide = |r: Word| Word::Sized(Box::new(r), 64);
        if let Some(up) = &count.up {
            put(&[], &[], &[Atom::Compare(Order::Le, total.clone(), wide(global(up)))]);
        }
        let (Some(up), Some(down), 1) = (&count.up, &count.down, count.scale) else { continue };
        let ahead = |r: Word| wide(Word::Sum(vec![r], vec![global(down)]));
        let mine: Vec<(usize, &String)> = system.witnesses.takes.iter().filter(|(_, w, _)| w == up).map(|(set, _, x)| (*set, x)).collect();
        for (set, who) in &whos {
            let Some(within) = count.within.get(set) else { continue };
            for (_, x) in mine.iter().filter(|(s, _)| s == set) {
                for at in within {
                    put(std::slice::from_ref(who), &[*at], &[Atom::Compare(Order::Lt, ahead(Word::Local(0, (*x).clone())), total.clone())]);
                    for (other, beside) in &whos {
                        for (_, y) in mine.iter().filter(|(s, _)| s == other) {
                            for by in count.within.get(other).into_iter().flatten().filter(|by| other != set || at <= by) {
                                let apart = Atom::Compare(Order::Ne, Word::Local(0, (*x).clone()), Word::Local(1, (*y).clone()));
                                put(&[*who, *beside], &[*at, *by], &[apart]);
                            }
                        }
                    }
                }
            }
        }
        let Some(pointer) = system.witnesses.pointers.iter().find(|p| p.took && p.word == *up) else { continue };
        let outside = Atom::Compare(Order::Ge, ahead(global(&pointer.pick())), total.clone());
        let mut known = vec![outside.clone()];
        known.extend((0..sets).map(|set| Atom::Is(global(&pointer.of(set)), true)));
        put(&[], &[], &known);
        for (set, who) in &whos {
            let mut unless = vec![outside.clone()];
            unless.extend(absent(pointer, *set));
            for at in places(*set) {
                put(std::slice::from_ref(who), &[at], &unless);
                for (_, x) in mine.iter().filter(|(s, _)| s == set) {
                    let mut held = unless.clone();
                    held.push(Atom::Compare(Order::Eq, Word::Local(0, (*x).clone()), global(&pointer.pick())));
                    put(std::slice::from_ref(who), &[at], &held);
                }
            }
        }
    }
    for (up, down) in &system.witnesses.lines {
        let Some(pointer) = system.witnesses.pointers.iter().find(|p| p.took && p.word == *up) else { continue };
        let pick = global(&pointer.pick());
        let outside = [Atom::Compare(Order::Lt, pick.clone(), global(down)), Atom::Compare(Order::Ge, pick.clone(), global(up))];
        let mut known = outside.to_vec();
        known.extend((0..sets).map(|set| Atom::Is(global(&pointer.of(set)), true)));
        put(&[], &[], &known);
        for (set, who) in &whos {
            let mut unless = outside.to_vec();
            unless.extend(absent(pointer, *set));
            for at in places(*set) {
                put(std::slice::from_ref(who), &[at], &unless);
                for (_, _, x) in system.witnesses.takes.iter().filter(|(s, w, _)| s == set && w == up) {
                    let mut held = unless.clone();
                    held.push(Atom::Compare(Order::Eq, Word::Local(0, x.clone()), pick.clone()));
                    put(std::slice::from_ref(who), &[at], &held);
                }
            }
        }
    }
    for pointer in system.witnesses.pointers.iter().filter(|p| !p.took) {
        let name = global(&pointer.word);
        let mut guards: Vec<Atom> = Vec::new();
        if let Some(array) = &pointer.array {
            let taken = Word::At(format!("{}[]", held(array)), Box::new(global(&pointer.pick())));
            for on in [true, false] {
                put(&[], &[], &[Atom::Is(name.clone(), on), Atom::Is(taken.clone(), !on)]);
            }
        }
        match &system.state.globals[&pointer.word] {
            Val::Bool(_) => guards.extend([Atom::Is(name.clone(), true), Atom::Is(name, false)]),
            Val::Int { t, .. } => {
                let width = terms.width(*t);
                for n in system.witnesses.literals.iter().filter(|n| width == 64 || **n < 1 << width).take(6) {
                    let n = Word::Number(*n);
                    guards.extend([Order::Eq, Order::Ne].map(|op| Atom::Compare(op, name.clone(), n.clone())));
                }
            }
            _ => continue,
        }
        for guard in guards {
            let mut known = vec![guard.clone()];
            known.extend((0..sets).map(|set| Atom::Is(global(&pointer.of(set)), true)));
            put(&[], &[], &known);
            for (set, who) in &whos {
                let mut unless = vec![guard.clone()];
                unless.extend(absent(pointer, *set));
                for at in places(*set) {
                    let here = regions(system, *set, at).flat_map(|(lock, index)| {
                        let same = (0..).take_while(|n| system.state.globals.contains_key(&held(&element(lock, *n))));
                        let same = same.filter(|n| held(&element(lock, *n)) == pointer.word).map(|n| Word::Number(n as u64));
                        let picked = (pointer.array.as_deref() == Some(lock)).then(|| global(&pointer.pick()));
                        same.chain(picked).map(move |at| Atom::Compare(Order::Eq, index.clone(), at)).collect::<Vec<_>>()
                    });
                    put(std::slice::from_ref(who), &[at], &unless.iter().cloned().chain(here).collect::<Vec<_>>());
                }
            }
        }
    }
    let free = system.params.iter().map(|(name, t, _)| (*t, Word::Param(name.clone())));
    let held = system.pinned.iter().filter_map(|t| Some((*t, Word::Number(terms.as_bv(*t)?))));
    let params: Vec<(T, Word)> = free.chain(held).collect();
    for (set, who) in &whos {
        let Some(slot) = system.state.slots.iter().find(|s| s.set == *set) else { continue };
        for (name, v) in slot.locals.iter().filter(|(n, _)| system.stepped[*set].contains(*n)) {
            let Val::Int { t, .. } = v else { continue };
            let width = terms.width(*t);
            for (t, p) in &params {
                if terms.width(*t) != width {
                    continue;
                }
                let (mine, most) = (Word::Local(0, name.clone()), p.clone());
                let below = Atom::Compare(Order::Lt, mine.clone(), most.clone());
                let started = vec![below.clone(), Atom::Compare(Order::Eq, mine.clone(), Word::Number(0))];
                for at in places(*set) {
                    for any in [&vec![Atom::Compare(Order::Le, mine.clone(), most.clone())], &vec![below.clone()], &started] {
                        put(std::slice::from_ref(who), &[at], any);
                    }
                }
            }
        }
    }
    let bounds = |word: Word, width: u32| -> Vec<Atom> {
        let numbers = system.witnesses.literals.iter().filter(|n| width == 64 || **n < 1 << width);
        numbers.flat_map(|n| BOUNDS.map(|op| Atom::Compare(op, word.clone(), Word::Number(*n)))).collect()
    };
    let shown = view(terms, &system.state);
    for (name, (_, shape)) in shown.globals.iter().filter(|(n, _)| !ghostly(n)) {
        let Shape::Int(width, _) = shape else { continue };
        for bound in bounds(global(name), *width) {
            put(&[], &[], &[bound]);
        }
    }
    for (set, who) in &whos {
        let Some(slot) = system.state.slots.iter().position(|s| s.set == *set) else { continue };
        for (name, (_, shape)) in shown.slots[slot].locals.iter().filter(|(n, _)| !ghostly(n)) {
            let Shape::Int(width, _) = shape else { continue };
            for bound in bounds(Word::Local(0, name.clone()), *width) {
                put(std::slice::from_ref(who), &[], std::slice::from_ref(&bound));
                for at in places(*set) {
                    put(std::slice::from_ref(who), &[at], std::slice::from_ref(&bound));
                }
            }
        }
    }
    out
}

/// Whether the processes that a fact names are those of `system`: another attempt may have held
/// a size that is open here, or the other way round.
pub(super) fn fits(system: &System<'_>, fact: &Fact) -> bool {
    let symbolic = |set: usize| system.world.procs.get(set).map(|p| p.symbolic);
    fact.who.iter().all(|who| match who {
        Who::Slot(k) => system.state.slots.get(*k).is_some_and(|s| symbolic(s.set) == Some(false)),
        Who::Any(set) => symbolic(*set).is_some(),
    })
}

/// Whether a guess can say something new. A location out of reach needs one fact, and two counters
/// that wrap have no order.
pub(super) fn telling(system: &System<'_>, guess: &Fact, overflow: Overflow) -> bool {
    let set = |who: &Who| match who {
        Who::Slot(k) => system.state.slots[*k].set,
        Who::Any(set) => *set,
    };
    let away = guess.any.iter().any(|a| match a {
        Atom::Here(role, at, false) => {
            let set = set(&guess.who[*role]);
            *at != system.world.procs[set].done && !system.graphs[set].contains_key(at)
        }
        _ => false,
    });
    if away {
        return guess.who.len() == 1 && guess.any.len() == 1;
    }
    let paired = |name: &String| system.witnesses.counts.iter().any(|c| c.down.is_some() && c.up.as_ref() == Some(name));
    let counts = |w: &Word| match w {
        Word::Global(name) => paired(name),
        Word::Local(_, name) => system.witnesses.takes.iter().any(|(_, w, x)| x == name && paired(w)),
        _ => false,
    };
    let ordered = |a: &Atom| matches!(a, Atom::Compare(Order::Lt | Order::Le | Order::Gt | Order::Ge, a, b) if counts(a) || counts(b));
    !(overflow == Overflow::Wraps && guess.any.iter().any(ordered))
}

/// What the finished induction says of a state.
pub(super) struct Known<'k> {
    pub(super) pool: &'k [Fact],
    pub(super) alive: &'k [bool],
    pub(super) proving: &'k [bool],
}

/// The places where a process waits for a message with nothing else to do.
fn receives(system: &System<'_>, set: usize) -> Vec<u64> {
    let waits = |at: &u64| system.locations[set].get(*at as usize).and_then(|l| l.receive()).is_some_and(|(_, timeout)| !timeout);
    places(system, set).into_iter().filter(waits).collect()
}

/// That a process which waits for a message has one to take while another is at a certain place, or
/// that the other has one, and that they do not all wait at once.
pub(super) fn answered(system: &System<'_>) -> Vec<Fact> {
    let mail = &system.world.mail;
    let slots: Vec<usize> = (0..system.state.slots.len()).filter(|k| !system.world.procs[system.state.slots[*k].set].symbolic).collect();
    let some = |role: usize, set: usize| -> Vec<Atom> {
        let mine = mail.tracked.iter().enumerate().filter(|(_, t)| mail.families[t.family].to == set && t.seen == Seen::Waiting && t.keep == [0]);
        mine.map(|(k, _)| Atom::Compare(Order::Ne, Word::Local(role, mail.beside(&system.world, k)), Word::Number(0))).collect()
    };
    let mut out = Vec::new();
    for &a in &slots {
        let set = system.state.slots[a].set;
        for at in receives(system, set) {
            for &b in slots.iter().filter(|b| **b != a) {
                let other = system.state.slots[b].set;
                let waits = receives(system, other);
                for by in places(system, other).into_iter().filter(|by| a < b || !waits.contains(by)) {
                    let mut any = vec![Atom::Here(0, at, false), Atom::Here(1, by, false)];
                    any.extend(some(0, set));
                    if by != system.world.procs[other].done {
                        any.extend(some(1, other));
                    }
                    out.push(Fact::new(vec![Who::Slot(a), Who::Slot(b)], Vec::new(), any));
                }
            }
        }
    }
    out.truncate(PAIRS);
    let mut any = Vec::new();
    for (role, &k) in slots.iter().enumerate() {
        let set = system.state.slots[k].set;
        let (waits, done) = (receives(system, set), system.world.procs[set].done);
        any.extend(places(system, set).into_iter().filter(|at| *at != done && !waits.contains(at)).map(|at| Atom::Here(role, at, true)));
        any.extend(some(role, set));
    }
    if slots.len() == system.state.slots.len() && slots.len() > 2 && any.len() <= TOGETHER {
        for (role, &k) in slots.iter().enumerate() {
            for at in receives(system, system.state.slots[k].set) {
                let mut any = any.clone();
                any.push(Atom::Here(role, at, false));
                out.push(Fact::new(slots.iter().map(|k| Who::Slot(*k)).collect(), Vec::new(), any));
            }
        }
    }
    out
}

/// That the process which `pointer` names, if there is one, is among the slots.
pub(super) fn shown(terms: &mut Terms, system: &System<'_>, state: &State, pointer: &super::super::steps::witness::Pointer) -> Vec<T> {
    let mut out = Vec::new();
    let Some(Val::Int { t: index, .. }) = state.globals.get(&pointer.index()) else { return out };
    for set in 0..system.world.procs.len() {
        let Some(Val::Bool(member)) = state.globals.get(&pointer.of(set)) else { continue };
        let mut either = vec![terms.not(*member)];
        for slot in state.slots.iter().filter(|s| s.set == set) {
            let same = terms.eq(slot.index, *index);
            either.push(terms.and(&[slot.exists, same]));
        }
        out.push(terms.or(&either));
    }
    out
}

/// A step whose sites are to be asked about, and what is known there.
struct Ready<'s> {
    given: Vec<T>,
    base: Vec<T>,
    /// Which fact each hypothesis comes from.
    of: HashMap<T, usize>,
    sites: &'s [Site],
    label: String,
}

/// Whether some process can step while one waits.
struct Shown {
    /// Which way to say that none can was ruled out, and the work of that.
    by: Option<(usize, u64)>,
    /// A state in which none seems to.
    example: Option<String>,
}

/// How many steps are asked about at once, whatever the machine.
const ABREAST: usize = 8;
/// How often the question whether a line needs no fact may gain hypotheses. Where it needs none, four times do, and
/// where it does, the answer may take ten times as many. A fact too many only makes the file longer.
const WITHOUT: usize = 8;
/// How many go before them. A line that is open mostly is so at one of these, and then the others need not ask of it.
const BEFORE: usize = 2;

/// Whether something of the kind of `site` is known to be open. The claim is open then, whatever else is
/// shown, and a report names the first place only. The line of `site` counts as open too.
fn told(gaps: &mut Vec<Gap>, site: &Site) -> bool {
    let told = gaps.iter().any(|g| g.kind == Some(site.kind));
    if told && !gaps.iter().any(|g| (g.line, g.kind) == (Some(site.line), Some(site.kind))) {
        gaps.push(gap(site, None));
    }
    told
}

fn gap(site: &Site, example: Option<String>) -> Gap {
    Gap { line: Some(site.line), kind: Some(site.kind), real: false, pumped: false, sure: false, reason: what(site.kind).into(), example, values: Vec::new() }
}

fn work_gap(site: &Site, where_at: &str) -> Gap {
    Gap {
        line: Some(site.line),
        kind: Some(site.kind),
        real: false,
        pumped: false,
        sure: false,
        reason: format!("{}{where_at} (work limit reached before checking this site)", what(site.kind)),
        example: None,
        values: Vec::new(),
    }
}

impl Search<'_, '_> {
    fn step_label(&self, stop: &Stop) -> String {
        let set = self.system.state.slots[stop.slot].set;
        let at = &self.system.locations[set][stop.from];
        format!(" across the step of `{}` at line {}", self.system.world.procs[set].name, at.line)
    }

    /// Like [`Self::holds`] where only some messages and members of sets are looked at: those that
    /// `roots` or the message that `mover` takes name, and those that what is known of them names. It
    /// says less than what is true, never more. Those messages are left in `keys`.
    pub(super) fn around(&mut self, state: &State, mover: Option<&Stop>, known: &Known<'_>, roots: &[T], overflow: Overflow, keys: &mut Keys) -> Result<Vec<T>, Halt> {
        let groups = self.system.world.mail.groups(state);
        self.around_with(state, mover, &groups, known, roots, overflow, keys)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn around_with(&mut self, state: &State, mover: Option<&Stop>, groups: &BTreeMap<T, String>, known: &Known<'_>, roots: &[T], overflow: Overflow, keys: &mut Keys) -> Result<Vec<T>, Halt> {
        let system = self.system;
        if !system.partial() {
            return self.holds(state, known, roots);
        }
        if mover.is_none() {
            for (group, more) in &self.generic {
                keys.entry(group.clone()).or_default().extend(more.iter().cloned());
            }
        }
        let step = mover.and_then(|m| system.transitions.iter().find(|t| (t.slot, t.from) == (m.slot, m.from)));
        for choice in step.iter().filter_map(|s| s.arrival.as_ref()).flat_map(|a| &a.choices) {
            keys.entry(group(choice.family)).or_default().push(choice.key.clone());
        }
        let mut out = system.shape.clone();
        for slot in (0..state.slots.len()).filter(|k| mover.is_none_or(|m| m.slot == *k)) {
            out.extend(self.working_on(state, slot, keys)?);
        }
        super::named(&self.terms, groups, roots, keys);
        let mut at = self.places(roots, &[]);
        at.extend(self.cells());
        let now = watched(&mut self.terms, system, state);
        let counts: Vec<Option<T>> = self.covers.iter().map(|c| c.as_ref().and_then(|c| c.bound(&mut self.terms, system, (&now, state)))).collect();
        let Assumed { known: claims, network, .. } = self.assumed_with(state, groups, &counts, roots, keys, &at, overflow, super::Among::All)?;
        out.extend(network);
        out.extend(claims.into_iter().zip(known.proving).filter(|(_, proving)| **proving).filter_map(|(claim, _)| claim));
        if let Some(leans) = &mut self.leans {
            leans.of.clear();
        }
        let own: Set = if self.leans.is_some() { parts(&self.terms, &out).into_iter().collect() } else { Set::default() };
        for (k, (guess, _)) in known.pool.iter().zip(known.alive).enumerate().filter(|(_, (_, alive))| **alive) {
            let all: Vec<T> = instances(&mut self.terms, system, (&now, state), guess, &at, keys).into_iter().flatten().collect();
            if let Some(leans) = &mut self.leans {
                parts(&self.terms, &all).into_iter().filter(|t| !own.contains(t)).for_each(|t| { leans.of.entry(t).or_insert(k); });
            }
            out.extend(all);
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|t| self.terms.as_bool(*t) != Some(true));
        Ok(out)
    }

    /// Everything proved of `state`, with the claims' quantifiers read at the indexes in `roots`.
    pub(super) fn holds(&mut self, state: &State, known: &Known<'_>, roots: &[T]) -> Result<Vec<T>, Halt> {
        let system = self.system;
        let mut out = system.shape.clone();
        let now = view(&self.terms, state);
        let mut at: Vec<T> = self.terms.indexes(roots).into_iter().filter(|t| self.terms.width(*t) == 64).collect();
        at.extend(system.state.slots.iter().map(|s| s.index));
        at.sort_unstable();
        at.dedup();
        at.truncate(40);
        for (guess, _) in known.pool.iter().zip(known.alive).filter(|(_, alive)| **alive) {
            out.extend(all_instances(&mut self.terms, system, &now, guess, &at).into_iter().flatten());
        }
        for (g, goal) in self.goals.iter().enumerate() {
            if known.proving[g] && !goal.step {
                out.push(claim(system, &mut self.terms, (state, None), goal, Reading::Assume(at.clone()), Overflow::Wraps, (&Keys::new(), &[]))?.holds);
            }
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|t| self.terms.as_bool(*t) != Some(true));
        Ok(out)
    }

    /// Whether a few of `given` show `claim`. That they do not says nothing, nor does work that runs out.
    fn little(&mut self, z3: &mut Solver, base: &[T], given: &[T], claim: T) -> Result<bool, Halt> {
        let shown = if self.leans.is_some() {
            self.by_few(z3, given, claim, super::ask::ROUNDS).and_then(|(verdict, used)| {
                if verdict == Verdict::Unsat {
                    self.lean(z3, given, used, claim)?;
                }
                Ok(verdict == Verdict::Unsat)
            })
        } else {
            self.judged(z3, &Question { known: base, others: given, stated: &[], lemmas: &[], claim, skolems: &[] }, None)
                .map(|(verdict, _)| verdict == Verdict::Unsat)
        };
        if matches!(shown, Err(Halt::Work)) { Ok(false) } else { shown }
    }

    /// Takes note of the facts that `claim` rests on, which some of `used` show. It prefers to need none.
    fn lean(&mut self, z3: &mut Solver, given: &[T], used: Vec<T>, claim: T) -> Result<(), Halt> {
        let Some(leans) = self.leans.take() else { return Ok(()) };
        let of = |t: &T| leans.of.get(t).copied();
        let kept = if used.iter().all(|t| of(t).is_none()) {
            Some(Vec::new())
        } else {
            let bare: Vec<T> = parts(&self.terms, given).into_iter().filter(|t| of(t).is_none()).collect();
            if self.by_few(z3, &bare, claim, WITHOUT)?.0 == Verdict::Unsat {
                Some(Vec::new())
            } else {
                let facts: BTreeSet<usize> = used.iter().filter_map(of).collect();
                shrink(facts.into_iter().collect(), |some| {
                    let left: Vec<T> = used.iter().copied().filter(|t| of(t).is_none_or(|k| some.contains(&&k))).collect();
                    Ok(self.follow(z3, &left, &[claim], Ask::Short)? == Verdict::Unsat)
                })?
            }
        };
        let on = leans.on.iter().copied().chain(kept.into_iter().flatten()).collect();
        self.leans = Some(Leans { on, ..leans });
        Ok(())
    }

    /// The sites that some state satisfying `given` can reach, each assuming that the earlier
    /// ones, which would have ended the run, were passed.
    #[allow(clippy::too_many_arguments)]
    fn passes(&mut self, given: Vec<T>, base: &[T], sites: &[Site], shown: bool, overflow: Overflow, gaps: &mut Vec<Gap>, where_at: &str) -> Result<(), Halt> {
        if sites.is_empty() {
            return Ok(());
        }
        let mut z3 = self.solver()?;
        let mut given = given;
        let mut sites = sites;
        let mut prep: Option<Prepared> = None;
        if self.system.partial() {
            // Few of the hypotheses usually tell. What is left is asked with all of them.
            while let Some((site, rest)) = sites.split_first() {
                if !told(gaps, site) && self.terms.as_bool(site.when) != Some(false) {
                    let safe = self.terms.not(site.when);
                    let shown = if self.leans.is_none() {
                        let p = prep.get_or_insert_with(|| self.prepare(base, &given));
                        let res = self.judged_prepared(&mut z3, base, &given, p, safe).map(|(v, _)| v == Verdict::Unsat);
                        if matches!(res, Err(Halt::Work)) { Ok(false) } else { res }
                    } else {
                        self.little(&mut z3, base, &given, safe)
                    };
                    if !shown? {
                        break;
                    }
                }
                if (site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded))
                    && self.terms.as_bool(site.when) != Some(false)
                {
                    let safe = self.terms.not(site.when);
                    given.push(safe);
                    prep = None;
                }
                sites = rest;
            }
            if sites.is_empty() {
                self.solvers.lock().unwrap().push(z3);
                return Ok(());
            }
        }
        z3.reset()?;
        let mut declared = Set::default();
        match self.assume(&mut z3, &given, &mut declared) {
            Ok(()) => {}
            Err(Halt::Work) => {
                for site in sites {
                    if !told(gaps, site) {
                        gaps.push(work_gap(site, where_at));
                    }
                }
                self.solvers.lock().unwrap().push(z3);
                return Ok(());
            }
            Err(halt) => return Err(halt),
        }
        for (idx, site) in sites.iter().enumerate() {
            let safe = self.terms.not(site.when);
            if told(gaps, site) {
                if site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded) {
                    match self.assume(&mut z3, &[safe], &mut declared) {
                        Ok(()) => {}
                        Err(Halt::Work) => {
                            for rem in &sites[idx + 1..] {
                                if !told(gaps, rem) {
                                    gaps.push(work_gap(rem, where_at));
                                }
                            }
                            self.solvers.lock().unwrap().push(z3);
                            return Ok(());
                        }
                        Err(halt) => return Err(halt),
                    }
                }
                continue;
            }
            let mut hit_work = false;
            let example = match self.refute(&mut z3, &[safe], &mut declared) {
                Ok(Verdict::Unsat) => None,
                Ok(Verdict::Sat) if shown => Some(self.example(&mut z3, &declared).ok().flatten()),
                Err(Halt::Work) => {
                    hit_work = true;
                    Some(None)
                }
                Ok(_) => Some(None),
                Err(Halt::Failed(why)) if died(&why) => {
                    // A new process knows only what the sites share, so it can show less but nothing wrong.
                    z3 = self.solver()?;
                    z3.reset()?;
                    declared.clear();
                    self.assume(&mut z3, &given, &mut declared)?;
                    z3.send("(push)\n")?;
                    Some(None)
                }
                Err(halt) => return Err(halt),
            };
            z3.send("(pop)\n")?;
            if let Some(example) = example {
                gaps.push(if hit_work { work_gap(site, where_at) } else { gap(site, example) });
            }
            if site.kind == Kind::Panic || (site.kind == Kind::Overflow && overflow == Overflow::Excluded) {
                match self.assume(&mut z3, &[safe], &mut declared) {
                    Ok(()) => {}
                    Err(Halt::Work) => {
                        for rem in &sites[idx + 1..] {
                            if !told(gaps, rem) {
                                gaps.push(work_gap(rem, where_at));
                            }
                        }
                        self.solvers.lock().unwrap().push(z3);
                        return Ok(());
                    }
                    Err(halt) => return Err(halt),
                }
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(())
    }

    /// The same for each of `steps` at once. Each knows of the gaps found before them all and not of each other's, so
    /// what is found and what it costs do not depend on time.
    fn abreast(&mut self, steps: &[Ready<'_>], overflow: Overflow, gaps: &mut Vec<Gap>) -> Result<(), Halt> {
        let mut left = Vec::with_capacity(steps.len());
        for step in steps {
            if !step.sites.iter().all(|s| self.terms.as_bool(s.when) == Some(false) || told(gaps, s)) {
                left.push(step);
            }
        }
        let steps = left;
        self.terms.settle();
        let (now, before): (&Self, &Vec<Gap>) = (self, gaps);
        let done = super::super::side_by_side(&steps, |step| {
            let meter = now.meter.apart(now.meter.left());
            let mut own = now.apart(&meter);
            own.names.clone_from(&now.names);
            own.leans = now.leans.is_some().then(|| Leans { of: step.of.clone(), on: BTreeSet::new() });
            let mut gaps = before.clone();
            let ended = own.passes(step.given.clone(), &step.base, step.sites, true, overflow, &mut gaps, &step.label);
            let on = own.leans.take().map(|l| l.on);
            drop(own);
            ended.map(|()| (gaps.split_off(before.len()), on, meter))
        });
        for (step, done) in steps.iter().zip(done) {
            let (found, on, meter) = done?;
            self.meter.absorb(&meter);
            match self.meter.charge(meter.spent()) {
                Ok(()) => {}
                Err(Halt::Work) => {
                    for site in step.sites {
                        if !told(gaps, site) {
                            gaps.push(work_gap(site, &step.label));
                        }
                    }
                    continue;
                }
                Err(halt) => return Err(halt),
            }
            if let (Some(leans), Some(on)) = (&mut self.leans, on) {
                leans.on.extend(on);
            }
            for gap in found {
                if gaps.iter().all(|g| g.kind != gap.kind) {
                    gaps.push(gap);
                } else if let Some(site) = step.sites.iter().find(|s| (Some(s.line), Some(s.kind)) == (gap.line, gap.kind)) {
                    told(gaps, site);
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn passes_independent(&mut self, given: &[T], base: &[T], sites: &[Site], shown: bool, gaps: &mut Vec<Gap>, where_at: &str) -> Result<(), Halt> {
        if sites.is_empty() {
            return Ok(());
        }
        let mut z3 = self.solver()?;
        let unresolved: Vec<&Site> = if self.system.partial() {
            let prep = self.leans.is_none().then(|| self.prepare(base, given));
            let mut left = Vec::new();
            for site in sites {
                if told(gaps, site) || self.terms.as_bool(site.when) == Some(false) {
                    continue;
                }
                let safe = self.terms.not(site.when);
                let ok = if let Some(p) = &prep {
                    let res = self.judged_prepared(&mut z3, base, given, p, safe).map(|(v, _)| v == Verdict::Unsat);
                    if matches!(res, Err(Halt::Work)) { Ok(false) } else { res }
                } else {
                    self.little(&mut z3, base, given, safe)
                }?;
                if !ok {
                    left.push(site);
                }
            }
            left
        } else {
            sites.iter().filter(|s| !told(gaps, s) && self.terms.as_bool(s.when) != Some(false)).collect()
        };
        if unresolved.is_empty() {
            self.solvers.lock().unwrap().push(z3);
            return Ok(());
        }
        z3.reset()?;
        let mut declared = Set::default();
        if let Err(err) = self.assume(&mut z3, given, &mut declared) {
            self.solvers.lock().unwrap().push(z3);
            return match err {
                Halt::Work => {
                    for site in unresolved {
                        if !told(gaps, site) {
                            gaps.push(work_gap(site, where_at));
                        }
                    }
                    Ok(())
                }
                halt => Err(halt),
            };
        }
        for site in unresolved {
            if told(gaps, site) {
                continue;
            }
            let safe = self.terms.not(site.when);
            let mut hit_work = false;
            let example = match self.refute(&mut z3, &[safe], &mut declared) {
                Ok(Verdict::Unsat) => None,
                Ok(Verdict::Sat) if shown => Some(self.example(&mut z3, &declared).ok().flatten()),
                Err(Halt::Work) => {
                    hit_work = true;
                    Some(None)
                }
                Ok(_) => Some(None),
                Err(Halt::Failed(why)) if died(&why) => {
                    z3 = self.solver()?;
                    z3.reset()?;
                    declared.clear();
                    self.assume(&mut z3, given, &mut declared)?;
                    z3.send("(push)\n")?;
                    Some(None)
                }
                Err(halt) => return Err(halt),
            };
            z3.send("(pop)\n")?;
            if let Some(example) = example {
                gaps.push(if hit_work { work_gap(site, where_at) } else { gap(site, example) });
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn builtins(
        &mut self,
        start: &Case,
        cases: &[Case],
        pool: &[Fact],
        alive: &[bool],
        proving: &[bool],
        overflow: Overflow,
        deadlock: bool,
    ) -> Result<Vec<Builtin>, Halt> {
        enum StopBuilt {
            Ready { given: Vec<T>, lean_of: Vec<(T, usize)>, label: String },
            WorkLimit(String),
        }
        type RunBuilt = Result<(Vec<StopBuilt>, Terms, bool), Halt>;
        let system = self.system;
        let (reached, unread) = self.walked();
        let known = Known { pool, alive, proving };
        let groups = system.world.mail.groups(&system.state);
        let mut gaps: Vec<Gap> = Vec::new();
        // A check in `aux` code speaks only for the claim that code which nobody can read leaves open already. What
        // may overflow or panic is asked all the same, since the proof of another claim says so.
        let asked = |sites: &[Site]| -> Vec<Site> { sites.iter().filter(|s| unread.is_empty() || s.kind != Kind::Ghost).cloned().collect() };
        let mut opening = system.shape.clone();
        opening.extend(&system.starts);
        let base = opening.clone();
        self.passes(opening, &base, &asked(&system.start_sites), false, overflow, &mut gaps, " at program start")?;
        let mut work_stops: Vec<(&Stop, Vec<Site>)> = Vec::new();
        for stop in &system.stops {
            let set = system.state.slots[stop.slot].set;
            let first = system.state.slots.iter().position(|s| s.set == set) == Some(stop.slot);
            if stop.sites.is_empty() || (system.world.procs[set].symbolic && !first) {
                continue;
            }
            let stop_sites = asked(&stop.sites);
            if stop_sites.is_empty() || stop_sites.iter().all(|s| self.terms.as_bool(s.when) == Some(false) || told(&mut gaps, s)) {
                continue;
            }
            work_stops.push((stop, stop_sites));
        }
        let runs: Vec<&[(&Stop, Vec<Site>)]> = work_stops.chunk_by(|a, b| (a.0.slot, a.0.from) == (b.0.slot, b.0.from)).collect();
        let mut ready: Vec<Ready<'_>> = Vec::new();
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(8).min(runs.len());
        if workers >= 2 {
            self.terms.settle();
            let from = self.terms.len();
            let has_leans = self.leans.is_some();
            let (next, done) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
            let now: &Self = self;
            let groups_ref = &groups;
            let known_ref = &known;
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    let next = &next;
                    let done = &done;
                    let runs = &runs;
                    scope.spawn(move || {
                        while let Some((k, run)) = {
                            let k = next.fetch_add(1, Relaxed);
                            runs.get(k).map(|run| (k, *run))
                        } {
                            let mut own = now.apart(now.meter);
                            own.generic.clone_from(&now.generic);
                            own.leans = has_leans.then(Leans::default);
                            let built: Result<Vec<StopBuilt>, Halt> = run
                                .iter()
                                .map(|(stop, stop_sites)| {
                                    let mut here = system.state.clone();
                                    here.slots[stop.slot].pc = own.terms.bv(16, stop.from as u64);
                                    let mut roots: Vec<T> = stop_sites.iter().map(|s| s.when).collect();
                                    roots.extend(&stop.facts);
                                    let label = own.step_label(stop);
                                    match own.around_with(&here, Some(stop), groups_ref, known_ref, &roots, overflow, &mut Keys::new()) {
                                        Ok(given) => {
                                            let lean_of = own
                                                .leans
                                                .as_mut()
                                                .map(|l| std::mem::take(&mut l.of).into_iter().collect())
                                                .unwrap_or_default();
                                            Ok(StopBuilt::Ready { given, lean_of, label })
                                        }
                                        Err(Halt::Work) => Ok(StopBuilt::WorkLimit(label)),
                                        Err(halt) => Err(halt),
                                    }
                                })
                                .collect();
                            let made: RunBuilt = built.map(|entries| (entries, own.terms, own.seeks));
                            done.lock().unwrap().push((k, made));
                        }
                    });
                }
            });
            let mut done: Vec<(usize, RunBuilt)> = done.into_inner().unwrap();
            done.sort_by_key(|(k, _)| *k);
            let mut rest = Vec::with_capacity(done.len());
            for (k, made) in done {
                let (entries, terms, seeks) = made?;
                let run = runs[k];
                if run.iter().all(|(_, stop_sites)| {
                    stop_sites.iter().all(|s| self.terms.as_bool(s.when) == Some(false) || told(&mut gaps, s))
                }) {
                    rest.push(terms);
                    continue;
                }
                let renamed = self.terms.absorb(&terms, from);
                self.seeks |= seeks;
                for ((stop, stop_sites), entry) in run.iter().zip(entries) {
                    if stop_sites.iter().all(|s| self.terms.as_bool(s.when) == Some(false) || told(&mut gaps, s)) {
                        continue;
                    }
                    match entry {
                        StopBuilt::WorkLimit(label) => {
                            for site in stop_sites {
                                if !told(&mut gaps, site) {
                                    gaps.push(work_gap(site, &label));
                                }
                            }
                        }
                        StopBuilt::Ready { mut given, lean_of, label } => {
                            for t in &mut given {
                                *t = renamed.of(*t);
                            }
                            let of = lean_of.into_iter().map(|(t, k)| (renamed.of(t), k)).collect();
                            let mut base = system.shape.clone();
                            base.extend(stop.here.iter().chain(&stop.facts));
                            given.extend(stop.here.iter().chain(&stop.facts));
                            ready.push(Ready { given, base, of, sites: stop_sites, label });
                        }
                    }
                }
                rest.push(terms);
            }
            Terms::discard(rest);
        } else {
            for (stop, stop_sites) in &work_stops {
                let mut here = system.state.clone();
                here.slots[stop.slot].pc = self.terms.bv(16, stop.from as u64);
                let mut roots: Vec<T> = stop_sites.iter().map(|s| s.when).collect();
                roots.extend(&stop.facts);
                let label = self.step_label(stop);
                let mut given = match self.around_with(&here, Some(stop), &groups, &known, &roots, overflow, &mut Keys::new()) {
                    Ok(given) => given,
                    Err(Halt::Work) => {
                        for site in stop_sites {
                            if !told(&mut gaps, site) {
                                gaps.push(work_gap(site, &label));
                            }
                        }
                        continue;
                    }
                    Err(halt) => return Err(halt),
                };
                let mut base = system.shape.clone();
                base.extend(stop.here.iter().chain(&stop.facts));
                given.extend(stop.here.iter().chain(&stop.facts));
                self.passes(given, &base, stop_sites, true, overflow, &mut gaps, &label)?;
            }
        }
        // Once one line is open the others need no asking, so where the file says that one is, each waits for those before.
        let (before, abreast) = if trail::grants() { (1, 1) } else { (BEFORE, ABREAST) };
        let mut lines = |all: &mut Self| {
            let (first, others) = ready.split_at(before.min(ready.len()));
            for some in std::iter::once(first).chain(others.chunks(abreast)) {
                all.abreast(some, overflow, &mut gaps)?;
            }
            match all.predicates(start, cases, &groups, &known, overflow, &mut gaps) {
                Err(Halt::Work) => Ok(BTreeSet::new()),
                evaluated => evaluated,
            }
        };
        let (evaluated, stuck) = if deadlock && !reached.contains_key(&Id::Deadlock) {
            // Neither rests on the other. The terms of the steps are all made by now, and their order is part of what a
            // file calls a question.
            self.terms.settle();
            let meter = self.meter.apart(self.meter.left());
            let mut own = self.apart(&meter);
            own.names.clone_from(&self.names);
            own.unknown.clone_from(&self.unknown);
            own.generic.clone_from(&self.generic);
            own.leans = self.leans.is_some().then(Leans::default);
            let (evaluated, (stuck, seeks)) = both(
                || lines(self),
                || {
                    let stuck = own.stuck(&groups, &known, overflow);
                    (stuck, own.seeks)
                },
            );
            self.seeks |= seeks;
            self.meter.absorb(&meter);
            // It has the work that the lines leave.
            let paid = self.meter.charge(meter.spent());
            (evaluated?, Some(stuck.and_then(|gaps| paid.map(|()| gaps))))
        } else {
            (lines(self)?, None)
        };
        let mut out = Vec::new();
        for id in [Id::Panic, Id::Overflow] {
            let mut mine: Vec<Gap> = reached.get(&id).cloned().into_iter().collect();
            mine.extend(gaps.iter().filter(|g| g.kind.is_none_or(|k| breaks(k, id))).cloned());
            let mut seen = BTreeSet::new();
            mine.retain(|g| seen.insert((g.line, g.kind)));
            for gap in mine.iter_mut().filter(|g| g.kind == Some(Kind::Unread)) {
                gap.sure = gap.line.is_some_and(|line| unread.contains(&line));
            }
            // The first one speaks for all.
            mine.sort_by_key(|g| !g.real && !g.sure);
            let sites = system.start_sites.iter().chain(system.stops.iter().flat_map(|s| &s.sites));
            let trivial = mine.is_empty() && !sites.into_iter().map(|s| &s.kind).chain(&evaluated).any(|k| breaks(*k, id));
            out.push(Builtin { id, gaps: mine, trivial });
        }
        if !deadlock {
            return Ok(out);
        }
        let stuck = match reached.get(&Id::Deadlock) {
            Some(gap) => vec![gap.clone()],
            None => match stuck.unwrap_or(Err(Halt::Work)) {
                Ok(gaps) => gaps,
                Err(Halt::Work) => vec![Gap { line: None, kind: None, real: false, pumped: false, sure: false, reason: "could not check deadlock before the work limit".into(), example: None, values: Vec::new() }],
                Err(halt) => return Err(halt),
            },
        };
        out.push(Builtin { id: Id::Deadlock, gaps: stuck, trivial: false });
        Ok(out)
    }

    /// The explorer evaluates every declared predicate at every state, so one of them can panic
    /// or overflow as a step can. Returns which of the two some predicate could do.
    ///
    /// Up to the first overflow, all that is known of a state rests on the claims not overflowing
    /// there. So that is shown from the state before, or from what the program starts with.
    fn predicates(&mut self, start: &Case, cases: &[Case], groups: &BTreeMap<T, String>, known: &Known<'_>, overflow: Overflow, gaps: &mut Vec<Gap>) -> Result<BTreeSet<Kind>, Halt> {
        let system = self.system;
        let state = system.state.clone();
        let mut sites = Vec::new();
        let mut evaluated: BTreeSet<Kind> = cases.iter().flat_map(|c| c.risky.iter().map(|(_, s)| s.kind)).collect();
        for (g, goal) in self.goals.iter().enumerate().filter(|(_, goal)| !goal.step && !goal.helper) {
            let c = claim(system, &mut self.terms, (&state, None), goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[]))?;
            let shown = known.proving[g] && !system.partial();
            evaluated.extend(c.panics.iter().chain(&c.overflows).map(|s| s.kind));
            if !shown {
                sites.extend(c.panics);
                sites.extend(c.overflows);
            }
        }
        for (name, expr) in &system.watched {
            let goal = Goal { name, line: expr.first().map_or(1, |t| t.line), expr, step: false, helper: false, lemma: false, given: false, by: None, pre_all: false };
            match claim(system, &mut self.terms, (&state, None), &goal, Reading::Claim(Vec::new()), Overflow::Wraps, (&Keys::new(), &[])) {
                Ok(c) => sites.extend(c.panics.into_iter().chain(c.overflows)),
                Err(refusal) => {
                    let reason = format!("`{name}` is only explored: {}", refusal.what);
                    gaps.push(Gap { line: Some(goal.line), kind: None, real: false, pumped: false, sure: false, reason, example: None, values: Vec::new() });
                }
            }
        }
        for name in &system.unread {
            gaps.push(Gap { line: None, kind: None, real: false, pumped: false, sure: false, reason: format!("{name} is only explored"), example: None, values: Vec::new() });
        }
        evaluated.extend(sites.iter().map(|s| s.kind));
        let mut seen_sites = BTreeSet::new();
        sites.retain(|s| self.terms.as_bool(s.when) != Some(false) && !told(gaps, s) && seen_sites.insert((s.line, s.kind, s.when)));
        if !sites.is_empty() {
            let roots: Vec<T> = sites.iter().map(|s| s.when).collect();
            match self.around_with(&state, None, groups, known, &roots, overflow, &mut Keys::new()) {
                Ok(given) => {
                    self.passes_independent(&given, &system.shape, &sites, true, gaps, " in a predicate")?;
                }
                Err(Halt::Work) => {
                    for site in &sites {
                        if !told(gaps, site) {
                            gaps.push(work_gap(site, " in a predicate"));
                        }
                    }
                }
                Err(halt) => return Err(halt),
            }
        }
        for site in cases.iter().flat_map(|c| &c.presumed) {
            let reason = format!("{}, and only some of the messages or members that the claim here speaks of are tried", what(site.kind));
            gaps.push(Gap { line: Some(site.line), kind: Some(site.kind), real: false, pumped: false, sure: false, reason, example: None, values: Vec::new() });
        }
        let steps = system.transitions.iter().map(|s| s.when.as_slice());
        for (case, when) in std::iter::once(start).chain(cases).zip(std::iter::once(system.starts.as_slice()).chain(steps)) {
            let mut risky: Vec<Site> = case
                .risky
                .iter()
                .filter(|(g, _)| !known.proving[*g] || system.partial())
                .map(|(_, site)| site)
                .chain(&case.spilled)
                .cloned()
                .collect();
            let mut seen_risky = BTreeSet::new();
            risky.retain(|s| self.terms.as_bool(s.when) != Some(false) && !told(gaps, s) && seen_risky.insert((s.line, s.kind, s.when)));
            if !risky.is_empty() {
                let base: Vec<T> = when.iter().chain(&system.shape).copied().collect();
                let given = self.hypotheses(case, base.clone(), known.alive, known.proving);
                self.passes_independent(&given, &base, &risky, true, gaps, " in a predicate")?;
            }
        }
        Ok(evaluated)
    }

    /// Shows that no state satisfying what is known leaves every process waiting.
    fn stuck(&mut self, groups: &BTreeMap<T, String>, known: &Known<'_>, overflow: Overflow) -> Result<Vec<Gap>, Halt> {
        let system = self.system;
        let state = system.state.clone();
        let mut given = Vec::new();
        for stop in &system.stops {
            let mut steps = stop.here.clone();
            steps.push(stop.enabled);
            let steps = self.terms.and(&steps);
            given.push(self.terms.not(steps));
        }
        let roots = given.clone();
        let mut keys = Keys::new();
        given.extend(self.around_with(&state, None, groups, known, &roots, overflow, &mut keys)?);
        given.extend(self.unanswered(&state, &keys)?);
        given.extend(system.witnesses.single(&mut self.terms, &state));
        let mut z3 = self.solver()?;
        let mut gaps = Vec::new();
        self.saturate(&mut z3, &mut given)?;
        let mut unordered: Option<Vec<T>> = None;
        let mut asked: Vec<(usize, Vec<Vec<T>>)> = Vec::new();
        for set in 0..system.world.procs.len() {
            let mut victims = Vec::new();
            for (k, _) in state.slots.iter().enumerate().filter(|(_, s)| s.set == set) {
                for stop in system.stops.iter().filter(|s| s.slot == k) {
                    let mut waits = stop.here.clone();
                    if system.daemons[set] {
                        waits.push(stop.locked);
                    }
                    victims.push(self.terms.and(&waits));
                }
                if system.world.procs[set].symbolic {
                    break;
                }
            }
            let victim = self.terms.or(&victims);
            if self.terms.as_bool(victim) == Some(false) {
                continue;
            }
            let mut ways = self.arrangements(&state);
            ways.iter_mut().for_each(|way| way.push(victim));
            asked.push((set, ways));
        }
        let mut prefetched = if trail::known() > 0 {
            let firsts: Vec<Option<&[T]>> = asked.iter().map(|(_, ways)| ways.first().map(Vec::as_slice)).collect();
            self.excluded_ahead(&given, &firsts).into_iter()
        } else {
            Vec::new().into_iter()
        };
        let mut known = vec![false; asked.len()];
        for ((_, ways), known) in asked.iter().zip(&mut known) {
            let mut skip_first = false;
            if let Some(Some((shown, meter))) = prefetched.next() {
                self.meter.charge(meter.spent())?;
                self.meter.absorb(&meter);
                *known = shown;
                skip_first = true;
            }
            if !*known {
                for way in ways.iter().skip(usize::from(skip_first)) {
                    *known = *known || self.excluded(&mut z3, &given, way)?;
                }
            }
        }
        let mut turn = known.iter();
        asked.retain(|_| turn.next() == Some(&false));
        let no = self.terms.bool(false);
        self.terms.settle();
        let now: &Self = self;
        let done = super::super::side_by_side(&asked, |(_, ways)| {
            let meter = now.meter.apart(now.meter.left());
            let mut own = now.apart(&meter);
            own.names.clone_from(&now.names);
            let Some((aside, unwanted)) = now.meter.aside() else {
                let (ended, _) = (own.unstuck(&given, ways, no), drop(own));
                return (ended, None, meter);
            };
            // What the file needs to know of the first way is asked meanwhile.
            let few = || ways.first().map(|way| now.apart(&aside).noted(&given, way)).transpose();
            let (ended, few) = both(
                || {
                    let ended = own.unstuck(&given, ways, no);
                    let costly = |shown: &Shown| shown.by.is_some_and(|(k, work)| k == 0 && trail::is_costly(work));
                    if !ended.as_ref().is_ok_and(costly) {
                        unwanted.raise();
                    }
                    ended
                },
                few,
            );
            drop(own);
            (ended, few.ok().flatten().flatten(), meter)
        });
        let mut shown = Vec::new();
        for ((set, mut ways), (ended, few, meter)) in asked.into_iter().zip(done) {
            let ended = ended?;
            self.meter.absorb(&meter);
            self.meter.charge(meter.spent())?;
            if let Some((k, work)) = ended.by {
                match few.filter(|_| k == 0 && trail::is_costly(work)) {
                    Some((name, needed)) => self.meter.note((name, needed, work)),
                    None => shown.push((ways.swap_remove(k), work)),
                }
                continue;
            }
            let victim = ways.first().and_then(|way| way.last()).copied().unwrap_or(no);
            if unordered.is_none() {
                unordered = Some(self.ordered(&mut z3, &given)?);
            }
            let mut rest = unordered.clone().unwrap_or_default();
            rest.push(victim);
            if rest.len() > 1 && self.impossible(&mut z3, &given, &rest)? {
                continue;
            }
            let reason = format!("nothing shows that some process can step while a `{}` waits", system.world.procs[set].name);
            gaps.push(Gap { line: None, kind: None, real: false, pumped: false, sure: false, reason, example: ended.example, values: Vec::new() });
        }
        self.solvers.lock().unwrap().push(z3);
        self.note_excluded(&given, shown)?;
        Ok(gaps)
    }

    /// Which of `ways` the solver shows to be impossible beside `given`, the first that it does.
    fn unstuck(&mut self, given: &[T], ways: &[Vec<T>], no: T) -> Result<Shown, Halt> {
        let mut z3 = self.solver()?;
        let mut example = None;
        for (k, extra) in ways.iter().enumerate() {
            z3.reset()?;
            let mut declared = Set::default();
            let all: Vec<T> = given.iter().chain(extra).copied().collect();
            self.assume(&mut z3, &all, &mut declared)?;
            let work = z3.work;
            match self.refute(&mut z3, &[no], &mut declared) {
                Ok(Verdict::Unsat) => return Ok(Shown { by: Some((k, z3.work - work)), example }),
                Ok(Verdict::Sat) => example = self.example(&mut z3, &declared).ok().flatten(),
                Ok(Verdict::Unknown) | Err(Halt::Work) => {}
                Err(Halt::Failed(why)) if died(&why) => z3 = self.solver()?,
                Err(halt) => return Err(halt),
            }
        }
        Ok(Shown { by: None, example })
    }

    /// What is left of a stuck state once the solver shows that nobody waits for a lock in it, or nothing.
    fn ordered(&mut self, z3: &mut Solver, given: &[T]) -> Result<Vec<T>, Halt> {
        for mut questions in self.topmost() {
            let rest = questions.pop().unwrap_or_default();
            let mut all = true;
            for asked in &questions {
                all = all && self.impossible(z3, given, asked)?;
            }
            if all {
                return Ok(rest);
            }
        }
        Ok(Vec::new())
    }

    /// Whether the solver shows that `asked` cannot all be true beside `given`.
    fn impossible(&mut self, z3: &mut Solver, given: &[T], asked: &[T]) -> Result<bool, Halt> {
        z3.reset()?;
        let mut declared = Set::default();
        let all: Vec<T> = given.iter().chain(asked).copied().collect();
        self.assume(z3, &all, &mut declared)?;
        let no = self.terms.bool(false);
        match self.refute(z3, &[no], &mut declared) {
            Ok(verdict) => Ok(verdict == Verdict::Unsat),
            Err(Halt::Work) => Ok(false),
            Err(Halt::Failed(why)) if died(&why) => {
                *z3 = self.solver()?;
                Ok(false)
            }
            Err(halt) => Err(halt),
        }
    }

    /// What a state in which no process can step says of the messages in `keys`, and of how many wait.
    pub(super) fn unanswered(&mut self, state: &State, keys: &Keys) -> Result<Vec<T>, Halt> {
        let system = self.system;
        let mut out = Vec::new();
        for stop in &system.stops {
            let location = &system.locations[system.state.slots[stop.slot].set][stop.from];
            let Some((defers, timeout)) = location.receive() else { continue };
            let mut e = Eval::new(&system.world, &mut self.terms, state.clone());
            let all = e.unanswered(stop.slot, defers, timeout, location.line, keys)?;
            let (here, all) = (self.terms.and(&stop.here), self.terms.and(&all));
            out.push(self.terms.implies(here, all));
        }
        Ok(out)
    }

    /// Adds what a stuck state says of the counts: a set none of whose processes can be outside
    /// the counted locations is in them as a whole.
    pub(super) fn saturate(&mut self, z3: &mut Solver, given: &mut Vec<T>) -> Result<(), Halt> {
        let system = self.system;
        let mut open: Vec<(usize, usize, bool, T)> = Vec::new();
        for (k, count) in system.witnesses.counts.iter().enumerate() {
            for (set, within) in &count.within {
                let Some(slot) = system.state.slots.iter().find(|s| s.set == *set) else { continue };
                let here = inside(&mut self.terms, slot.pc, within);
                for whole in [true, false] {
                    let against = if whole { self.terms.not(here) } else { here };
                    let some = self.terms.and(&[slot.exists, against]);
                    open.push((k, *set, whole, self.terms.not(some)));
                }
            }
        }
        let mut asked_ahead = false;
        loop {
            let before = open.len();
            let mut left = Vec::new();
            for (turn, (k, set, whole, none)) in open.iter().copied().enumerate() {
                if turn > 0 && !asked_ahead && z3.missed() {
                    self.each_ahead(given, &open[turn..].iter().map(|(.., none)| (Vec::new(), *none)).collect::<Vec<_>>());
                    asked_ahead = true;
                }
                z3.reset()?;
                let mut declared = Set::default();
                self.assume(z3, given, &mut declared)?;
                match self.refute(z3, &[none], &mut declared) {
                    Ok(Verdict::Unsat) => {
                        let Val::Int { t, .. } = system.state.globals[&count_name(k, set)] else { continue };
                        let n = if whole { size(&system.world, &mut self.terms, set) } else { self.terms.bv(64, 0) };
                        given.push(self.terms.eq(t, n));
                    }
                    Ok(_) | Err(Halt::Work) => left.push((k, set, whole, none)),
                    Err(Halt::Failed(why)) if died(&why) => {
                        *z3 = self.solver()?;
                        left.push((k, set, whole, none));
                    }
                    Err(halt) => return Err(halt),
                }
            }
            open = left;
            if open.is_empty() || open.len() == before {
                return Ok(());
            }
        }
    }

    /// Ways to choose which processes the slots of a stuck state show, and which value each
    /// pointer was asked about. Any one of them that is impossible rules the state out.
    pub(super) fn arrangements(&mut self, state: &State) -> Vec<Vec<T>> {
        let system = self.system;
        let pointers = &system.witnesses.pointers;
        let symbolic = system.world.procs.iter().any(|p| p.symbolic);
        let mut chosen: Vec<Vec<usize>> = Vec::new();
        if !symbolic || pointers.len() <= BESIDE {
            chosen.push((0..pointers.len()).collect());
        } else {
            for a in 0..pointers.len() {
                chosen.extend((a + 1..pointers.len()).map(|b| vec![a, b]));
            }
        }
        let mut asked: Vec<Vec<T>> = vec![Vec::new()];
        for pointer in pointers.iter().filter(|p| p.took) {
            let Some(Val::Int { t: pick, .. }) = state.globals.get(&pointer.pick()) else { continue };
            let mut downs: BTreeSet<&String> =
                system.witnesses.counts.iter().filter(|c| c.up.as_ref() == Some(&pointer.word)).filter_map(|c| c.down.as_ref()).collect();
            downs.extend(system.witnesses.lines.iter().filter(|(up, _)| *up == pointer.word).map(|(_, down)| down));
            let mut next = Vec::new();
            for down in downs {
                let Some(Val::Int { t, .. }) = state.globals.get(down) else { continue };
                let same = self.terms.eq(*pick, *t);
                next.extend(asked.iter().map(|a| a.iter().copied().chain([same]).collect::<Vec<T>>()));
            }
            next.truncate(PICKS);
            if !next.is_empty() {
                asked = next;
            }
        }
        let mut out = Vec::new();
        for some in &chosen {
            let mut shown = Vec::new();
            for p in some.iter().map(|k| &pointers[*k]) {
                shown.extend(self::shown(&mut self.terms, system, state, p));
            }
            out.extend(asked.iter().map(|a| a.iter().chain(&shown).copied().collect::<Vec<T>>()));
        }
        out
    }

    /// The claims that a state of a small real run breaks, and the lines that such a run gets to and the
    /// prover cannot read. Where a read may return any value, such a run need not be real. No proof rules it out
    /// all the same, so it tells of the lines only.
    fn walked(&self) -> (BTreeMap<Id, Gap>, BTreeSet<u32>) {
        let (system, mut reached) = (self.system, BTreeMap::new());
        // Every run starts there.
        let certain = system.start_sites.iter().take_while(|s| self.terms.as_bool(s.when) == Some(true) || !s.kind.ends());
        let mut unread: BTreeSet<u32> = certain.filter(|s| s.kind == Kind::Unread && self.terms.as_bool(s.when) == Some(true)).map(|s| s.line).collect();
        #[cfg(test)]
        if super::super::is_blind() {
            return (reached, unread);
        }
        if system.partial() {
            return (reached, unread);
        }
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut pick = |sort: Sort| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            match sort {
                Sort::Scalar(Scalar::Bool) => Value::Word(seed & 1),
                Sort::Scalar(Scalar::Int) => Value::Int(i128::from(seed % 4)),
                Sort::Scalar(_) => Value::Word(seed % 4),
                Sort::Array(_) => Value::Words(Arc::default(), 0),
                Sort::Map(_) => unreachable!("no walk is asked about a program with messages"),
            }
        };
        for state in self.reached.iter() {
            let env = state.env();
            let mut now = env.clone();
            let whole = system.world.procs.iter().enumerate().filter(|(_, p)| p.symbolic).all(|(set, shape)| {
                let mut end = |t: T| self.terms.word(t, &mut now, &mut pick);
                let shown = system.state.slots.iter().filter(|s| s.set == set).count() as u64;
                end(shape.hi).saturating_sub(end(shape.lo)) <= shown
            });
            self.fails(&env, whole, (&mut reached, &mut unread), &mut pick);
        }
        if !system.world.weak.is_empty() {
            reached.clear();
        }
        (reached, unread)
    }

    /// Whether a walk knows too little to say what `t` is.
    fn guesses(&self, t: T) -> bool {
        super::super::facts::reads(&self.terms, t, &self.unknown)
    }

    /// Records the claims that a reached state breaks. `whole` says that it shows every process.
    fn fails(&self, env: &Env, whole: bool, (reached, unread): (&mut BTreeMap<Id, Gap>, &mut BTreeSet<u32>), pick: &mut dyn FnMut(Sort) -> Value) {
        let system = self.system;
        let mut env = env.clone();
        let (mut moves, mut waits) = (false, false);
        let values: Vec<(String, u64)> = system.params.iter().map(|(name, t, _)| (name.clone(), env.get(t).map_or(0, Value::word))).collect();
        let values = || values.clone();
        for stop in &system.stops {
            if !stop.here.iter().all(|t| self.terms.word(*t, &mut env, pick) == 1) {
                continue;
            }
            let set = system.state.slots[stop.slot].set;
            moves |= stop.drawn || self.guesses(stop.enabled) || self.terms.word(stop.enabled, &mut env, pick) == 1;
            waits |= !system.daemons[set] || self.terms.word(stop.locked, &mut env, pick) == 1;
            let mut drawn = env.clone();
            if stop.drawn || stop.facts.iter().any(|t| self.guesses(*t)) || !stop.facts.iter().all(|t| self.terms.word(*t, &mut drawn, pick) == 1) {
                continue;
            }
            let hit = stop.sites.iter().find(|s| (s.kind.ends() || s.kind == Kind::Unread) && !self.guesses(s.when) && self.terms.word(s.when, &mut drawn, pick) == 1);
            let Some(site) = hit else { continue };
            if site.kind == Kind::Unread {
                unread.insert(site.line);
                continue;
            }
            reached.entry(if site.kind == Kind::Overflow { Id::Overflow } else { Id::Panic }).or_insert_with(|| Gap {
                line: Some(site.line),
                kind: Some(site.kind),
                real: true,
                pumped: false,
                sure: false,
                reason: match site.kind {
                    Kind::Overflow => "a run reaches an overflow".into(),
                    _ => "a run reaches a panic".into(),
                },
                example: Some(self.shown(&env)),
                values: values(),
            });
        }
        if whole && waits && !moves {
            let reason = "a run reaches a state in which no process can step".to_owned();
            reached.entry(Id::Deadlock).or_insert_with(|| Gap { line: None, kind: None, real: true, pumped: false, sure: false, reason, example: Some(self.shown(&env)), values: values() });
        }
    }
}
