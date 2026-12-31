//! The plainest facts about a program, guessed all at once: equalities with zero, one and the
//! params, orders between variables, and pairs of positions that exclude each other.

use std::collections::BTreeSet;

use super::super::facts::{view, watched, Arith, Atom, Fact, Order, Shape, View, Who, Word, ORDERS};
use super::super::steps::witness::ghostly;
use super::super::steps::System;
use super::super::term::{Terms, T};
use super::{messages, PAIRED};

const MOST: usize = 60_000;
/// The greatest bound guessed for a counter at each place.
const SMALL: u64 = 3;
/// The most distinct literal values guessed for one local of a process.
const WRITTEN: usize = 6;
/// The most values that params alone decide with which the locals of a process are compared.
const LIMITS: usize = 3;

pub(super) type Words = Vec<(Word, Shape)>;

pub(super) struct Guesses<'g> {
    pub(super) system: &'g System<'g>,
    pub(super) view: View,
    /// Whether facts read every local, or only those that the program relates to shared state.
    private: bool,
    params: Words,
    /// The params that the program adds to positions.
    spans: Vec<Word>,
    out: Vec<Fact>,
}

impl Guesses<'_> {
    pub(super) fn add(&mut self, fact: Fact) {
        if self.out.len() < MOST {
            self.out.push(fact);
        }
    }

    fn put(&mut self, who: &[Who], at: &[u64], atom: Option<&Atom>) {
        let places = at.iter().enumerate().map(|(role, at)| Atom::Here(role, *at, false));
        self.add(Fact::new(who.to_vec(), Vec::new(), places.chain(atom.cloned()).collect()));
    }

    /// What may hold of each of `words`, and between it and the others or those `beside`.
    pub(super) fn atoms(&self, words: &Words, beside: &Words) -> Vec<Atom> {
        let mut out = Vec::new();
        for (a, shape) in words {
            match shape {
                Shape::Bool if matches!(a, Word::Local(_, n) if super::super::mail::orders(n)) => out.push(Atom::Is(a.clone(), false)),
                Shape::Bool => out.extend([true, false].map(|wanted| Atom::Is(a.clone(), wanted))),
                Shape::Int(width, _) => {
                    let counts = messages::unit(self.system, a) == messages::Unit::Messages;
                    let params = self.params.iter().filter(|(_, s)| !counts && matches!(s, Shape::Int(w, _) if w == width));
                    if matches!(a, Word::Local(_, n) | Word::Global(n) if n.ends_with(" variant")) {
                        out.extend([2, 3].iter().flat_map(|n| [Order::Eq, Order::Ne].map(|op| Atom::Compare(op, a.clone(), Word::Number(*n)))));
                    }
                    for c in [Word::Number(0), Word::Number(1)].iter().chain(params.map(|p| &p.0)) {
                        out.extend([Order::Eq, Order::Ne].map(|op| Atom::Compare(op, a.clone(), c.clone())));
                    }
                }
                Shape::MathInt => {}
            }
        }
        let every: Vec<&(Word, Shape)> = words.iter().chain(beside).collect();
        for (k, (a, shape)) in every.iter().enumerate().take(words.len()) {
            for (b, _) in every[k + 1..].iter().filter(|(_, other)| shape == other && *shape != Shape::Bool) {
                if !messages::comparable(self.system, a, b) {
                    continue;
                }
                out.extend(ORDERS.map(|op| Atom::Compare(op, a.clone(), b.clone())));
                let private = [a, b].iter().all(|w| matches!(w, Word::Local(..)));
                if private || *shape != Shape::Int(64, false) {
                    continue;
                }
                for span in &self.spans {
                    for (x, y) in [(a, b), (b, a)] {
                        let end = Word::Op(Arith::Plus, Box::new(y.clone()), Box::new(span.clone()));
                        out.extend([Order::Le, Order::Lt].map(|op| Atom::Compare(op, x.clone(), end.clone())));
                    }
                }
            }
        }
        out
    }

    pub(super) fn places(&self, slot: usize) -> Vec<u64> {
        let set = self.system.state.slots[slot].set;
        let boundary = self.system.locations[set].iter().enumerate().filter(|(_, l)| l.boundary).map(|(k, _)| k as u64);
        boundary.chain([self.system.world.procs[set].done]).collect()
    }

    /// Comparisons of each local in `mine` with the literal numbers (> 1) that this process writes to it.
    pub(super) fn written_locals(&self, terms: &Terms, slot: usize, mine: &Words) -> Vec<Atom> {
        let init = view(terms, &self.system.init);
        let nexts: Vec<View> = self.system.transitions.iter().filter(|t| t.slot == slot).map(|t| view(terms, &t.next)).collect();
        let mut out = Vec::new();
        for (word, shape) in mine {
            let (Word::Local(_, name), Shape::Int(width, _)) = (word, shape) else { continue };
            if messages::unit(self.system, word) == messages::Unit::Messages || name.ends_with(" variant") {
                continue;
            }
            let mut values = BTreeSet::new();
            let mut seen = BTreeSet::new();
            let mut collect = |v: &View| {
                if let Some((t, _)) = v.slots[slot].locals.get(name) {
                    literal_values(terms, *t, &mut values, &mut seen);
                }
            };
            collect(&init);
            for next in &nexts {
                collect(next);
            }
            for n in values.into_iter().filter(|n| *n > 1 && (*width == 64 || *n >> *width == 0)).take(WRITTEN) {
                out.extend([Order::Eq, Order::Ne].map(|op| Atom::Compare(op, word.clone(), Word::Number(n))));
            }
        }
        out
    }

    /// Comparisons of each local in `mine` with what this process compares with that only params decide,
    /// such as `N / 2`: a loop that goes on until enough voted leaves that said of its counter.
    fn limited(&self, terms: &Terms, slot: usize, mine: &Words) -> Vec<Atom> {
        let params: Vec<T> = self.system.params.iter().map(|(_, t, _)| *t).collect();
        let roots: Vec<T> = self.system.transitions.iter().filter(|t| t.slot == slot).flat_map(|t| t.when.iter().copied().chain([t.next.slots[slot].pc])).collect();
        let limits: Vec<(Word, u32)> = terms.limits(&roots, &params).into_iter().filter_map(|t| Some((made(terms, self.system, t)?, terms.width(t)))).take(LIMITS).collect();
        let mut out = Vec::new();
        for (word, shape) in mine {
            for (limit, _) in limits.iter().filter(|(_, width)| *shape == Shape::Int(*width, false)) {
                out.extend(ORDERS.map(|op| Atom::Compare(op, word.clone(), limit.clone())));
            }
        }
        out
    }

    /// The locals that some statement uses together with shared or aux state.
    pub(super) fn locals(&self, slot: usize) -> Words {
        let linked = &self.system.linked[self.system.state.slots[slot].set];
        let wanted = |n: &str| !ghostly(n) && (self.private || n.starts_with("__") || linked.contains(n.split(['.', '[', ' ']).next().unwrap_or(n)));
        let all = self.view.slots[slot].locals.iter().filter(|(n, _)| wanted(n));
        all.map(|(n, l)| (Word::Local(0, n.clone()), l.1)).collect()
    }
}

/// With `private`, facts read the locals that nothing relates to shared state, too.
pub fn guesses(terms: &mut Terms, system: &System<'_>, private: bool) -> Vec<Fact> {
    let view = watched(terms, system, &system.state);
    let params = system.params.iter().map(|(name, t, _)| (Word::Param(name.clone()), Shape::Int(terms.width(*t), false))).collect();
    let mut all = Guesses { system, view, private, params, spans: spans(terms, system), out: Vec::new() };
    for name in &system.tallied {
        all.put(&[], &[], Some(&Atom::Total(name.clone())));
    }
    let mut globals: Words = all.view.globals.iter().filter(|(n, _)| !ghostly(n)).map(|(n, l)| (Word::Global(n.clone()), l.1)).collect();
    if globals.len() > PAIRED {
        globals.retain(|(w, _)| !matches!(w, Word::Global(n) if n.contains('[')));
    }
    let everywhere = all.atoms(&globals, &Vec::new());
    for atom in &everywhere {
        all.put(&[], &[], Some(atom));
    }
    let mut seen = BTreeSet::new();
    let mut whos: Vec<(Who, usize)> = Vec::new();
    for (k, slot) in system.state.slots.iter().enumerate() {
        let who = if system.world.procs[slot.set].symbolic { Who::Any(slot.set) } else { Who::Slot(k) };
        if seen.insert(who) {
            whos.push((who, k));
        }
    }
    for (who, slot) in &whos {
        let mine = all.locals(*slot);
        let mut own = all.atoms(&mine, &globals);
        own.extend(all.written_locals(terms, *slot, &mine));
        own.extend(all.limited(terms, *slot, &mine));
        for atom in &own {
            all.put(&[*who], &[], Some(atom));
        }
        let small = |(w, s): &(Word, Shape)| private && matches!(s, Shape::Int(_, false)) && messages::unit(system, w) == messages::Unit::Any;
        let counters: Vec<Word> = mine.into_iter().filter(small).map(|(w, _)| w).collect();
        let bounds: Vec<Atom> = counters.iter().flat_map(|w| (1..=SMALL).map(|n| Atom::Compare(Order::Le, w.clone(), Word::Number(n)))).collect();
        for at in all.places(*slot) {
            all.put(&[*who], &[at], None);
            for atom in own.iter().chain(&everywhere).chain(&bounds) {
                all.put(&[*who], &[at], Some(atom));
            }
        }
    }
    turns(&mut all, terms, &whos, &globals);
    messages::guesses(&mut all, terms, &whos, (&globals, &everywhere));
    for (k, (who, slot)) in whos.iter().enumerate() {
        for (other, beside) in &whos[k..] {
            if who == other && matches!(who, Who::Slot(_)) {
                continue;
            }
            for p in all.places(*slot) {
                for q in all.places(*beside) {
                    all.put(&[*who, *other], &[p, q], None);
                }
            }
        }
    }
    all.out
}

/// Where a process waits until a shared word is a number that it holds, as for its ticket: no two hold the
/// same, and what the one whose turn it is changes is as it was, or the word is not yet at that number or at
/// the next that anyone will hold.
fn turns(all: &mut Guesses<'_>, terms: &Terms, whos: &[(Who, usize)], globals: &Words) {
    let awaited: Vec<_> = whos.iter().map(|(_, slot)| awaited(all, terms, *slot)).collect();
    for (k, ((who, slot), mine)) in whos.iter().zip(&awaited).enumerate() {
        for (word, own) in mine {
            let same = |w: &Word| globals.iter().find(|(g, _)| g == w).map(|(_, s)| *s);
            let next = globals.iter().filter(|(w, s)| w != word && Some(*s) == same(word)).map(|(w, _)| w.clone());
            let late: Vec<Atom> = std::iter::once(Word::Local(0, own.clone())).chain(next).map(|n| Atom::Compare(Order::Ne, word.clone(), n)).collect();
            let rest: Vec<Atom> = globals.iter().filter(|(w, _)| w != word).flat_map(|(w, s)| match s {
                Shape::Bool => vec![Atom::Is(w.clone(), true), Atom::Is(w.clone(), false)],
                Shape::Int(..) => [0, 1].map(|n| Atom::Compare(Order::Eq, w.clone(), Word::Number(n))).to_vec(),
                Shape::MathInt => Vec::new(),
            }).collect();
            for at in all.places(*slot) {
                for (atom, late) in rest.iter().flat_map(|a| late.iter().map(move |l| (a, l))) {
                    all.add(Fact::new(vec![*who], Vec::new(), vec![Atom::Here(0, at, false), atom.clone(), late.clone()]));
                }
            }
            for ((other, beside), theirs) in whos.iter().zip(&awaited).skip(k) {
                for (_, held) in theirs.iter().filter(|(w, _)| w == word && (who != other || matches!(who, Who::Any(_)))) {
                    let apart = Atom::Compare(Order::Ne, Word::Local(0, own.clone()), Word::Local(1, held.clone()));
                    let there = all.places(*beside);
                    for p in all.places(*slot) {
                        for q in &there {
                            all.put(&[*who, *other], &[p, *q], Some(&apart));
                        }
                    }
                }
            }
        }
    }
}

/// The shared words that a process waits to be equal to one of its locals, and that local.
fn awaited(all: &Guesses<'_>, terms: &Terms, slot: usize) -> Vec<(Word, String)> {
    let mut out = BTreeSet::new();
    for t in all.system.transitions.iter().filter(|t| t.slot == slot).flat_map(|t| &t.when) {
        let Some(("=", &[a, b])) = terms.applied(*t) else { continue };
        for (x, y) in [(a, b), (b, a)] {
            let word = all.view.globals.iter().find(|(n, l)| l.0 == x && !ghostly(n));
            let held = all.view.slots[slot].locals.iter().find(|(n, l)| l.0 == y && !ghostly(n));
            out.extend(word.zip(held).map(|((w, _), (h, _))| (Word::Global(w.clone()), h.clone())));
        }
    }
    out.into_iter().collect()
}

/// `t` as a word of a fact, if it is made of params and numbers.
fn made(terms: &Terms, system: &System<'_>, t: T) -> Option<Word> {
    if let Some((name, ..)) = system.params.iter().find(|p| p.1 == t) {
        return Some(Word::Param(name.clone()));
    }
    if let Some(n) = terms.as_bv(t) {
        return Some(Word::Number(n));
    }
    let (op, [a, b]) = terms.applied(t)? else { return None };
    let of = |op, b| Some(Word::Op(op, Box::new(made(terms, system, *a)?), Box::new(b)));
    match op {
        "bvadd" => of(Arith::Plus, made(terms, system, *b)?),
        "bvsub" => of(Arith::Minus, made(terms, system, *b)?),
        "bvurem" => of(Arith::Rem, made(terms, system, *b)?),
        "bvudiv" => of(Arith::Over, made(terms, system, *b)?),
        "bvlshr" => of(Arith::Over, Word::Number(1u64.checked_shl(terms.as_bv(*b)?.try_into().ok()?)?)),
        _ => None,
    }
}

fn literal_values(terms: &Terms, t: T, out: &mut BTreeSet<u64>, seen: &mut BTreeSet<T>) {
    if !seen.insert(t) {
        return;
    }
    if let Some(n) = terms.as_bv(t) {
        out.insert(n);
    } else if let Some(("ite", [_, a, b])) = terms.applied(t) {
        literal_values(terms, *a, out, seen);
        literal_values(terms, *b, out, seen);
    }
}

/// The params, or the values they are held at, that the program adds to or subtracts from words of
/// 64 bits.
pub fn spans(terms: &Terms, system: &System<'_>) -> Vec<Word> {
    let offset = |t| system.offsets.contains(t) && terms.width(*t) == 64;
    let free = system.params.iter().filter(|(_, t, _)| offset(t)).map(|(name, ..)| Word::Param(name.clone()));
    let held = system.pinned.iter().filter(|t| offset(t)).filter_map(|t| terms.as_bv(*t)).filter(|n| *n > 0);
    free.chain(held.map(Word::Number)).collect()
}
