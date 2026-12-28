//! Finds helper facts from the steps that break a claim, instead of guessing them up front.
//!
//! Every fact tried is assumed and must itself hold after every step. A step that breaks it gives
//! the state before, and the cheapest clause that excludes that state is tried next. The states of
//! small real runs say which clauses can be true at all. A state that no clause excludes is allowed
//! from then on, and so is the state after the step, so every fact that denies it goes. Nothing
//! here is trusted: the facts it returns are certified like any other guess.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use super::super::cover::{positions, Cover, LONG};
use super::super::facts::{
    choices, view, Arith, Atom, Cells, Fact, Leaves, Order, Shape, View, Who, Word,
};
use super::super::solver::{number, Halt, Solver, Verdict};
use super::super::steps::System;
use super::super::term::{Env, Terms, Value, T};
use super::plain::spans;
use super::relevance::{Kinds, Live};
use super::{all_instances, shown, Case, Search, PAIRED, WORKERS};

/// The queries answered at once, whatever the number of workers.
const BATCH: usize = 8;
/// A clause has at most two atoms more than this.
const DEEPEST: usize = 4;
/// The clauses considered against one state, and those of them that the solver tries.
const CHOICES: usize = 8;
const TRIED: usize = 5;
/// The breaking steps for which clauses are offered.
const OFFERED: usize = 2;
/// The recent breaking steps by which clauses are ranked before the solver sees them.
const STEPS: usize = 60;
/// The facts tried for a fact before it goes itself.
const PATIENCE: usize = 5;
/// The answers about one item that clauses found since may outdate, before it goes: short words
/// can overflow where long ones do not, so the solver and a [`Family`] may disagree on a state.
const AGAIN: usize = 50;
/// What clauses may cost and how far from a claim they may be, round after round. What nothing
/// within those bounds excludes is allowed, so an early round ends soon, and the facts that it
/// leaves standing prove each other and help the next.
const ROUNDS: [(u32, usize); 8] = [
    (5, 3),
    (7, 3),
    (7, 6),
    (9, 6),
    (9, 12),
    (12, 12),
    (12, 24),
    (16, 48),
];
/// The array cells at which a state of a real run is read.
const SEEN: u64 = 5;
const MOST_ATOMS: usize = 6000;
const MOST_COVERS: usize = 200;
/// The rows that one wrong clause adds to its table, and those kept for the next state.
const TOLD: usize = 4;
const TELLING: usize = 200;
/// Constants from here on would not fit the short words of a search.
const BIG: u64 = 128;

/// Where a process is, if known, and its locals.
type Spot = (Option<u64>, Vec<Option<u64>>);

/// The words of one state, in the order of a [`Layout`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Point {
    /// Nothing where the word has no meaning, or where nothing reads it any more.
    globals: Vec<Option<u64>>,
    /// Each array's length and the cells about which something is known.
    arrays: Vec<(u64, BTreeMap<u64, u64>)>,
    slots: Vec<Option<Spot>>,
}

/// A word by name.
struct Leaf {
    name: String,
    guard: Option<(usize, u64)>,
    /// The state lacks it: its block has not begun or is over.
    missing: bool,
}

/// The option or result above a word, by its place among `names`, and what makes the word real.
fn guard(name: &str, names: &[&String]) -> Option<(usize, u64)> {
    let at = name.rfind(".unwrap")?;
    let place = |tail: &str| {
        names
            .iter()
            .position(|n| **n == format!("{}{tail}", &name[..at]))
    };
    if name[at..].starts_with(".unwrap_err") {
        return place(".is_ok()").map(|k| (k, 0));
    }
    place(".is_some()")
        .or_else(|| place(".is_ok()"))
        .map(|k| (k, 1))
}

/// How to ask for every word of a state: those that `now` has, in its order.
struct Layout {
    globals: Vec<Leaf>,
    arrays: Vec<Option<usize>>,
    slots: Vec<Vec<Leaf>>,
    at: usize,
    asked: Vec<(T, Shape)>,
}

fn leaves(now: &Leaves, found: &Leaves, asked: &mut Vec<(T, Shape)>) -> Vec<Leaf> {
    let names: Vec<&String> = now.keys().collect();
    let mut out = Vec::new();
    for (name, (old, shape)) in now {
        let here = found.get(name).map(|l| l.0);
        asked.push((here.unwrap_or(*old), *shape));
        out.push(Leaf {
            name: name.clone(),
            guard: guard(name, &names),
            missing: here.is_none(),
        });
    }
    out
}

fn layout(terms: &mut Terms, system: &System<'_>, now: &View, view: &View, at: &[T]) -> Layout {
    let mut asked = Vec::new();
    let mut globals = leaves(&now.globals, &view.globals, &mut asked);
    for (name, t, _) in &system.params {
        asked.push((*t, Shape::Int(terms.width(*t), false)));
        globals.push(Leaf {
            name: name.clone(),
            guard: None,
            missing: false,
        });
    }
    asked.extend(at.iter().map(|t| (*t, LONG)));
    let mut arrays = Vec::new();
    for (name, old) in &now.arrays {
        let row = view.arrays.get(name).unwrap_or(old);
        match &row.cells {
            Cells::Words { words, len } => {
                asked.push((*len, LONG));
                asked.extend(at.iter().map(|t| (terms.select(*words, *t), row.shape)));
                arrays.push(None);
            }
            Cells::Parts(parts) => {
                asked.extend(parts.iter().map(|t| (*t, row.shape)));
                arrays.push(Some(parts.len()));
            }
        }
    }
    let mut slots = Vec::new();
    for (slot, old) in view.slots.iter().zip(&now.slots) {
        asked.extend([(slot.exists, Shape::Bool), (slot.pc, Shape::Int(16, false))]);
        slots.push(leaves(&old.locals, &slot.locals, &mut asked));
    }
    Layout {
        globals,
        arrays,
        slots,
        at: at.len(),
        asked,
    }
}

impl Layout {
    /// The cells asked for, by their place, that lie beyond their array where the words are `values`.
    fn beyond(&self, values: &[u64]) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        let first = self.globals.len();
        let mut place = first + self.at;
        for parts in &self.arrays {
            let Some(count) = parts else {
                let len = values[place];
                out.extend(
                    (0..self.at)
                        .filter(|k| values[first + k] >= len)
                        .map(|k| place + 1 + k),
                );
                place += 1 + self.at;
                continue;
            };
            place += count;
        }
        out
    }

    /// What is left of `point` without the words, by their place among those asked for, that `used`
    /// lacks.
    fn part(&self, point: &Point, used: &BTreeSet<usize>) -> Point {
        let mut at = 0;
        let mut next = || {
            at += 1;
            used.contains(&(at - 1))
        };
        let mut out = point.clone();
        out.globals.iter_mut().for_each(|v| {
            if !next() {
                *v = None
            }
        });
        for _ in 0..self.at {
            next();
        }
        for (parts, (_, cells)) in self.arrays.iter().zip(&mut out.arrays) {
            match parts {
                None => {
                    next();
                    let kept: Vec<bool> = (0..self.at).map(|_| next()).collect();
                    if !kept.contains(&true) {
                        cells.clear();
                    }
                }
                Some(count) => (0..*count as u64).for_each(|k| {
                    if !next() {
                        cells.remove(&k);
                    }
                }),
            }
        }
        for (leaves, slot) in self.slots.iter().zip(&mut out.slots) {
            next();
            let place = next();
            let kept: Vec<bool> = leaves.iter().map(|_| next()).collect();
            if let Some((here, words)) = slot {
                *here = here.filter(|_| place);
                words.iter_mut().zip(kept).for_each(|(v, kept)| {
                    if !kept {
                        *v = None
                    }
                });
            }
        }
        out
    }

    /// The state in which the words asked for have these values, as a script writes them.
    fn point(&self, terms: &Terms, values: &[u64], live: &Live) -> Point {
        let mut values = values
            .iter()
            .zip(&self.asked)
            .map(|(v, (_, shape))| match shape {
                Shape::Int(w, signed) => terms.lengthened(*w, *signed, *v),
                Shape::Bool => *v,
            });
        let mut take = |n: usize| -> Vec<u64> { values.by_ref().take(n).collect() };
        let real = |leaves: &[Leaf], values: &[u64], k: usize| {
            !leaves[k].missing
                && leaves[k]
                    .guard
                    .is_none_or(|(by, wanted)| values[by] == wanted)
        };
        let words = take(self.globals.len());
        let globals = (0..words.len())
            .map(|k| real(&self.globals, &words, k).then_some(words[k]))
            .collect();
        let at = take(self.at);
        let mut arrays = Vec::new();
        for parts in &self.arrays {
            arrays.push(match parts {
                None => {
                    let len = take(1)[0];
                    (
                        len,
                        at.iter()
                            .copied()
                            .zip(take(self.at))
                            .filter(|(k, _)| *k < len)
                            .collect(),
                    )
                }
                Some(count) => (*count as u64, (0..).zip(take(*count)).collect()),
            });
        }
        let mut slots = Vec::new();
        for (slot, leaves) in self.slots.iter().enumerate() {
            let head = take(2);
            let words = take(leaves.len());
            let seen = |k: usize| {
                (real(leaves, &words, k) && live.reads(slot, head[1], &leaves[k].name))
                    .then_some(words[k])
            };
            slots.push(
                (head[0] == 1).then(|| (Some(head[1]), (0..words.len()).map(seen).collect())),
            );
        }
        Point {
            globals,
            arrays,
            slots,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Read {
    Global(usize),
    Local(usize, usize),
    Cell,
    Element(usize),
    Number(u64),
    Op(Arith, usize, usize),
}

#[derive(Clone, Copy, Debug)]
enum Test {
    Here(usize, u64),
    Is(usize),
    Compare(Order, usize, usize),
}

/// Truth values of a family's atoms at one choice of processes and cell.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Bits {
    holds: Box<[u64]>,
    known: Box<[u64]>,
}

impl Vocabulary<'_> {
    /// The constants used with a kind, and the sums of two of them.
    fn near(&self, kind: Option<usize>) -> BTreeSet<u64> {
        let used: Vec<u64> = self
            .kinds
            .numbers(kind)
            .into_iter()
            .flatten()
            .copied()
            .chain([1])
            .collect();
        used.iter()
            .copied()
            .chain(
                used.iter()
                    .flat_map(|a| used.iter().map(move |b| a.wrapping_add(*b))),
            )
            .collect()
    }
}

/// The clauses over one choice of quantified names, with the atoms they may use.
struct Family {
    who: Vec<Who>,
    picks: Vec<Vec<usize>>,
    /// The array whose length bounds the quantified cell, and the others of that length.
    cell: Option<usize>,
    words: Vec<(Word, Shape)>,
    reads: Vec<Read>,
    kinds: Vec<Option<usize>>,
    tests: Vec<Test>,
    /// What a literal costs, when the atom is false and when it is true at the excluded state.
    costs: Vec<[u32; 2]>,
    real: Vec<Bits>,
    /// How many of those a run reaches. The rest are allowed only for want of a cheap clause.
    reached: usize,
    seen: HashSet<Bits>,
    /// The rows that ruled out some clause: those most likely to rule out the next.
    telling: Vec<usize>,
}

/// What the excluded state looks like: atoms with the truth values that a clause denies.
type Cube = Vec<(usize, bool)>;

struct Clause {
    family: usize,
    cube: Cube,
    fact: Fact,
    alive: bool,
    /// What it was tried for, and how many facts are between it and a claim. The same condition
    /// one position earlier is no further away.
    parent: Item,
    depth: usize,
    /// How many facts tried for it were dropped.
    failed: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Item {
    Goal(usize),
    Clause(usize),
}

struct Vocabulary<'v> {
    view: &'v View,
    kinds: &'v Kinds,
    /// What the program adds to positions, and what it takes remainders by.
    spans: Vec<Word>,
    moduli: Vec<Word>,
    /// The width of each param.
    widths: Vec<u32>,
}

impl Family {
    fn new(
        system: &System<'_>,
        vocabulary: &Vocabulary<'_>,
        who: Vec<Who>,
        cell: Option<usize>,
        linked: &dyn Fn(usize, &str) -> bool,
    ) -> Self {
        let (view, kinds) = (vocabulary.view, vocabulary.kinds);
        let picks = choices(system, &who);
        let mut out = Family {
            who,
            picks,
            cell,
            words: Vec::new(),
            reads: Vec::new(),
            kinds: Vec::new(),
            tests: Vec::new(),
            costs: Vec::new(),
            real: Vec::new(),
            reached: 0,
            seen: HashSet::new(),
            telling: Vec::new(),
        };
        let few = view.globals.len() <= PAIRED;
        for (k, (name, (t, shape))) in view.globals.iter().enumerate() {
            if few && vocabulary.moduli.is_empty() || !name.contains('[') {
                out.word(
                    Word::Global(name.clone()),
                    *shape,
                    kinds.word(*t),
                    Read::Global(k),
                );
            }
        }
        let mut bools = Vec::new();
        for role in 0..out.who.len() {
            let Some(slot) = out.picks.first().map(|p| p[role]) else {
                break;
            };
            for at in 0..=system.world.procs[system.state.slots[slot].set].done {
                let real = system.locations[system.state.slots[slot].set]
                    .get(at as usize)
                    .is_none_or(|l| l.boundary);
                if real {
                    out.test(Test::Here(role, at), [5, 1]);
                }
            }
            for (k, (name, (t, shape))) in view.slots[slot].locals.iter().enumerate() {
                if linked(slot, name) {
                    out.word(
                        Word::Local(role, name.clone()),
                        *shape,
                        kinds.word(*t),
                        Read::Local(role, k),
                    );
                }
            }
        }
        if let Some(array) = cell {
            let lens: Vec<(&String, &super::super::facts::Row)> = view.arrays.iter().collect();
            let kind = if let Cells::Words { words, .. } = &lens[array].1.cells {
                kinds.index(*words)
            } else {
                None
            };
            out.word(Word::Cell(0), Shape::Int(64, false), kind, Read::Cell);
            for (k, (name, row)) in lens.iter().enumerate() {
                if length(row) == length(lens[array].1) {
                    let kind = match &row.cells {
                        Cells::Words { words, .. } => kinds.elements(*words),
                        Cells::Parts(parts) => kinds.word(parts[0]),
                    };
                    out.word(
                        Word::At((*name).clone(), Box::new(Word::Cell(0))),
                        row.shape,
                        kind,
                        Read::Element(k),
                    );
                }
            }
        }
        let own = out.words.len();
        let mut classes: Vec<(Shape, Option<usize>)> = Vec::new();
        for k in 0..own {
            let class = (out.words[k].1, out.kinds[k]);
            if class.0 != Shape::Bool && !classes.contains(&class) {
                classes.push(class);
            }
        }
        for (shape, kind) in classes {
            let Shape::Int(w, signed) = shape else {
                continue;
            };
            let used = kinds.numbers(kind).into_iter().flatten().copied();
            for n in BTreeSet::from([0, 1])
                .into_iter()
                .chain(used.filter(|n| *n > 1 && *n < BIG).take(6))
                .filter(|n| w == 64 || *n < (1 << w))
            {
                out.word(Word::Number(n), shape, kind, Read::Number(n));
            }
            for (k, (name, t, _)) in system.params.iter().enumerate() {
                if !signed && w == vocabulary.widths[k] && kind.is_some() && kinds.word(*t) == kind
                {
                    out.word(
                        Word::Param(name.clone()),
                        shape,
                        kind,
                        Read::Global(view.globals.len() + k),
                    );
                }
            }
        }
        let plain = out.words.len();
        for (k, (_, shape)) in out.words.iter().enumerate().take(own) {
            if *shape == Shape::Bool {
                bools.push(k);
            }
        }
        for k in bools {
            out.test(Test::Is(k), [2, 2]);
        }
        for a in 0..own {
            for b in a + 1..plain {
                if out.words[a].1 == out.words[b].1
                    && out.words[a].1 != Shape::Bool
                    && out.kinds[a] == out.kinds[b]
                {
                    out.ordered(a, b, 0);
                }
            }
        }
        let long = Shape::Int(64, false);
        if out.who.len() < 2 {
            for span in &vocabulary.spans {
                let Some(shift) = out.constant(span, system, view, kinds) else {
                    continue;
                };
                let kind = out.kinds[shift];
                let used = |k: Option<usize>| match span {
                    Word::Number(1) => true,
                    Word::Number(n) => vocabulary.near(k).contains(n),
                    _ => kind.is_some() && k == kind,
                };
                let shifted: Vec<Option<usize>> = (0..own)
                    .map(|k| {
                        let (w, shape) = out.words[k].clone();
                        (shape == long && !matches!(w, Word::Cell(_)) && used(out.kinds[k])).then(
                            || {
                                let kind = out.kinds[k];
                                out.word(
                                    Word::Op(Arith::Plus, Box::new(w), Box::new(span.clone())),
                                    long,
                                    kind,
                                    Read::Op(Arith::Plus, k, shift),
                                )
                            },
                        )
                    })
                    .collect();
                for a in 0..own {
                    for (b, more) in shifted.iter().enumerate() {
                        if let (true, true, Some(more)) = (
                            a != b && out.kinds[a] == out.kinds[b],
                            shifted[a].is_some(),
                            more,
                        ) {
                            out.ordered(a, *more, 1);
                        }
                    }
                }
            }
        }
        for modulus in &vocabulary.moduli {
            let Some(by) = out.constant(modulus, system, view, kinds) else {
                continue;
            };
            let mut rests: Vec<usize> = out
                .words
                .iter()
                .position(|w| matches!(w.0, Word::Cell(_)))
                .into_iter()
                .collect();
            for k in 0..own {
                let (w, shape) = out.words[k].clone();
                if shape == long && matches!(w, Word::Local(..) | Word::At(..)) {
                    let rest = out.word(
                        Word::Op(Arith::Rem, Box::new(w), Box::new(modulus.clone())),
                        long,
                        None,
                        Read::Op(Arith::Rem, k, by),
                    );
                    rests.push(rest);
                }
            }
            for (n, a) in rests.iter().enumerate() {
                for b in &rests[n + 1..] {
                    out.test(Test::Compare(Order::Eq, *a, *b), [2, 2]);
                }
            }
        }
        out.tests.truncate(MOST_ATOMS);
        out.costs.truncate(MOST_ATOMS);
        out
    }

    fn word(&mut self, word: Word, shape: Shape, kind: Option<usize>, read: Read) -> usize {
        self.words.push((word, shape));
        self.kinds.push(kind);
        self.reads.push(read);
        self.words.len() - 1
    }

    fn constant(
        &mut self,
        w: &Word,
        system: &System<'_>,
        view: &View,
        kinds: &Kinds,
    ) -> Option<usize> {
        let long = Shape::Int(64, false);
        let mut kind = None;
        let read = match w {
            Word::Number(n) => Read::Number(*n),
            Word::Param(name) => {
                let k = system.params.iter().position(|p| p.0 == *name)?;
                kind = kinds.word(system.params[k].1);
                Read::Global(view.globals.len() + k)
            }
            Word::Op(op, a, b) => {
                let (a, b) = (
                    self.constant(a, system, view, kinds)?,
                    self.constant(b, system, view, kinds)?,
                );
                kind = self.kinds[a].or(self.kinds[b]);
                Read::Op(*op, a, b)
            }
            _ => return None,
        };
        Some(self.word(w.clone(), long, kind, read))
    }

    fn test(&mut self, test: Test, costs: [u32; 2]) {
        self.tests.push(test);
        self.costs.push(costs);
    }

    fn ordered(&mut self, a: usize, b: usize, more: u32) {
        self.test(Test::Compare(Order::Eq, a, b), [2 + more, 3 + more]);
        if self.words[b].0 != Word::Number(0) {
            self.test(Test::Compare(Order::Lt, a, b), [2 + more; 2]);
            self.test(Test::Compare(Order::Lt, b, a), [2 + more; 2]);
        }
    }

    fn bits(&self, point: &Point, picked: &[usize], cell: u64) -> Option<Bits> {
        let slots: Vec<&Spot> = picked
            .iter()
            .map(|k| point.slots[*k].as_ref())
            .collect::<Option<_>>()?;
        let mut values: Vec<Option<u64>> = Vec::with_capacity(self.words.len());
        for read in &self.reads {
            values.push(match *read {
                Read::Global(k) => point.globals[k],
                Read::Local(role, k) => slots[role].1[k],
                Read::Cell => Some(cell),
                Read::Element(k) => point.arrays[k].1.get(&cell).copied(),
                Read::Number(n) => Some(n),
                Read::Op(op, a, b) => values[a].zip(values[b]).map(|(a, b)| match op {
                    Arith::Plus if a <= u64::from(u8::MAX) => {
                        a.wrapping_add(b) & u64::from(u8::MAX)
                    }
                    Arith::Plus => a.wrapping_add(b),
                    Arith::Rem => a.checked_rem(b).unwrap_or(a),
                }),
            });
        }
        let size = self.tests.len().div_ceil(64);
        let (mut holds, mut known) = (vec![0u64; size], vec![0u64; size]);
        for (n, test) in self.tests.iter().enumerate() {
            let value = match *test {
                Test::Here(role, at) => slots[role].0.map(|here| here == at),
                Test::Is(w) => values[w].map(|v| v == 1),
                Test::Compare(op, a, b) => values[a]
                    .zip(values[b])
                    .map(|(x, y)| op.holds(x, y, self.words[a].1)),
            };
            if let Some(value) = value {
                known[n / 64] |= 1 << (n % 64);
                holds[n / 64] |= u64::from(value) << (n % 64);
            }
        }
        Some(Bits {
            holds: holds.into(),
            known: known.into(),
        })
    }

    /// The point as every choice of processes and cell sees it.
    fn sights(&self, point: &Point) -> Vec<Bits> {
        let cells: Vec<u64> = match self.cell {
            None => vec![0],
            Some(array) => point.arrays[array].1.keys().copied().collect(),
        };
        let mut out: Vec<Bits> = Vec::new();
        for picked in &self.picks {
            for cell in &cells {
                if let Some(bits) = self.bits(point, picked, *cell) {
                    if !out.contains(&bits) {
                        out.push(bits);
                    }
                }
            }
        }
        out
    }

    fn denied(&self, cube: &Cube, sight: &Bits) -> bool {
        cube.iter()
            .all(|(n, v)| bit(&sight.known, *n) && bit(&sight.holds, *n) == *v)
    }

    /// Whether a clause that denies `cube` may be false at `sight`.
    fn wrong(&self, cube: &Cube, sight: &Bits) -> bool {
        cube.iter()
            .all(|(n, v)| !bit(&sight.known, *n) || bit(&sight.holds, *n) == *v)
    }

    fn fact(&self, cube: &Cube, view: &View) -> Fact {
        let any = cube
            .iter()
            .map(|(n, held)| match self.tests[*n] {
                Test::Here(role, at) => Atom::Here(role, at, !held),
                Test::Is(w) => Atom::Is(self.words[w].0.clone(), !held),
                Test::Compare(op, a, b) => Atom::Compare(
                    if *held { op.negated() } else { op },
                    self.words[a].0.clone(),
                    self.words[b].0.clone(),
                ),
            })
            .collect();
        let cells = self
            .cell
            .iter()
            .filter_map(|k| view.arrays.keys().nth(*k).cloned())
            .collect();
        Fact::new(self.who.clone(), cells, any)
    }
}

fn length(row: &super::super::facts::Row) -> Result<T, usize> {
    match &row.cells {
        Cells::Words { len, .. } => Ok(*len),
        Cells::Parts(parts) => Err(parts.len()),
    }
}

fn bit(words: &[u64], n: usize) -> bool {
    words[n / 64] >> (n % 64) & 1 == 1
}

/// Sets of atoms by cost, the cheapest first.
type Choices = Vec<(u32, Vec<usize>)>;

/// What the next choice must cost less than.
fn limit(all: &Choices, most: u32) -> u32 {
    if all.len() < CHOICES {
        most
    } else {
        all[CHOICES - 1].0.min(most)
    }
}

fn enter(all: &mut Choices, most: u32, cost: u32, atoms: Vec<usize>) {
    let entry = (cost, atoms);
    if cost < limit(all, most) {
        if let Err(at) = all.binary_search(&entry) {
            all.insert(at, entry);
            all.truncate(CHOICES);
        }
    }
}

/// The atoms in which each row differs from the excluded state: a clause needs one from each.
struct Table<'t> {
    family: &'t Family,
    sight: &'t Bits,
    size: usize,
    rows: Vec<u64>,
}

impl Table<'_> {
    fn new<'t>(family: &'t Family, sight: &'t Bits) -> Table<'t> {
        let mut out = Table {
            family,
            sight,
            size: sight.known.len(),
            rows: Vec::new(),
        };
        family.telling.iter().for_each(|k| out.add(*k));
        out
    }

    fn add(&mut self, row: usize) {
        let row = &self.family.real[row];
        self.rows
            .extend((0..self.size).map(|w| {
                (row.holds[w] ^ self.sight.holds[w]) & self.sight.known[w] & row.known[w]
            }));
    }

    /// Cheap cubes of `depth` choices that no reached state is in, and the rows this took.
    fn solve(&mut self, depth: usize, most: u32, told: &mut Vec<usize>) -> Vec<(u32, Cube)> {
        loop {
            let mut found: Vec<(u32, Cube)> = self
                .more(&self.all(), depth, most)
                .into_iter()
                .map(|(cost, atoms)| (cost, self.cube(&atoms)))
                .collect();
            let before = told.len();
            found.retain(|(_, cube)| {
                let wrong = self
                    .family
                    .real
                    .iter()
                    .enumerate()
                    .filter(|(_, row)| self.family.wrong(cube, row))
                    .map(|(k, _)| k);
                let wrong: Vec<usize> = wrong.take(TOLD).collect();
                let fine = wrong.is_empty();
                told.extend(wrong);
                fine
            });
            if told.len() == before {
                return found;
            }
            let mut more = told[before..].to_vec();
            more.sort_unstable();
            more.dedup();
            more.into_iter().for_each(|k| self.add(k));
        }
    }

    fn cost(&self, n: usize) -> u32 {
        self.family.costs[n][usize::from(bit(&self.sight.holds, n))]
    }

    /// The cheapest few of the atoms in `any`.
    fn cheapest(&self, any: &[u64]) -> Vec<usize> {
        let mut all: Vec<(u32, usize)> = Vec::new();
        for (w, word) in any.iter().enumerate() {
            let mut left = *word;
            while left != 0 {
                let n = w * 64 + left.trailing_zeros() as usize;
                left &= left - 1;
                all.push((self.cost(n), n));
            }
        }
        all.sort_unstable();
        all.truncate(CHOICES);
        all.into_iter().map(|a| a.1).collect()
    }

    /// The atoms that every row in `rows` without `except` differs in.
    fn shared(&self, rows: &[u32], except: Option<usize>, out: &mut [u64]) -> bool {
        out.copy_from_slice(&self.sight.known);
        for r in rows {
            let row = &self.rows[*r as usize * self.size..][..self.size];
            if except.is_some_and(|n| bit(row, n)) {
                continue;
            }
            let mut left = 0;
            for (o, w) in out.iter_mut().zip(row) {
                *o &= w;
                left |= *o;
            }
            if left == 0 {
                return false;
            }
        }
        true
    }

    fn all(&self) -> Vec<u32> {
        (0..(self.rows.len() / self.size.max(1)) as u32).collect()
    }

    /// Pairs of atoms, or single ones, that tell the state from all of `rows`, the cheapest first.
    fn few(&self, rows: &[u32], most: u32) -> Choices {
        let mut any = vec![0u64; self.size];
        let mut out = Choices::new();
        if self.shared(rows, None, &mut any) {
            for n in self.cheapest(&any) {
                enter(&mut out, most, self.cost(n), vec![n]);
            }
            return out;
        }
        for n in 0..self.family.tests.len() {
            if !bit(&self.sight.known, n) || limit(&out, most) <= self.cost(n) + 1 {
                continue;
            }
            if self.shared(rows, Some(n), &mut any) {
                for m in self.cheapest(&any) {
                    enter(
                        &mut out,
                        most,
                        self.cost(n) + self.cost(m),
                        vec![n.min(m), n.max(m)],
                    );
                }
            }
        }
        out
    }

    /// `depth` atoms that tell the most rows apart, then one or two for the rest.
    fn more(&self, rows: &[u32], depth: usize, most: u32) -> Choices {
        if depth == 0 {
            return self.few(rows, most);
        }
        let mut out = Choices::new();
        if most < 2 * depth as u32 + 2 {
            return out;
        }
        let mut hits = vec![0u32; self.family.tests.len()];
        for r in rows {
            for (w, word) in self.rows[*r as usize * self.size..][..self.size]
                .iter()
                .enumerate()
            {
                let mut left = *word;
                while left != 0 {
                    hits[w * 64 + left.trailing_zeros() as usize] += 1;
                    left &= left - 1;
                }
            }
        }
        let mut order: Vec<usize> = (0..hits.len()).filter(|n| hits[*n] > 0).collect();
        order.sort_by_key(|n| (std::cmp::Reverse(hits[*n] / self.cost(*n)), *n));
        for n in order.into_iter().take(if depth == 1 { 10 } else { 4 }) {
            let rest: Vec<u32> = rows
                .iter()
                .copied()
                .filter(|r| !bit(&self.rows[*r as usize * self.size..][..self.size], n))
                .collect();
            let left = limit(&out, most).saturating_sub(self.cost(n));
            for (cost, mut atoms) in self.more(&rest, depth - 1, left) {
                atoms.push(n);
                atoms.sort_unstable();
                enter(&mut out, most, cost + self.cost(n), atoms);
            }
        }
        out
    }

    fn cube(&self, atoms: &[usize]) -> Cube {
        let mut out: Cube = atoms
            .iter()
            .map(|n| (*n, bit(&self.sight.holds, *n)))
            .collect();
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// A cover that no reached state contradicts, with the bounds of its set.
struct Counted {
    cover: Cover,
    set: (Word, Word),
}

/// The covers over the program's positions that some run needs and none contradicts, first those
/// that say the most. Each is also tried without the positions where a run has seen a process with
/// a number outside the range: there it may have read the number and not yet have taken it.
fn covers(
    search: &mut Search<'_, '_>,
    now: &View,
    kinds: &Kinds,
    spans: &[Word],
    live: &Live,
    linked: &dyn Fn(usize, &str) -> bool,
) -> Vec<Counted> {
    let system = search.system;
    let long: Vec<(&String, Option<usize>)> = now
        .globals
        .iter()
        .filter(|(n, l)| l.1 == LONG && !n.contains('['))
        .map(|(n, l)| (n, kinds.word(l.0)))
        .filter(|l| l.1.is_some())
        .collect();
    let mut all = Vec::new();
    for (set, shape) in system
        .world
        .procs
        .iter()
        .enumerate()
        .filter(|(_, p)| p.domain.is_some())
    {
        let Some(slot) = system.state.slots.iter().position(|s| s.set == set) else {
            continue;
        };
        let named = |t: T| {
            system
                .params
                .iter()
                .find(|p| p.1 == t)
                .map(|p| Word::Param(p.0.clone()))
                .or_else(|| search.terms.as_bv(t).map(Word::Number))
        };
        let Some(ends) = named(shape.lo).zip(named(shape.hi)) else {
            continue;
        };
        for (local, (t, shape)) in &now.slots[slot].locals {
            if *shape != LONG || *t == system.state.slots[slot].index || !linked(slot, local) {
                continue;
            }
            let alike = |k: Option<usize>| k == kinds.word(*t);
            let done = system.world.procs[set].done;
            let away: Vec<u64> = positions(system, set)
                .into_iter()
                .filter(|at| *at != done && !live.reads(slot, *at, local))
                .collect();
            let mut ways = vec![away, Vec::new()];
            ways.dedup();
            for (to, _) in long.iter().filter(|g| alike(g.1)) {
                let mut froms = vec![Word::Number(0)];
                for (from, _) in long.iter().filter(|g| alike(g.1) && g.0 != *to) {
                    let from = Word::Global((*from).clone());
                    froms.push(from.clone());
                    froms.extend(spans.iter().map(|s| plus(&from, s)));
                }
                for from in froms {
                    let cover = |away: &Vec<u64>| Cover {
                        set,
                        local: local.clone(),
                        away: away.clone(),
                        from: from.clone(),
                        to: Word::Global((*to).clone()),
                    };
                    all.push((ways.iter().map(cover).collect::<Vec<Cover>>(), ends.clone()));
                }
            }
        }
    }
    all.truncate(MOST_COVERS);
    let mut pick = Value::zero;
    let mut out = Vec::new();
    for (cover, set) in all
        .into_iter()
        .flat_map(|(ways, set)| ways.into_iter().map(move |c| (c, set.clone())))
    {
        let twin = |c: &(std::cmp::Reverse<u64>, Counted)| {
            (&c.1.cover.local, &c.1.cover.from, &c.1.cover.to)
                == (&cover.local, &cover.from, &cover.to)
                && c.1.cover.set == cover.set
        };
        if out.iter().any(twin) {
            continue;
        }
        let Some((from, to)) = cover.ends(&mut search.terms, system, now) else {
            continue;
        };
        let holders: Vec<(T, T, T)> = (0..now.slots.len())
            .filter(|k| system.state.slots[*k].set == cover.set)
            .map(|k| {
                (
                    now.slots[k].exists,
                    now.slots[k].pc,
                    now.slots[k].locals[&cover.local].0,
                )
            })
            .collect();
        let mut seen = |search: &mut Search<'_, '_>, away: &[u64]| {
            let (mut said, mut outside) = (0, BTreeSet::new());
            let mut reached = std::mem::take(&mut search.reached);
            let true_there = reached.iter_mut().all(|env| {
                let mut value = |t: T| search.terms.value(t, env, &mut pick).word();
                let (from, to) = (value(from), value(to));
                let mine = holders
                    .iter()
                    .map(|(e, pc, l)| (value(*e), value(*pc), value(*l)))
                    .filter(|(e, pc, _)| *e == 1 && !away.contains(pc));
                let (held, other): (Vec<_>, Vec<_>) = mine.partition(|h| (from..to).contains(&h.2));
                outside.extend(other.iter().map(|h| h.1));
                said += to.saturating_sub(from);
                (from..to).all(|n| held.iter().any(|h| h.2 == n))
            });
            search.reached = reached;
            (true_there && said > 0).then_some((said, outside))
        };
        let Some((said, outside)) = seen(search, &cover.away) else {
            continue;
        };
        let mut away: Vec<u64> = cover.away.iter().copied().chain(outside).collect();
        away.sort_unstable();
        away.dedup();
        if away.len() > cover.away.len() && seen(search, &away).is_some() {
            out.push((
                std::cmp::Reverse(said),
                Counted {
                    cover: Cover {
                        away,
                        ..cover.clone()
                    },
                    set: set.clone(),
                },
            ));
        }
        out.push((std::cmp::Reverse(said), Counted { cover, set }));
    }
    out.sort_by_key(|c| c.0);
    out.into_iter().map(|c| c.1).collect()
}

/// One step as the search asks about it.
struct Stage {
    before: Layout,
    after: Layout,
    pre: View,
    post: View,
}

enum Answer {
    /// With the assumptions used, if the solver says which.
    Holds(Option<Vec<Item>>),
    Unknown,
    Breaks(Box<Break>),
}

/// A step that breaks what was to be shown.
struct Break {
    before: Point,
    after: Point,
    /// The words of the state before that make it do so.
    cause: Point,
}

struct Query {
    case: usize,
    given: Vec<T>,
    assumed: Vec<(Item, T)>,
    shown: Vec<T>,
}

pub struct Directed<'d, 's, 'a> {
    search: &'d mut Search<'s, 'a>,
    /// The initial states, then every step.
    cases: Vec<Case>,
    stages: Vec<Stage>,
    families: Vec<Family>,
    clauses: Vec<Clause>,
    view: View,
    live: Live,
    covers: Vec<Counted>,
    /// The goals that are not mere suggestions, and all those that no real run refutes.
    claims: Vec<usize>,
    wanted: Vec<bool>,
    proving: Vec<bool>,
    /// What is left to show, the last first: that an item holds after a step or at the start.
    pending: Vec<(Item, usize)>,
    /// What each that was shown rests on.
    shown: HashMap<(Item, usize), BTreeSet<Item>>,
    /// Recent steps that broke something.
    steps: Vec<(Point, Point)>,
    cached: HashMap<(usize, usize, bool), Vec<T>>,
    refused: HashSet<Fact>,
    /// How often a step broke each of them from a state that a clause excludes by now.
    again: HashMap<(Item, usize), usize>,
    /// The facts dropped at this cost.
    gone: HashSet<Fact>,
    /// What a clause may cost, and how far from a claim it may be.
    most: u32,
    deepest: usize,
}

impl<'d, 's, 'a> Directed<'d, 's, 'a> {
    pub fn new(
        search: &'d mut Search<'s, 'a>,
        start: Case,
        steps: Vec<Case>,
        proving: Vec<bool>,
    ) -> Result<Self, Halt> {
        let system = search.system;
        let now = view(&search.terms, &system.state);
        let mut cases = vec![start];
        cases.extend(steps);
        let mut stages = Vec::new();
        for (n, case) in cases.iter().enumerate() {
            let terms = &mut search.terms;
            let mut pre_state = system.state.clone();
            let post = match n.checked_sub(1).map(|k| &system.transitions[k]) {
                None => view(terms, &system.init),
                Some(step) => {
                    pre_state.slots[step.slot].pc = terms.bv(16, step.from as u64);
                    view(terms, &step.next)
                }
            };
            let pre = view(terms, if n == 0 { &system.init } else { &pre_state });
            let (before, after) = (
                layout(terms, system, &now, &pre, &case.at),
                layout(terms, system, &now, &post, &case.at),
            );
            stages.push(Stage {
                before,
                after,
                pre,
                post,
            });
        }
        let claims: Vec<T> = cases
            .iter()
            .flat_map(|c| c.known.iter().flatten())
            .copied()
            .collect();
        let (kinds, mut live) = (
            Kinds::new(&search.terms, system, &claims),
            Live::new(&search.terms, system, &claims),
        );
        let mut spans = spans(&search.terms, system);
        let base = spans.clone();
        for (k, a) in base.iter().enumerate() {
            spans.push(plus(a, &Word::Number(1)));
            for b in &base[k + 1..] {
                spans.push(plus(a, b));
            }
        }
        spans.insert(0, Word::Number(1));
        let mut unique = HashSet::new();
        spans.retain(|w| unique.insert(w.clone()));
        spans.truncate(8);
        let moduli = search
            .terms
            .divisors()
            .into_iter()
            .filter_map(|t| match search.terms.as_bv(t) {
                Some(n) => (n > 1).then_some(Word::Number(n)),
                None => system
                    .params
                    .iter()
                    .find(|p| p.1 == t)
                    .map(|p| Word::Param(p.0.clone())),
            })
            .take(3)
            .collect();
        let widths = system
            .params
            .iter()
            .map(|p| search.terms.width(p.1))
            .collect();
        let vocabulary = Vocabulary {
            view: &now,
            kinds: &kinds,
            spans,
            moduli,
            widths,
        };
        let mut whos: Vec<Who> = Vec::new();
        for (k, slot) in system.state.slots.iter().enumerate() {
            let who = if system.world.procs[slot.set].symbolic {
                Who::Any(slot.set)
            } else {
                Who::Slot(k)
            };
            if !whos.contains(&who) {
                whos.push(who);
            }
        }
        let mut groups: Vec<usize> = Vec::new();
        let rows: Vec<_> = now.arrays.values().collect();
        for (k, row) in rows.iter().enumerate() {
            if !groups.iter().any(|g| length(rows[*g]) == length(row)) {
                groups.push(k);
            }
        }
        let linked = |slot: usize, name: &str| {
            name.starts_with("__")
                || system.linked[system.state.slots[slot].set]
                    .contains(name.split(['.', '[']).next().unwrap_or(name))
        };
        let covers = covers(
            search,
            &now,
            vocabulary.kinds,
            &vocabulary.spans,
            &live,
            &linked,
        );
        if search.seeks {
            let named: Vec<Option<usize>> = now
                .arrays
                .values()
                .filter_map(|row| {
                    if let Cells::Words { words, .. } = &row.cells {
                        Some(kinds.index(*words))
                    } else {
                        None
                    }
                })
                .collect();
            for (slot, of) in now.slots.iter().enumerate() {
                for (name, (t, shape)) in &of.locals {
                    if *shape == LONG && kinds.word(*t).is_some() && named.contains(&kinds.word(*t))
                    {
                        live.keep(slot, name);
                    }
                }
            }
        }
        for counted in covers.iter().filter(|c| c.cover.away.is_empty()) {
            for slot in (0..system.state.slots.len())
                .filter(|k| system.state.slots[*k].set == counted.cover.set)
            {
                live.keep(slot, &counted.cover.local);
            }
        }
        let mut scopes: Vec<(Vec<Who>, Option<usize>)> = vec![(Vec::new(), None)];
        scopes.extend(groups.iter().map(|g| (Vec::new(), Some(*g))));
        for who in &whos {
            scopes.push((vec![*who], None));
            scopes.extend(groups.iter().map(|g| (vec![*who], Some(*g))));
        }
        for (k, a) in whos.iter().enumerate() {
            for b in &whos[k..] {
                if a != b || matches!(a, Who::Any(_)) {
                    scopes.push((vec![*a, *b], None));
                }
            }
        }
        let mut families: Vec<Family> = scopes
            .into_iter()
            .map(|(who, cell)| Family::new(system, &vocabulary, who, cell, &linked))
            .filter(|f| !f.picks.is_empty())
            .collect();
        let at: Vec<T> = (0..SEEN).map(|k| search.terms.bv(64, k)).collect();
        let seen = layout(&mut search.terms, system, &now, &now, &at);
        let mut pick = Value::zero;
        let points: Vec<Env> = std::mem::take(&mut search.reached);
        for mut env in points {
            let values: Vec<u64> = seen
                .asked
                .iter()
                .map(|(t, _)| search.terms.value(*t, &mut env, &mut pick).word())
                .collect();
            learn(&mut families, &seen.point(&search.terms, &values, &live));
        }
        families.iter_mut().for_each(|f| f.reached = f.real.len());
        let claims = (0..search.goals.len())
            .filter(|g| !search.goals[*g].helper && proving[*g])
            .collect();
        Ok(Directed {
            claims,
            wanted: proving.clone(),
            search,
            cases,
            stages,
            families,
            clauses: Vec::new(),
            view: now,
            live,
            covers,
            proving,
            pending: Vec::new(),
            shown: HashMap::new(),
            steps: Vec::new(),
            cached: HashMap::new(),
            refused: HashSet::new(),
            again: HashMap::new(),
            gone: HashSet::new(),
            most: 0,
            deepest: 0,
        })
    }

    fn instances(&mut self, case: usize, clause: usize, after: bool) -> Vec<T> {
        if let Some(found) = self.cached.get(&(case, clause, after)) {
            return found.clone();
        }
        let stage = &self.stages[case];
        let at = &self.cases[case].at;
        let fresh = &at[at.len() - super::QUANTIFIED..];
        let (terms, system, fact) = (
            &mut self.search.terms,
            self.search.system,
            &self.clauses[clause].fact,
        );
        let mut found = if after {
            shown(
                terms,
                system,
                (case > 0).then_some(&stage.pre),
                (&stage.post, &system.state),
                fact,
                fresh,
                &super::Keys::new(),
            )
        } else {
            all_instances(terms, system, &stage.pre, fact, at)
        }
        .unwrap_or_default();
        found.retain(|t| self.search.terms.as_bool(*t) != Some(true));
        self.cached.insert((case, clause, after), found.clone());
        found
    }

    /// The claims and facts assumed of the state before a step.
    fn assumed(&mut self, case: usize) -> Vec<(Item, T)> {
        let mut out = Vec::new();
        if case > 0 {
            for (g, known) in self.cases[case].known.iter().enumerate() {
                out.extend(
                    known
                        .filter(|_| self.proving[g])
                        .map(|t| (Item::Goal(g), t)),
                );
            }
            for k in 0..self.clauses.len() {
                if self.clauses[k].alive {
                    out.extend(
                        self.instances(case, k, false)
                            .into_iter()
                            .map(|t| (Item::Clause(k), t)),
                    );
                }
            }
        }
        out.retain(|(_, t)| self.search.terms.as_bool(*t) != Some(true));
        out
    }

    fn answer(&self, z3: &mut Solver, query: &Query) -> Result<Answer, Halt> {
        let search = &*self.search;
        z3.reset()?;
        let mut declared = HashSet::new();
        z3.send("(set-option :produce-unsat-cores true)\n")?;
        search.assume(z3, &query.given, &mut declared)?;
        let mut named = String::new();
        for (n, (_, t)) in query.assumed.iter().enumerate() {
            search.terms.declare(*t, &mut declared, &mut named);
            named.push_str(&format!(
                "(assert (! {} :named h{n}))\n",
                search.terms.text(*t)
            ));
        }
        z3.send(&named)?;
        let stage = &self.stages[query.case];
        let mut text = String::new();
        for (t, _) in stage.before.asked.iter().chain(&stage.after.asked) {
            search.terms.declare(*t, &mut declared, &mut text);
        }
        z3.send(&text)?;
        Ok(match search.refute(z3, &query.shown, &mut declared)? {
            Verdict::Unsat => Answer::Holds(z3.core()?.map(|used| {
                used.into_iter()
                    .filter_map(|n| query.assumed.get(n))
                    .map(|a| a.0)
                    .collect()
            })),
            Verdict::Unknown => Answer::Unknown,
            Verdict::Sat => {
                let state: HashSet<T> = stage.before.asked.iter().map(|a| a.0).collect();
                let mut drawn: Vec<T> = query
                    .given
                    .iter()
                    .chain(&query.shown)
                    .flat_map(|t| search.terms.free(*t))
                    .collect();
                drawn.sort_unstable();
                drawn.dedup();
                drawn.retain(|t| !state.contains(t) && !search.terms.is_array(*t));
                let asked = stage
                    .before
                    .asked
                    .iter()
                    .chain(&stage.after.asked)
                    .map(|(t, _)| t)
                    .chain(&drawn);
                let names: Vec<String> = asked.map(|t| search.terms.text(*t)).collect();
                let texts = z3.values(&names)?;
                let values: Vec<u64> = texts.iter().map(|v| number(v).unwrap_or(0)).collect();
                let count = stage.before.asked.len();
                let after = &values[count..count + stage.after.asked.len()];
                let before = stage
                    .before
                    .point(&search.terms, &values[..count], &self.live);
                let after = stage.after.point(&search.terms, after, &self.live);
                let cause = match self.cause(z3, query, &names, &texts)? {
                    Some(used) if query.case > 0 => stage.before.part(&before, &used),
                    _ => before.clone(),
                };
                Answer::Breaks(Box::new(Break {
                    before,
                    after,
                    cause,
                }))
            }
        })
    }

    /// Which words of the state before a step, with the values it draws, force the step to break
    /// what was to be shown.
    fn cause(
        &self,
        z3: &mut Solver,
        query: &Query,
        names: &[String],
        texts: &[String],
    ) -> Result<Option<BTreeSet<usize>>, Halt> {
        let search = &*self.search;
        let stage = &self.stages[query.case];
        let (count, both) = (
            stage.before.asked.len(),
            stage.before.asked.len() + stage.after.asked.len(),
        );
        z3.reset()?;
        let mut text = String::from(
            "(set-option :produce-unsat-cores true)\n(set-option :smt.core.minimize true)\n",
        );
        let mut declared = HashSet::new();
        for t in stage
            .before
            .asked
            .iter()
            .map(|a| &a.0)
            .chain(&query.given)
            .chain(&query.shown)
        {
            search.terms.declare(*t, &mut declared, &mut text);
        }
        for (name, value) in names[both..].iter().zip(&texts[both..]) {
            text.push_str(&format!("(assert (= {name} {value}))\n"));
        }
        let values: Vec<u64> = texts[..count]
            .iter()
            .map(|v| number(v).unwrap_or(0))
            .collect();
        let beyond = stage.before.beyond(&values);
        for (n, (name, value)) in names
            .iter()
            .zip(texts)
            .enumerate()
            .take(count)
            .filter(|(n, _)| !beyond.contains(n))
        {
            text.push_str(&format!("(assert (! (= {name} {value}) :named h{n}))\n"));
        }
        let given: Vec<String> = query
            .given
            .iter()
            .map(|t| format!("(not {})", search.terms.text(*t)))
            .collect();
        let shown: Vec<String> = query.shown.iter().map(|t| search.terms.text(*t)).collect();
        text.push_str(&format!(
            "(assert (or false {} (and true {})))\n",
            given.join(" "),
            shown.join(" ")
        ));
        z3.send(&text)?;
        if z3.check(search.meter)? != Verdict::Unsat {
            return Ok(None);
        }
        let Some(used) = z3.core()? else {
            return Ok(None);
        };
        let asked: Vec<T> = stage.before.asked.iter().map(|a| a.0).collect();
        let mut used: HashSet<T> = used
            .into_iter()
            .filter_map(|n| asked.get(n))
            .copied()
            .collect();
        let named: Vec<T> = used
            .iter()
            .filter_map(|t| {
                search
                    .terms
                    .applied(*t)
                    .filter(|(op, _)| *op == "select")
                    .map(|(_, args)| args[1])
            })
            .collect();
        used.extend(named);
        Ok(Some(
            (0..count)
                .filter(|n| used.contains(&asked[*n]) || search.terms.as_bv(asked[*n]).is_some())
                .collect(),
        ))
    }

    /// Answers in the order of the queries, which no answer influences.
    fn answers(&self, queries: &[Query]) -> Result<Vec<Answer>, Halt> {
        let next = AtomicUsize::new(0);
        let this = self;
        let found: Vec<Result<Vec<(usize, Answer)>, Halt>> = std::thread::scope(|scope| {
            let next = &next;
            let workers: Vec<_> = (0..WORKERS.min(queries.len()))
                .map(|_| {
                    scope.spawn(move || {
                        let mut z3 = this.search.solver()?;
                        let mut out = Vec::new();
                        loop {
                            let n = next.fetch_add(1, Relaxed);
                            let Some(query) = queries.get(n) else { break };
                            out.push((n, this.answer(&mut z3, query)?));
                        }
                        this.search.solvers.lock().unwrap().push(z3);
                        Ok(out)
                    })
                })
                .collect();
            workers
                .into_iter()
                .map(|w| {
                    w.join()
                        .unwrap_or_else(|_| Err(Halt::Failed("a proof worker panicked".into())))
                })
                .collect()
        });
        let mut all = Vec::new();
        for part in found {
            all.extend(part?);
        }
        all.sort_by_key(|a| a.0);
        Ok(all.into_iter().map(|a| a.1).collect())
    }

    fn excluded(&self, point: &Point) -> bool {
        self.clauses.iter().filter(|c| !c.cube.is_empty()).any(|c| {
            let family = &self.families[c.family];
            c.alive
                && family
                    .sights(point)
                    .iter()
                    .any(|s| family.denied(&c.cube, s))
        })
    }

    /// The number that `w` is at `point`.
    fn number(&self, w: &Word, point: &Point) -> Option<u64> {
        let globals = self.view.globals.len();
        match w {
            Word::Number(n) => Some(*n),
            Word::Global(name) => {
                point.globals[self.view.globals.keys().position(|k| k == name)?]
            }
            Word::Param(name) => {
                point.globals[globals
                    + self
                        .search
                        .system
                        .params
                        .iter()
                        .position(|p| p.0 == *name)?]
            }
            Word::Op(Arith::Plus, a, b) => {
                Some(self.number(a, point)?.wrapping_add(self.number(b, point)?))
            }
            _ => None,
        }
    }

    /// A cover whose count rules out the state before a step, or for a goal the state after.
    fn cover(&self, item: Item, step: &Break) -> Option<Cover> {
        let long = |c: &Counted, point: &Point| {
            let value = |w: &Word| self.number(w, point);
            let size = value(&c.set.1)?.saturating_sub(value(&c.set.0)?);
            Some(value(&c.cover.to)?.checked_sub(value(&c.cover.from)?)? > size)
        };
        let ruled = |c: &Counted| {
            long(c, &step.before) == Some(true)
                || matches!(item, Item::Goal(_)) && long(c, &step.after) == Some(true)
        };
        let fresh = |c: &Counted| {
            let same = |k: &Clause| k.alive && Cover::of(&k.fact) == Some(&c.cover);
            !self.gone.contains(&c.cover.clone().fact()) && !self.clauses.iter().any(same)
        };
        let more = |c: &Counted| matches!(item, Item::Goal(g) if self.search.covers[g].as_ref().is_some_and(|g| *g != c.cover && c.cover.implies(g)));
        self.covers
            .iter()
            .find(|c| fresh(c) && (ruled(c) || more(c)))
            .map(|c| c.cover.clone())
    }

    /// Cheap clauses that are false at `point` and true at every reached state.
    fn choices(&mut self, point: &Point) -> Result<Vec<(usize, Cube)>, Halt> {
        let mut work = 0;
        let mut found: Vec<(u32, usize, Cube)> = Vec::new();
        let mut told: Vec<Vec<usize>> = vec![Vec::new(); self.families.len()];
        let sights: Vec<Vec<Bits>> = self.families.iter().map(|f| f.sights(point)).collect();
        for depth in 0..DEEPEST {
            for (k, family) in self.families.iter().enumerate() {
                let scope = family.who.len() as u32 + u32::from(family.cell.is_some());
                for sight in &sights[k] {
                    let mut table = Table::new(family, sight);
                    let mut more = Vec::new();
                    let cubes =
                        table.solve(depth, (self.most + 1).saturating_sub(scope), &mut more);
                    work +=
                        (table.rows.len() + family.real.len() * (1 + more.len() / TOLD)) as u64 / 8;
                    found.extend(
                        cubes
                            .into_iter()
                            .map(|(cost, cube)| (cost + scope, k, cube)),
                    );
                    told[k].extend(more);
                }
            }
            if !found.is_empty() {
                break;
            }
        }
        for (family, told) in self.families.iter_mut().zip(told) {
            for k in told {
                if !family.telling.contains(&k) {
                    family.telling.push(k);
                }
            }
            let extra = family.telling.len().saturating_sub(TELLING);
            family.telling.drain(..extra);
        }
        self.search.meter.charge(work)?;
        found.sort_unstable();
        found.dedup();
        Ok(found.into_iter().map(|(_, k, cube)| (k, cube)).collect())
    }

    fn distance(&self, parent: Item, family: usize, cube: &Cube) -> usize {
        let Item::Clause(k) = parent else { return 1 };
        let above = &self.clauses[k];
        let of = &self.families[family];
        let condition = |c: &Cube| -> Cube {
            c.iter()
                .copied()
                .filter(|(n, _)| !matches!(of.tests[*n], Test::Here(..)))
                .collect()
        };
        let moved = above.family == family
            && above.cube.len() == cube.len()
            && condition(&above.cube) == condition(cube);
        above.depth + usize::from(!moved)
    }

    /// The clause that is false at `point` and that the fewest steps break, among some cheap ones.
    fn clause(&mut self, point: &Point, parent: Item) -> Result<Option<Clause>, Halt> {
        let mut choices = Vec::new();
        for (n, (family, cube)) in self.choices(point)?.into_iter().enumerate() {
            let fact = self.families[family].fact(&cube, &self.view);
            if self.refused.contains(&fact) || self.gone.contains(&fact) {
                continue;
            }
            let of = &self.families[family];
            let depth = self.distance(parent, family, &cube);
            if depth > self.deepest {
                continue;
            }
            let broken = self.steps.iter().filter(|(before, after)| {
                of.sights(after).iter().any(|s| of.denied(&cube, s))
                    && !of.sights(before).iter().any(|s| of.denied(&cube, s))
            });
            choices.push((
                broken.count(),
                n,
                Clause {
                    family,
                    cube,
                    fact,
                    alive: true,
                    parent,
                    depth,
                    failed: 0,
                },
            ));
        }
        choices.sort_by_key(|c| (c.0, c.1));
        choices.truncate(TRIED);
        if choices.len() < 2 {
            return Ok(choices.pop().map(|c| c.2));
        }
        let mut best: Option<(usize, usize, Clause)> = None;
        for (_, n, clause) in choices {
            self.clauses.push(clause);
            let k = self.clauses.len() - 1;
            let queries: Vec<Query> = (0..self.cases.len())
                .filter_map(|case| self.query(Item::Clause(k), case))
                .collect();
            let broken = self
                .answers(&queries)?
                .iter()
                .filter(|a| !matches!(a, Answer::Holds(_)))
                .count();
            self.cached.retain(|(_, c, _), _| *c < k);
            let Some(clause) = self.clauses.pop() else {
                break;
            };
            if best.as_ref().is_none_or(|b| (broken, n) < (b.0, b.1)) {
                best = Some((broken, n, clause));
            }
            if broken == 0 {
                break;
            }
        }
        Ok(best.map(|b| b.2))
    }

    fn query(&mut self, item: Item, case: usize) -> Option<Query> {
        let mut shown = match item {
            Item::Goal(g) => self.cases[case].claims[g].into_iter().collect(),
            Item::Clause(k) => {
                let before = if case > 0 {
                    self.instances(case, k, false)
                } else {
                    Vec::new()
                };
                let mut after = self.instances(case, k, true);
                after.retain(|t| !before.contains(t));
                after
            }
        };
        shown.retain(|t| self.search.terms.as_bool(*t) != Some(true));
        if shown.is_empty() {
            return None;
        }
        let mut assumed = self.assumed(case);
        if let Item::Goal(g) = item {
            let told = self.cases[case].tallies[g].is_none();
            assumed.extend(
                self.cases[case]
                    .tallies
                    .iter()
                    .enumerate()
                    .filter(|(g, _)| told && self.proving[*g])
                    .filter_map(|(g, t)| Some((Item::Goal(g), (*t)?))),
            );
            let (search, view, implied) = (
                &mut *self.search,
                &self.stages[case].post,
                &self.cases[case].implied,
            );
            for (k, clause) in self.clauses.iter().enumerate().filter(|(_, c)| c.alive) {
                let count = Cover::of(&clause.fact).and_then(|c| search.count(c, view, implied));
                assumed.extend(
                    count
                        .filter(|t| search.terms.as_bool(*t) != Some(true))
                        .map(|t| (Item::Clause(k), t)),
                );
            }
        }
        Some(Query {
            case,
            given: self.cases[case].given.clone(),
            assumed,
            shown,
        })
    }

    /// Whether an earlier answer shows that `item` holds after `case`, from what is still assumed.
    fn stands(&self, item: Item, case: usize) -> bool {
        self.shown
            .get(&(item, case))
            .is_some_and(|used| used.iter().all(|i| self.matters(*i)))
    }

    /// The claims, what they rest on, and what that rests on in turn.
    fn needed(&self) -> BTreeSet<Item> {
        let mut out = BTreeSet::new();
        let mut left: Vec<Item> = self
            .claims
            .iter()
            .map(|g| Item::Goal(*g))
            .filter(|i| self.matters(*i))
            .collect();
        while let Some(item) = left.pop() {
            if out.insert(item) {
                left.extend(
                    (0..self.cases.len())
                        .filter_map(|case| self.shown.get(&(item, case)))
                        .flatten()
                        .copied(),
                );
            }
        }
        out.retain(|i| self.matters(*i));
        out
    }

    fn matters(&self, item: Item) -> bool {
        match item {
            Item::Goal(g) => self.proving[g],
            Item::Clause(k) => self.clauses[k].alive,
        }
    }

    /// Whether what `item` was tried for is still there. If not and something else rests on it, it
    /// is asked about in the end.
    fn useful(&self, item: Item) -> bool {
        let orphan = matches!(item, Item::Clause(k) if !self.matters(self.clauses[k].parent));
        self.matters(item) && !(orphan && self.pending.iter().any(|(i, _)| *i != item))
    }

    fn ask(&mut self, item: Item) {
        self.pending
            .extend((0..self.cases.len()).rev().map(|case| (item, case)));
    }

    /// Adds a state that no fact may exclude, and drops the facts that do.
    fn allow(&mut self, point: &Point) {
        for (k, family) in self.families.iter_mut().enumerate() {
            for sight in family.sights(point) {
                for clause in self.clauses.iter_mut().filter(|c| c.alive && c.family == k) {
                    if family.wrong(&clause.cube, &sight) {
                        clause.alive = false;
                    }
                }
                if family.seen.insert(sight.clone()) {
                    family.real.push(sight);
                }
            }
        }
    }

    /// The clause that denies `cube`, and the same at every other position of its processes where no
    /// reached state is in the way.
    fn widened(&self, family: usize, cube: &Cube) -> Vec<Cube> {
        let of = &self.families[family];
        let real = &of.real[..of.reached];
        let mut out = vec![cube.clone()];
        for (n, _) in cube
            .iter()
            .filter(|(n, held)| *held && matches!(of.tests[*n], Test::Here(..)))
        {
            let Test::Here(role, _) = of.tests[*n] else {
                continue;
            };
            let elsewhere = (0..of.tests.len())
                .filter(|m| m != n && matches!(of.tests[*m], Test::Here(r, _) if r == role));
            let moved = |c: &Cube, m: usize| -> Cube {
                c.iter()
                    .map(|a| if a.0 == *n { (m, true) } else { *a })
                    .collect()
            };
            let stood = |m: &usize| {
                real.iter()
                    .any(|row| bit(&row.known, *m) && bit(&row.holds, *m))
            };
            let free = |c: &Cube| !real.iter().any(|row| of.wrong(c, row));
            let more: Vec<usize> = elsewhere
                .filter(stood)
                .filter(|m| out.iter().all(|c| free(&moved(c, *m))))
                .collect();
            let wider: Vec<Cube> = more
                .iter()
                .flat_map(|m| out.iter().map(|c| moved(c, *m)))
                .collect();
            out.extend(wider);
        }
        out
    }

    /// Whether the clause says something of the state, not only of which processes it speaks of.
    fn telling(&self, family: usize, cube: &Cube) -> bool {
        let of = &self.families[family];
        let index = |w: &Word| match w {
            Word::Number(_) | Word::Param(_) => true,
            Word::Local(role, name) => {
                let slot = of.picks[0][*role];
                self.view.slots[slot]
                    .locals
                    .get(name)
                    .is_some_and(|l| l.0 == self.search.system.state.slots[slot].index)
            }
            _ => false,
        };
        !cube.iter().any(|(n, _)| matches!(of.tests[*n], Test::Compare(_, a, b) if index(&of.words[a].0) && index(&of.words[b].0)))
    }

    /// Clauses that rule out a step at which goal `g` fails and that every reached state meets,
    /// those first that let the goal through and that the fewest steps break. Each comes with the
    /// same clause at the other positions where it is as good.
    pub fn offers(mut self, g: usize) -> Result<Vec<Vec<Fact>>, Halt> {
        let every: Vec<usize> = (0..self.cases.len()).collect();
        let queries: Vec<Query> = every
            .iter()
            .filter_map(|case| self.query(Item::Goal(g), *case))
            .collect();
        let answers = self.answers(&queries)?;
        let broken = answers.into_iter().filter_map(|a| {
            if let Answer::Breaks(step) = a {
                Some(step)
            } else {
                None
            }
        });
        let mut offers: Vec<(bool, usize, usize, Vec<Fact>)> = Vec::new();
        for step in broken.take(OFFERED) {
            let mut choices = Vec::new();
            for point in [&step.cause, &step.before] {
                for (most, _) in ROUNDS {
                    if choices.is_empty() {
                        self.most = most;
                        choices = self.choices(point)?;
                        choices.retain(|(family, cube)| self.telling(*family, cube));
                    }
                }
            }
            for (family, cube) in choices.into_iter().take(CHOICES) {
                let wide: Vec<Fact> = self
                    .widened(family, &cube)
                    .iter()
                    .map(|c| self.families[family].fact(c, &self.view))
                    .collect();
                let fact = wide[0].clone();
                if offers.iter().any(|o| o.3.contains(&fact)) {
                    continue;
                }
                let k = self.clauses.len();
                self.clauses.push(Clause {
                    family,
                    cube,
                    fact,
                    alive: true,
                    parent: Item::Goal(g),
                    depth: 1,
                    failed: 0,
                });
                let mut left = [0, 0];
                for (n, item) in [Item::Goal(g), Item::Clause(k)].into_iter().enumerate() {
                    let queries: Vec<Query> = every
                        .iter()
                        .filter_map(|case| self.query(item, *case))
                        .collect();
                    left[n] = self
                        .answers(&queries)?
                        .iter()
                        .filter(|a| !matches!(a, Answer::Holds(_)))
                        .count();
                }
                self.cached.retain(|(_, c, _), _| *c < k);
                self.clauses.pop();
                offers.push((left[0] > 0, left[1], offers.len(), wide));
            }
        }
        offers.sort_by_key(|o| (o.0, o.1, o.2));
        Ok(offers.into_iter().map(|o| o.3).collect())
    }

    /// The facts that prove the claims together, or as much as was found.
    pub fn facts(mut self) -> Result<Vec<Fact>, Halt> {
        for (n, bounds) in ROUNDS.into_iter().enumerate() {
            (self.most, self.deepest) = bounds;
            self.settle()?;
            if self.claims.iter().all(|g| self.proving[*g]) || n + 1 == ROUNDS.len() {
                break;
            }
            for family in &mut self.families {
                let extra = family.real.split_off(family.reached);
                for row in &extra {
                    family.seen.remove(row);
                }
                family.telling.retain(|k| *k < family.reached);
            }
            self.proving.clone_from(&self.wanted);
            self.gone.clear();
            self.clauses
                .iter_mut()
                .for_each(|c| (c.depth, c.failed) = (0, 0));
        }
        let facts = self.needed().into_iter().filter_map(|i| {
            if let Item::Clause(k) = i {
                Some(self.clauses[k].fact.clone())
            } else {
                None
            }
        });
        Ok(facts.collect())
    }

    fn settle(&mut self) -> Result<(), Halt> {
        for g in self.claims.clone().into_iter().rev() {
            self.ask(Item::Goal(g));
        }
        loop {
            let mut queries = Vec::new();
            let mut asked = Vec::new();
            while queries.len() < BATCH {
                let Some((item, case)) = self.pending.pop() else {
                    break;
                };
                if !self.useful(item) || asked.contains(&(item, case)) || self.stands(item, case) {
                    continue;
                }
                match self.query(item, case) {
                    Some(query) => {
                        queries.push(query);
                        asked.push((item, case));
                    }
                    None => drop(self.shown.insert((item, case), BTreeSet::new())),
                }
            }
            if queries.is_empty() {
                let needed = self.needed();
                let every = needed
                    .iter()
                    .flat_map(|i| (0..self.cases.len()).map(|c| (*i, c)));
                let stale: Vec<(Item, usize)> = every
                    .filter(|(item, case)| !self.stands(*item, *case))
                    .collect();
                if stale.is_empty() {
                    break;
                }
                self.pending = stale;
                continue;
            }
            let assumed: Vec<BTreeSet<Item>> = queries
                .iter()
                .map(|q| q.assumed.iter().map(|a| a.0).collect())
                .collect();
            let answers = self.answers(&queries)?;
            for (((item, case), assumed), answer) in
                asked.into_iter().zip(assumed).zip(answers).rev()
            {
                if !self.matters(item) {
                    continue;
                }
                match answer {
                    Answer::Holds(used) => drop(self.shown.insert(
                        (item, case),
                        used.map_or(assumed, |u| u.into_iter().collect()),
                    )),
                    Answer::Unknown => self.give_up(item, None),
                    Answer::Breaks(step) => {
                        if let Some(cover) = self.cover(item, &step).filter(|_| case > 0) {
                            let depth = if let Item::Clause(k) = item {
                                self.clauses[k].depth
                            } else {
                                0
                            } + 1;
                            self.clauses.push(Clause {
                                family: usize::MAX,
                                cube: Cube::new(),
                                fact: cover.fact(),
                                alive: true,
                                parent: item,
                                depth,
                                failed: 0,
                            });
                            self.pending.push((item, case));
                            self.ask(Item::Clause(self.clauses.len() - 1));
                            continue;
                        }
                        let Break {
                            before,
                            after,
                            cause,
                        } = *step;
                        if case > 0 {
                            self.steps.push((before.clone(), after.clone()));
                            let extra = self.steps.len().saturating_sub(STEPS);
                            self.steps.drain(..extra);
                        }
                        if case > 0 && !self.excluded(&before) {
                            let spent = matches!(item, Item::Clause(k) if self.clauses[k].failed >= PATIENCE);
                            let clause = if spent {
                                None
                            } else {
                                self.clause(&cause, item)?
                            };
                            match clause {
                                Some(clause) => {
                                    self.clauses.push(clause);
                                    self.pending.push((item, case));
                                    self.ask(Item::Clause(self.clauses.len() - 1));
                                }
                                None => self.give_up(item, Some(&after)),
                            }
                        } else if case == 0 {
                            self.give_up(item, Some(&after));
                        } else {
                            let again = self.again.entry((item, case)).or_default();
                            *again += 1;
                            if *again > AGAIN {
                                self.give_up(item, None);
                            } else {
                                self.pending.push((item, case));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn give_up(&mut self, item: Item, after: Option<&Point>) {
        match (item, after) {
            (Item::Goal(g), _) => {
                self.proving[g] = false;
            }
            (Item::Clause(k), after) => {
                if let Some(after) = after {
                    self.allow(after);
                } else {
                    self.refused.insert(self.clauses[k].fact.clone());
                }
                if let Item::Clause(parent) = self.clauses[k].parent {
                    self.clauses[parent].failed += 1;
                }
                self.gone.insert(self.clauses[k].fact.clone());
                if self.clauses[k].alive {
                    self.clauses[k].alive = false;
                }
            }
        }
    }
}

fn plus(a: &Word, b: &Word) -> Word {
    match (a, b) {
        (Word::Number(a), Word::Number(b)) => Word::Number(a.wrapping_add(*b)),
        _ => Word::Op(Arith::Plus, Box::new(a.clone()), Box::new(b.clone())),
    }
}

/// Adds what is seen at `point` to the states that every clause must allow.
fn learn(families: &mut [Family], point: &Point) {
    for family in families {
        for sight in family.sights(point) {
            if family.seen.insert(sight.clone()) {
                family.real.push(sight);
            }
        }
    }
}
