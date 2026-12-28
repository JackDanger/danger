//! What a program says about its own words: which ones it relates, and where it still reads them.
//!
//! A fact that compares a queue position with a payload, or that reads a local nothing uses any
//! more, may hold in every small run and still say nothing. The search leaves such facts out.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::super::facts::{view, Cells, View};
use super::super::steps::System;
use super::super::term::{Terms, T};

/// Words of one kind are added, assigned or compared to each other somewhere.
#[derive(Default)]
pub struct Kinds {
    above: Vec<usize>,
    /// The constants that the program uses with each kind.
    numbers: Vec<BTreeSet<u64>>,
    of: HashMap<T, Kind>,
    /// The kinds of an array's elements and of its indexes.
    arrays: HashMap<T, (usize, usize)>,
    rests: HashMap<T, usize>,
}

#[derive(Clone, Copy, Debug)]
enum Kind {
    None,
    Number(u64),
    Word(usize),
}

impl Kinds {
    pub fn new(terms: &Terms, system: &System<'_>, claims: &[T]) -> Self {
        let mut out = Kinds::default();
        let now = view(terms, &system.state);
        for t in claims.iter().chain(&system.shape).chain(&system.starts) {
            out.kind(terms, *t);
        }
        for (k, slot) in system.state.slots.iter().enumerate() {
            let first = system
                .state
                .slots
                .iter()
                .position(|s| s.set == slot.set)
                .unwrap_or(k);
            for (name, (t, _)) in &now.slots[k].locals {
                if let Some((other, _)) = now.slots[first].locals.get(name) {
                    out.relate(terms, *t, *other);
                }
            }
        }
        for step in &system.transitions {
            for t in step.when.iter().chain(step.sites.iter().map(|s| &s.when)) {
                out.kind(terms, *t);
            }
            let next = view(terms, &step.next);
            let pairs = now.globals.iter().map(|(n, l)| (l.0, next.globals.get(n)));
            let locals = now
                .slots
                .iter()
                .zip(&next.slots)
                .flat_map(|(a, b)| a.locals.iter().map(|(n, l)| (l.0, b.locals.get(n))));
            for (t, after) in pairs.chain(locals) {
                if let Some((after, _)) = after {
                    out.relate(terms, t, *after);
                }
            }
            for (name, row) in &now.arrays {
                if let (Cells::Words { words, .. }, Some(Cells::Words { words: after, .. })) =
                    (&row.cells, next.arrays.get(name).map(|r| &r.cells))
                {
                    let ((a, i), (b, j)) = (out.array(terms, *words), out.array(terms, *after));
                    out.join(a, b);
                    out.join(i, j);
                }
            }
        }
        for row in now.arrays.values() {
            if let Cells::Parts(parts) = &row.cells {
                for p in parts.windows(2) {
                    out.relate(terms, p[0], p[1]);
                }
            }
        }
        out
    }

    fn fresh(&mut self) -> usize {
        self.above.push(self.above.len());
        self.numbers.push(BTreeSet::new());
        self.above.len() - 1
    }

    fn top(&self, mut k: usize) -> usize {
        while self.above[k] != k {
            k = self.above[k];
        }
        k
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.top(a), self.top(b));
        if a != b {
            self.above[b] = a;
            let more = std::mem::take(&mut self.numbers[b]);
            self.numbers[a].extend(more);
        }
    }

    fn relate(&mut self, terms: &Terms, a: T, b: T) -> Kind {
        let (a, b) = (self.kind(terms, a), self.kind(terms, b));
        match (a, b) {
            (Kind::Word(x), Kind::Word(y)) => {
                self.join(x, y);
                a
            }
            (Kind::Word(x), Kind::Number(n)) | (Kind::Number(n), Kind::Word(x)) => {
                let x = self.top(x);
                self.numbers[x].insert(n);
                Kind::Word(x)
            }
            (Kind::None, other) | (other, _) => other,
        }
    }

    fn array(&mut self, terms: &Terms, t: T) -> (usize, usize) {
        if let Some(found) = self.arrays.get(&t) {
            return *found;
        }
        let out = match terms.applied(t) {
            Some(("store", args)) => {
                let (elem, index) = self.array(terms, args[0]);
                self.belongs(terms, args[1], index);
                self.belongs(terms, args[2], elem);
                (elem, index)
            }
            Some(("ite", args)) => {
                self.kind(terms, args[0]);
                let ((a, i), (b, j)) = (self.array(terms, args[1]), self.array(terms, args[2]));
                self.join(a, b);
                self.join(i, j);
                (a, i)
            }
            _ => (self.fresh(), self.fresh()),
        };
        self.arrays.insert(t, out);
        out
    }

    fn belongs(&mut self, terms: &Terms, t: T, kind: usize) {
        match self.kind(terms, t) {
            Kind::Word(k) => self.join(kind, k),
            Kind::Number(n) => {
                let top = self.top(kind);
                self.numbers[top].insert(n);
            }
            Kind::None => {}
        }
    }

    fn kind(&mut self, terms: &Terms, t: T) -> Kind {
        if let Some(found) = self.of.get(&t) {
            return *found;
        }
        let out = match terms.applied(t) {
            None => match terms.as_bv(t) {
                Some(n) => Kind::Number(n),
                None if terms.is_word(t) => Kind::Word(self.fresh()),
                None => Kind::None,
            },
            Some((op, args)) => match op {
                "bvadd" | "bvsub" | "bvand" | "bvor" => self.relate(terms, args[0], args[1]),
                "=" | "bvult" | "bvule" | "bvslt" | "bvsle" => {
                    if terms.is_array(args[0]) {
                        self.array(terms, args[0]);
                        self.array(terms, args[1]);
                    } else {
                        self.relate(terms, args[0], args[1]);
                    }
                    Kind::None
                }
                "ite" => {
                    self.kind(terms, args[0]);
                    if terms.is_array(t) {
                        self.array(terms, t);
                        Kind::None
                    } else {
                        self.relate(terms, args[1], args[2])
                    }
                }
                "select" => {
                    let (elem, index) = self.array(terms, args[0]);
                    self.belongs(terms, args[1], index);
                    Kind::Word(elem)
                }
                "store" => {
                    self.array(terms, t);
                    Kind::None
                }
                "bvurem" => {
                    for a in args {
                        self.kind(terms, *a);
                    }
                    let rest = self
                        .rests
                        .get(&args[1])
                        .copied()
                        .unwrap_or_else(|| self.fresh());
                    self.rests.insert(args[1], rest);
                    Kind::Word(rest)
                }
                _ if op.starts_with("(_") => self.kind(terms, args[0]),
                _ => {
                    for a in args {
                        self.kind(terms, *a);
                    }
                    if terms.is_word(t) {
                        Kind::Word(self.fresh())
                    } else {
                        Kind::None
                    }
                }
            },
        };
        self.of.insert(t, out);
        out
    }

    /// The kind of a word of the state or of a param.
    pub fn word(&self, t: T) -> Option<usize> {
        match self.of.get(&t) {
            Some(Kind::Word(k)) => Some(self.top(*k)),
            _ => None,
        }
    }

    pub fn elements(&self, words: T) -> Option<usize> {
        self.arrays.get(&words).map(|k| self.top(k.0))
    }

    /// The kind of the words that index an array.
    pub fn index(&self, words: T) -> Option<usize> {
        self.arrays.get(&words).map(|k| self.top(k.1))
    }

    pub fn numbers(&self, kind: Option<usize>) -> Option<&BTreeSet<u64>> {
        kind.map(|k| &self.numbers[self.top(k)])
    }
}

/// The locals of each slot that something still reads, by position. Claims read everywhere.
pub struct Live {
    at: Vec<HashMap<u64, BTreeSet<String>>>,
    always: Vec<BTreeSet<String>>,
}

impl Live {
    pub fn new(terms: &Terms, system: &System<'_>, claims: &[T]) -> Self {
        let now = view(terms, &system.state);
        let mut always = Vec::new();
        let claimed: HashSet<T> = claims.iter().flat_map(|t| terms.free(*t)).collect();
        for slot in &now.slots {
            always.push(
                slot.locals
                    .iter()
                    .filter(|(n, l)| claimed.contains(&l.0) || n.starts_with("__added_"))
                    .map(|l| l.0.clone())
                    .collect::<BTreeSet<String>>(),
            );
        }
        let at = (0..system.state.slots.len())
            .map(|slot| Self::slot(terms, system, &now, slot))
            .collect();
        Live { at, always }
    }

    fn slot(
        terms: &Terms,
        system: &System<'_>,
        now: &View,
        slot: usize,
    ) -> HashMap<u64, BTreeSet<String>> {
        let set = system.state.slots[slot].set;
        let names: BTreeMap<T, &String> = now.slots[slot]
            .locals
            .iter()
            .map(|(n, l)| (l.0, n))
            .collect();
        let reads = |t: T| -> BTreeSet<String> {
            terms
                .free(t)
                .iter()
                .filter_map(|v| names.get(v))
                .map(|n| (*n).clone())
                .collect()
        };
        let mut steps = Vec::new();
        for step in system
            .transitions
            .iter()
            .chain(&system.mirrored)
            .filter(|s| s.slot == slot)
        {
            let next = view(terms, &step.next);
            let mut used: BTreeSet<String> = BTreeSet::new();
            for t in step.when.iter().chain(step.sites.iter().map(|s| &s.when)) {
                used.extend(reads(*t));
            }
            for (t, _) in next.globals.values() {
                used.extend(reads(*t));
            }
            for row in next.arrays.values() {
                if let Cells::Words { words, .. } = row.cells {
                    used.extend(reads(words));
                }
            }
            let copies: Vec<(String, BTreeSet<String>)> = next.slots[slot]
                .locals
                .iter()
                .map(|(n, l)| (n.clone(), reads(l.0)))
                .collect();
            let to: Vec<u64> = match terms.as_bv(next.slots[slot].pc) {
                Some(to) => vec![to],
                None => (0..=system.world.procs[set].done).collect(),
            };
            steps.push((step.from as u64, to, used, copies));
        }
        let mut live: HashMap<u64, BTreeSet<String>> = HashMap::new();
        loop {
            let mut grew = false;
            for (from, to, used, copies) in &steps {
                let mut here = used.clone();
                for (name, from) in copies {
                    if to
                        .iter()
                        .any(|to| live.get(to).is_some_and(|l| l.contains(name)))
                    {
                        here.extend(from.iter().cloned());
                    }
                }
                let entry = live.entry(*from).or_default();
                let before = entry.len();
                entry.extend(here);
                grew |= entry.len() > before;
            }
            if !grew {
                return live;
            }
        }
    }

    /// Has `name` count as read wherever the process is.
    pub fn keep(&mut self, slot: usize, name: &str) {
        self.always[slot].insert(name.to_owned());
    }

    pub fn reads(&self, slot: usize, at: u64, name: &str) -> bool {
        self.always[slot].contains(name) || self.at[slot].get(&at).is_some_and(|l| l.contains(name))
    }
}
