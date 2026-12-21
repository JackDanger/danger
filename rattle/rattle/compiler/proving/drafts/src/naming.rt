// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which bound or associated type gets a name that several want. It is the bound that the header
//! writes, if there is just one, and otherwise none of them. In a trait, its own bound keeps its name.
//!
//! A supertrait comes before a later bound, so the header is read again with the names chosen.

use std::collections::{BTreeMap, BTreeSet};

/// Why a header has a binder. The best claim to a name comes first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[total]
pub enum Origin {
    /// It says that `Self` has the trait that the item is in.
    OwnTrait,
    Written,
    /// It is inside another bound.
    Reached,
}

#[derive(Clone, Drop)]
struct Binder {
    /// Like `T-From`.
    stem: String,
    name: String,
    origin: Origin,
    /// Bounds with the same one share their members.
    record: Option<u64>,
}

#[derive(Clone, Drop)]
pub struct Naming {
    /// Those of the header so far, with what is inside its bounds.
    binders: Vec<Binder>,
    is_in_header: bool,
    /// The names that earlier readings chose, by their positions in `binders`.
    chosen: BTreeMap<usize, String>,
    /// Those names, and their stems.
    set_aside: BTreeSet<String>,
}

impl Naming {
    pub fn new() -> Self {
        Naming {
            binders: Vec::new(),
            is_in_header: true,
            chosen: BTreeMap::new(),
            set_aside: BTreeSet::new(),
        }
    }

    /// Whether a binder that has no chosen name has to avoid this one.
    pub fn sets_aside(&self, name: &String) -> bool {
        self.set_aside.contains(name)
    }

    /// The name of the next binder, if it was chosen.
    pub fn chosen(&self) -> Option<String> {
        if self.is_in_header {
            self.chosen.get(&self.binders.len()).cloned()
        } else {
            None
        }
    }

    pub fn add(&mut self, stem: String, name: String, origin: Origin) {
        if self.is_in_header {
            self.binders.push(Binder {
                stem,
                name,
                origin,
                record: None,
            });
        }
    }

    /// Says whose members the bound with this name has.
    pub fn set_record(&mut self, name: &String, record: u64) {
        for it in self.binders.iter_mut().rev() {
            if it.name == *name {
                it.record = Some(record);
                return;
            }
        }
    }

    /// More readings than this are never asked for, since each chooses the names of two more binders.
    pub fn most_readings(&self) -> usize {
        self.binders.len()
    }

    /// Gives the names to read the header again with, if it has to be.
    pub fn end_header(&mut self) -> Option<Naming> {
        self.is_in_header = false;
        let binders = std::mem::replace(&mut self.binders, Vec::new());
        let mut wanted = by_stem(&binders);
        wanted.retain(|stem, rivals| rivals.records() > 1 && !self.set_aside.contains(*stem));
        if wanted.is_empty() {
            return None;
        }

        let mut next = self.clone();
        next.is_in_header = true;
        for (stem, rivals) in &wanted {
            // One on a type that is renamed waits for the next reading.
            if !extends_any(stem, &wanted) {
                next.choose(stem, rivals);
            }
        }
        Some(next)
    }

    fn choose(&mut self, stem: &String, rivals: &Rivals) {
        let (own, written) = (rivals.own.len(), rivals.written.len());
        let mut number = if own == 1 || own == 0 && written == 1 {
            1usize
        } else {
            2
        };
        for positions in [&rivals.own, &rivals.written, &rivals.reached, &rivals.later] {
            for position in positions {
                let name = numbered(stem, number);
                self.set_aside.insert(name.clone());
                self.chosen.insert(*position, name);
                number = number.saturating_add(1);
            }
        }
        self.set_aside.insert(stem.clone());
    }
}

/// The positions of the binders that want one name.
#[derive(Drop)]
struct Rivals {
    /// The first with each record, by the best origin of those that share it.
    own: Vec<usize>,
    written: Vec<usize>,
    reached: Vec<usize>,
    /// The others.
    later: Vec<usize>,
}

impl Rivals {
    fn records(&self) -> usize {
        self.own
            .len()
            .saturating_add(self.written.len())
            .saturating_add(self.reached.len())
    }
}

fn by_stem<'b>(binders: &'b [Binder]) -> BTreeMap<&'b String, Rivals> {
    let mut best = BTreeMap::new();
    for it in binders {
        if let Some(record) = it.record {
            let origin = best.entry((&it.stem, record)).or_insert(it.origin);
            *origin = it.origin.min(*origin);
        }
    }

    let mut all = BTreeMap::new();
    for (position, it) in binders.iter().enumerate() {
        let origin = match it.record {
            Some(record) => best.remove(&(&it.stem, record)),
            None => Some(it.origin),
        };
        let rivals = all.entry(&it.stem).or_insert(Rivals {
            own: Vec::new(),
            written: Vec::new(),
            reached: Vec::new(),
            later: Vec::new(),
        });
        match origin {
            Some(Origin::OwnTrait) => rivals.own.push(position),
            Some(Origin::Written) => rivals.written.push(position),
            Some(Origin::Reached) => rivals.reached.push(position),
            None => rivals.later.push(position),
        }
    }
    all
}

/// Whether one of the stems and a dash start it.
fn extends_any(name: &String, stems: &BTreeMap<&String, Rivals>) -> bool {
    let mut rest = name.as_str();
    while let Some((start, _)) = rest.rsplit_once("-") {
        if stems.contains_key(&&String::from(start)) {
            return true;
        }
        rest = start;
    }
    false
}

/// A second `T-From` is `T-From-2`.
pub fn numbered(stem: &str, number: usize) -> String {
    if number < 2 {
        String::from(stem)
    } else {
        format!("{stem}-{number}")
    }
}
