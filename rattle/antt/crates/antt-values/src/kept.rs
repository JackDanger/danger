// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is found of items alone. It is found on a machine aside, so that no value or term of it is a task's. It is kept
//! for the task, with what was read for it. Later tasks have what has read nothing, and what is [`Lasting`].

use crate::globals::{DefId, Rows};
use crate::hash::{Map, Set};
use crate::held::{Held, Span};
use crate::limit::{Limit, limit, narrow};
use crate::machine::Machine;
use crate::view::{Stopped, catch};
use std::mem::swap;
use std::sync::{Arc, OnceLock};

pub type Found = Option<[u64; 2]>;
type Key = (u64, DefId, Held);

/// The questions. Those of forced.rs lie from `WALKS` on.
pub const KEYS: u64 = 64;
pub const TYPE_OF_CON: u64 = 65;
pub const PREMISES: u64 = 66;
/// The types of an eliminator's parameters, motives and methods.
pub const SHARED: u64 = 67;
/// From here on, two for each row of the session's table.
pub const ROWS: u64 = 68;
const FACTS: u64 = 1 << 62;

/// Question `k` of `of` about a row of the session's table; with `of` 0 it does not last. Its answer is a part of [`Kept::keys`],
/// like that to `KEYS`. There is none where symbols open a seal that it met.
pub fn fact(row: u32, k: usize, of: usize) -> Option<u64> {
    (k.max(of) < 1 << 12).then_some(FACTS | u64::from(row) << 24 | (of << 12 | k) as u64)
}

/// An answer for all threads, to `KEYS` or to a [`fact`] where no symbol holds. It rests on items and on bodies that are never
/// taken back, and on no other finding. Whoever takes it reads what it has read.
pub(crate) struct Lasting {
    what: u64,
    words: Box<[u64]>,
    reads: Box<[(u32, u32)]>,
    /// of the sealed constants among them
    faces: Box<[Held]>,
}

/// By the definition and the kind of question. They go when more bindings are taken in.
pub(crate) type Lasted = Arc<Rows<Box<[OnceLock<Lasting>]>>>;

/// `new`: it is made if it is not there.
fn place_for(all: &Option<Lasted>, what: u64, d: DefId, new: bool) -> Option<&OnceLock<Lasting>> {
    let (kind, of, k) = match what {
        KEYS => (0, 1, 0),
        FACTS..WALKS if what >> 12 & 0xfff > 0 => (1, what >> 12 & 0xfff, what & 0xfff),
        _ => return None,
    };
    let (all, id) = (all.as_ref()?, 2 * d.0 + kind);
    if new && all.find(id).is_none() {
        all.put(id, (0..of).map(|_| OnceLock::new()).collect());
    }
    all.find(id)?.get(k as usize)
}

#[derive(Default)]
pub struct Kept {
    /// how many bindings had been taken in, and bodies taken back
    bindings: usize,
    /// by question, definition and the symbols that hold: a place in `all`
    rows: Map<Key, u32>,
    all: Vec<Finding>,
    /// Answers to questions from `ROWS` on for which nothing was read or paid. Question `ROWS + k` has slot `k % MOST[1]`,
    /// which holds `k / MOST[1]`, the definition plus one, and the answer; a later one takes the slot.
    of_rows: Vec<[u32; 4]>,
    /// how many findings are under way, one for the other; they are too many
    nested: u32,
    too_deep: bool,
    /// a walk is under way, and this one has to be made before it
    walking: bool,
    first: Option<Key>,
    /// the steps of walks that the task has yet to pay
    walked: u64,
    reads: Vec<(u32, u32)>,
    /// places in `all`; the same of the findings under way
    asked: Vec<u32>,
    asking: Vec<u32>,
    /// whether these symbols open a seal that a finding met, or one that it asked for
    opens: Map<(u32, Held), bool>,
    span: (Held, Span),
    /// for answers that are longer; the same of `KEYS`, which end with the task
    pub words: Vec<u64>,
    pub keys: Vec<u64>,
    pub(crate) lasted: Option<Lasted>,
}

/// An answer, its price, its own parts of `reads` and `asked`, and whether the task has read it.
#[derive(Clone, Copy)]
struct Finding {
    found: Found,
    price: u64,
    parts: [[u32; 2]; 2],
    read: bool,
}

fn part<T>(all: &[T], [from, to]: [u32; 2]) -> &[T] {
    &all[from as usize..to as usize]
}

/// The steps that one finding may take; how many words or reads, and how many answers about rows, are kept.
const STEPS: u64 = 1 << 12;
const MOST: [usize; 2] = [1 << 17, 1 << 14];
/// A finding pays for those that it asks for, kept or not, and so much more that none stands on more than so many.
const DEEP: u32 = 32;
/// More stack than a finding takes in practice: 4 KiB a step. A task with less finds everything anew, so that the stack does not turn on other tasks.
const ROOM: usize = (STEPS as usize) << 12;
/// The questions from this number on are walks over texts, which compute nothing. They have no bound but the task's.
pub(crate) const WALKS: u64 = 1 << 63;

impl Kept {
    /// For a task. False: `bindings` has grown, and all that was kept is dropped.
    pub(crate) fn begin(&mut self, bindings: usize) -> bool {
        (self.nested, self.too_deep) = (0, false);
        (self.walking, self.first, self.walked) = (false, None, 0);
        let same = self.bindings == bindings;
        if !same
            || [&self.words, &self.keys]
                .iter()
                .any(|it| it.len() > MOST[0])
            || self.reads.len() > MOST[0]
        {
            *self = Kept::default();
            self.bindings = bindings;
        }
        self.rows.clear();
        self.opens.clear();
        self.all.clear();
        self.reads.clear();
        self.asked.clear();
        self.asking.clear();
        self.keys.clear();
        same
    }

    pub(crate) fn is_given_up(&self) -> bool {
        self.first.is_some()
    }
}

impl Machine<'_> {
    /// A task reads what the finding has read, and those that it asked for; a finding notes that it asks.
    fn takes(&mut self, it: u32) {
        let kept = &mut self.of_items;
        if kept.nested > 0 {
            return kept.asking.push(it);
        }
        let mut work = vec![it];
        while let Some(it) = work.pop() {
            let it = &mut kept.all[it as usize];
            if !std::mem::replace(&mut it.read, true) {
                self.reads.note_all(part(&kept.reads, it.parts[0]));
                work.extend(part(&kept.asked, it.parts[1]));
            }
        }
    }

    /// With whether these symbols open a seal that it met.
    fn has_lasted(&mut self, (what, d, held): Key) -> Option<(Found, bool)> {
        let fact = (FACTS..WALKS).contains(&what);
        (fact || what == KEYS).then_some(())?;
        if self.of_items.nested > 0 {
            return fact.then_some((None, false));
        }
        self.meter.has_room(ROOM).then_some(())?;
        let mut span = std::mem::take(&mut self.of_items.span);
        let it = place_for(&self.of_items.lasted, what, d, false).and_then(OnceLock::get);
        let it = it.filter(|it| it.what == what);
        let mut faces = it.iter().flat_map(|it| &it.faces);
        let opens = held != Held::NONE && faces.any(|&it| self.includes_by(&mut span, held, it));
        self.of_items.span = span;
        let (it, from) = (it?, self.of_items.keys.len());
        self.reads.note_all(&it.reads);
        self.of_items.keys.extend(&it.words);
        let found = [from, self.of_items.keys.len()].map(|n| n as u64);
        Some((Some(found), opens))
    }

    fn opens_a_seal(&mut self, it: u32, held: Held) -> bool {
        // (each with how many of those that it asked for have been looked at)
        let (mut path, mut found) = (vec![(it, 0)], false);
        let mut span = std::mem::take(&mut self.of_items.span);
        while let Some(&mut (it, ref mut next)) = path.last_mut() {
            let [reads, asked] = self.of_items.all[it as usize].parts;
            if *next == 0 && !found {
                let known = self.of_items.opens.get(&(it, held)).copied();
                let mut own = self.faces_among(part(&self.of_items.reads, reads));
                found =
                    known.unwrap_or_else(|| own.any(|it| self.includes_by(&mut span, held, it)));
                drop(own);
                *next = if known.is_some() {
                    asked[1] - asked[0]
                } else {
                    0
                };
            }
            match part(&self.of_items.asked, asked).get(*next as usize) {
                Some(&below) if !found => {
                    *next += 1;
                    path.push((below, 0));
                }
                _ => {
                    self.of_items.opens.insert((it, held), found);
                    path.pop();
                }
            }
        }
        self.of_items.span = span;
        found
    }
}

/// What `find` gives where these symbols hold; none, if it met a limit. It is what it gives where none holds, unless they
/// open a seal that it met there: `find` may look at symbols in no other way.
pub fn of_item<'h, S>(
    holder: &mut S,
    machine: impl Fn(&mut S) -> &mut Machine<'h> + Copy,
    (what, d, held): Key,
    find: impl Fn(&mut S, Held) -> [u64; 2] + Copy,
) -> Found {
    let lasted = machine(holder).has_lasted((what, d, held));
    if let Some((found, false)) = lasted {
        return found;
    }
    if held != Held::NONE && lasted.is_none() {
        let (found, it) = ask(holder, machine, (what, d, Held::NONE), find);
        if !it.is_some_and(|it| machine(holder).opens_a_seal(it, held)) {
            return found;
        }
    }
    if held != Held::NONE && (FACTS..WALKS).contains(&what) {
        return None;
    }
    ask(holder, machine, (what, d, held), find).0
}

/// A walk that needs another is given up, and made again after it, so that the stack does not turn on what is kept.
fn ask<'h, S>(
    holder: &mut S,
    machine: impl Fn(&mut S) -> &mut Machine<'h> + Copy,
    key: Key,
    find: impl Fn(&mut S, Held) -> [u64; 2] + Copy,
) -> (Found, Option<u32>) {
    let (mut work, mut begun) = (Vec::new(), Set::default());
    loop {
        let found = match work.last() {
            None => ask_once(holder, machine, (key, true), find),
            Some(&(what, d, held)) => {
                let walk = |m: &mut Machine, held| m.walk(what, d, held);
                ask_once(machine(holder), |m| m, ((what, d, held), false), walk)
            }
        };
        let kept = &mut machine(holder).of_items;
        if kept.walking || !kept.is_given_up() && work.pop().is_none() {
            return found;
        }
        if let Some(first) = kept.first.take() {
            let new = first != key && begun.insert(first);
            assert!(new, "a body leads back to its own definition");
            work.push(first);
        }
    }
}

/// With its place, if it has read something. `asked`: by the machine, and not for a walk that was given up.
fn ask_once<'h, S>(
    holder: &mut S,
    machine: impl Fn(&mut S) -> &mut Machine<'h> + Copy,
    (key, asked): (Key, bool),
    find: impl Fn(&mut S, Held) -> [u64; 2],
) -> (Found, Option<u32>) {
    let m = machine(holder);
    let walks = key.0 >= WALKS;
    let pay = |m: &mut Machine, price: u64| {
        if m.of_items.nested > 0 && !walks {
            m.meter.tick_steps(price + STEPS / u64::from(DEEP));
        }
    };
    let most = MOST[1] as u64;
    let row = (key.0.checked_sub(ROWS).filter(|_| key.0 < FACTS))
        .map(|k| ((k % most) as usize, (k / most) as u32));
    if let Some((k, of)) = row
        && let Some(&[its, d, from, to]) = m.of_items.of_rows.get(k)
        && [its, d] == [of, key.1.0 + 1]
    {
        pay(m, 0);
        return (Some([from.into(), to.into()]), None);
    }
    if let Some(&it) = m.of_items.rows.get(&key) {
        let Finding { found, price, .. } = m.of_items.all[it as usize];
        m.takes(it);
        pay(m, price);
        return (found, Some(it));
    }
    // (a row is read off in place: it names, and does nothing that is counted or noted)
    if let (Some((k, of)), 0) = (row, m.of_items.nested) {
        let before = (m.meter.steps(), m.reads.noted().len());
        let found = find(holder, key.2);
        let m = machine(holder);
        assert!(before == (m.meter.steps(), m.reads.noted().len()));
        let rows = &mut m.of_items.of_rows;
        rows.resize(rows.len().max(k + 1), [0; 4]);
        let [from, to] = found.map(|n| narrow(n as usize));
        rows[k] = [of, key.1.0 + 1, from, to];
        return (Some(found), None);
    }
    if walks && m.of_items.walking {
        m.of_items.first.get_or_insert(key);
        return (Some([0; 2]), None);
    }
    if m.of_items.nested == DEEP && !walks {
        m.of_items.too_deep = true;
        limit(Limit::Steps)
    }
    let mut other = m.take_aside();
    let lend = |m: &mut Machine<'h>, other: &mut Machine<'h>| {
        swap(&mut m.of_items, &mut other.of_items);
        swap(&mut m.need, &mut other.need);
    };
    other.begin(
        if walks { u64::MAX } else { STEPS },
        u64::MAX,
        m.meter.floor(),
    );
    (m.of_items.nested, m.of_items.walking) = (m.of_items.nested + 1, walks);
    let (from, told) = (m.of_items.asking.len(), m.need.told);
    lend(m, &mut other);
    let found = if walks {
        catch(&mut *other, |m| m, |m| m.walk(key.0, key.1, key.2))
    } else {
        swap(m, &mut other);
        let found = catch(holder, machine, |it| find(it, key.2));
        swap(machine(holder), &mut other);
        found
    };
    let m = machine(holder);
    lend(m, &mut other);
    let below = m.of_items.asking.split_off(from);
    (m.of_items.nested, m.of_items.walking) = (m.of_items.nested - 1, false);
    let found = found.and_then(|it| match m.of_items.too_deep {
        true => Err(Stopped::Limit(Limit::Steps)),
        false => Ok(it),
    });
    let price = if found.is_ok() {
        other.meter.own_steps()
    } else {
        STEPS
    };
    m.of_items.walked += if walks { price } else { 0 };
    if m.of_items.nested == 0 {
        m.meter.steps_beside(std::mem::take(&mut m.of_items.walked));
    }
    // (of those under way, that is known of the first alone)
    let known = m.of_items.nested == 0 || !m.of_items.too_deep;
    m.of_items.too_deep &= !known;
    let alone = told == m.need.told && below.is_empty() && key.2 == Held::NONE;
    let alone = alone && (m.need.felt, other.recurring) == (None, None) && other.broke.is_empty();
    m.broke.append(&mut other.broke);
    m.audit.takes_from(&mut other.audit);
    other.owed.clear();
    m.recurring = other.recurring.or(m.recurring);
    if found.is_ok() && m.of_items.is_given_up() {
        m.aside = Some(other);
        return (None, None);
    }
    let reads = other.reads.noted();
    let found = match found {
        Ok(it) => Some(it),
        Err(Stopped::Limit(Limit::Steps | Limit::Rows)) if known => None,
        Err(stopped) => {
            m.reads.note_all(reads);
            below.into_iter().for_each(|it| m.takes(it));
            m.of_items.first = None;
            m.aside = Some(other);
            stopped.go_on()
        }
    };
    if let (Some([from, to]), true) = (found, alone)
        && let Some(place) = place_for(&m.of_items.lasted, key.0, key.1, true)
    {
        _ = place.set(Lasting {
            what: key.0,
            words: m.of_items.keys[from as usize..to as usize].into(),
            reads: reads.into(),
            faces: m.faces_among(reads).collect(),
        });
    }
    let (kept, mut place) = (&mut m.of_items, None);
    if let (Some((k, of)), Some([from, to]), [], [], 0) = (row, found, reads, &below[..], price) {
        kept.of_rows.resize(kept.of_rows.len().max(k + 1), [0; 4]);
        kept.of_rows[k] = [of, key.1.0 + 1, narrow(from as usize), narrow(to as usize)];
    } else {
        let ends = |it: &Kept| [it.reads.len(), it.asked.len()].map(narrow);
        let (from, it) = (ends(kept), kept.all.len() as u32);
        kept.reads.extend(reads);
        kept.asked.extend(below);
        let (to, read) = (ends(kept), false);
        let parts = [0, 1].map(|k| [from[k], to[k]]);
        (kept.all).push(Finding {
            found,
            price,
            parts,
            read,
        });
        kept.rows.insert(key, it);
        place = Some(it);
        if asked {
            m.takes(it);
        }
    }
    m.aside = Some(other);
    pay(m, price);
    (found, place)
}
