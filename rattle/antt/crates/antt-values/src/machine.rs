// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one thread computes with: the heap of values, the stack of environments, and the meter.

use crate::force::Activation;
use crate::globals::{ConId, Globals};
use crate::hash::Map;
use crate::held::{Held, Span};
use crate::limit::{Limit, Meter, limit};
use crate::raw::{Cells, Room, commit, release};
use crate::reads::Reads;
use crate::shape::Shapes;
use crate::term::{Level, Levels, Pen, Terms, Tm};
use crate::value::*;
use std::cell::{Cell, OnceCell};

/// What is used beyond so many words is given back after the task.
const USUAL: usize = 1 << 17;
/// Lists keep room for so many entries.
pub(crate) const FEW: usize = 1 << 10;
/// The binder of what a reading binds.
pub(crate) const READ: u32 = u32::MAX;
/// Marks the number of a variable that `opened_at` has made.
pub(crate) const OPENED: Atom = 1 << 31;

/// From so many words of values on, `forget_values` gives them back.
const MANY_WORDS: usize = 1 << 22;
/// Free memory is reckoned from the step limit, or from this many steps if the limit is lower: a lower limit makes no step dearer.
const FREE: u64 = 20_000_000;
/// So many words of the heap are asked for at a time.
const AHEAD: usize = 1 << 17;
const FIRST: u32 = 10;
/// The checker's context lies below this place of the stack, and evaluation's frames above.
const CONTEXT: usize = 1 << 18;
/// Above the level of any variable.
const FIRST_FRESH: Atom = 1 << 24;
/// Below so many rows, as a power of two, nothing is forgotten.
const ALWAYS: u32 = 16;
/// The same where values are told apart by their words.
const BY_IDENTITY: u32 = if usize::BITS > 32 { 22 } else { 20 };
const MAX_ROWS: usize = 1 << 26;
/// A row of a table is the upper half of an object's hash over its offset.
const HASH: u64 = !0 << 32;

/// Objects by their parts, in the first 2^`bits` rows.
#[derive(Clone, Copy)]
struct Table<'h> {
    rows: Room<'h>,
    cells: &'h Cells,
    bits: u32,
    taken: usize,
    /// the most bits since the task began
    most: u32,
}

impl Table<'_> {
    fn clear(&mut self, bits: u32) {
        match &self.rows.all()[..1 << self.bits] {
            _ if self.taken == 0 => {}
            rows => rows.iter().for_each(|r| r.set(0)),
        }
        (self.bits, self.taken, self.most) = (bits, 0, self.most.max(bits));
    }

    #[inline(always)]
    fn put(&mut self, row: usize, h: u64, at: usize) {
        self.rows.at(row).set(h & HASH | at as u64);
        self.taken += 1;
    }

    fn fits(&mut self, bits: u32) {
        if 1 << bits > MAX_ROWS {
            limit(Limit::Rows)
        }
        self.rows = (self.cells.wider(1 << bits)).unwrap_or_else(|| limit(Limit::Memory));
    }

    fn grow(&mut self) {
        self.fits(self.bits + 2);
        let rows = self.rows.all()[..1 << self.bits].iter().map(Cell::get);
        let mut all = Vec::new();
        lengthen(&mut all, self.taken, 0);
        all.clear();
        all.extend(rows.filter(|&r| r != 0));
        self.clear(self.bits + 2);
        for it in all {
            let mut row = (it >> (64 - self.bits)) as usize;
            while self.rows.at(row).get() != 0 {
                row = (row + 1) & ((1 << self.bits) - 1);
            }
            self.put(row, it, (it & !HASH) as usize);
        }
    }

    #[inline(always)]
    fn full(&self) -> bool {
        self.taken >> (self.bits - 1) != 0
    }
}

/// From N words, compared whole, to one. It forgets nothing within a task.
pub struct Exact<const N: usize> {
    /// those past `last`, which is one less than a power of two, are free
    rows: Vec<([u64; N], u64)>,
    last: usize,
    taken: usize,
}

impl<const N: usize> Default for Exact<N> {
    fn default() -> Self {
        Exact::new()
    }
}

impl<const N: usize> Exact<N> {
    const FREE: ([u64; N], u64) = ([0; N], 0);
    const FIRST: usize = 64;

    pub fn new() -> Self {
        Exact {
            rows: Vec::new(),
            last: Self::FIRST - 1,
            taken: 0,
        }
    }

    pub fn clear(&mut self) {
        match self.last {
            _ if self.taken == 0 => {}
            ..0x4000 => self.rows[..=self.last].fill(Self::FREE),
            _ => *self = Exact::new(),
        }
        (self.last, self.taken) = (Self::FIRST - 1, 0);
    }

    /// About the words that its entries take.
    pub(crate) fn words(&self) -> usize {
        4 * self.taken * (N + 1)
    }

    /// The key's row, or the free row where it belongs. A key does not begin with zero.
    #[inline(always)]
    fn row(&self, key: [u64; N]) -> usize {
        let mut at = (key.into_iter().fold(0, mix) >> (self.last as u64).leading_zeros()) as usize;
        while self.rows[at].0 != key && self.rows[at].0[0] != 0 {
            at = (at + 1) & self.last;
        }
        at
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.taken
    }

    #[inline(always)]
    pub fn find(&self, key: [u64; N]) -> Option<u64> {
        let row = (self.taken > 0).then(|| self.rows[self.row(key)])?;
        (row.0[0] != 0).then_some(row.1)
    }

    /// 0 if there is none.
    #[inline(always)]
    pub fn get(&self, key: [u64; N]) -> u64 {
        match self.taken {
            0 => 0,
            _ => self.rows[self.row(key)].1,
        }
    }

    #[inline]
    pub fn put(&mut self, key: [u64; N], value: u64) {
        if self.rows.is_empty() {
            self.rows.resize(Self::FIRST, Self::FREE);
        }
        let at = self.row(key);
        self.taken += usize::from(self.rows[at].0[0] == 0);
        self.rows[at] = (key, value);
        if 2 * self.taken > self.last {
            self.grow();
        }
    }

    /// The rows wait behind the wider table while they are put in again.
    #[cold]
    fn grow(&mut self) {
        let old = self.last + 1;
        let new = old << if old < 1 << 18 { 2 } else { 1 };
        lengthen(&mut self.rows, new + old, Self::FREE);
        self.rows.copy_within(..old, new);
        self.rows[..old].fill(Self::FREE);
        self.last = new - 1;
        for k in new..new + old {
            let row = std::mem::replace(&mut self.rows[k], Self::FREE);
            if row.0[0] != 0 {
                let at = self.row(row.0);
                self.rows[at] = row;
            }
        }
    }
}

pub(crate) struct Memory {
    heap: Cells,
    stack: Cells,
    rows: [Cells; 3],
    /// for the machine aside
    aside: OnceCell<Box<Memory>>,
}

impl Memory {
    /// `less`: its heap and stack may come to so many halvings less; at 32 bits, half as many.
    pub(crate) fn new(less: u32) -> Option<Memory> {
        // (at 32 bits these cannot grow in place, so each is mapped whole, and is smaller)
        let wide = usize::BITS == 64;
        let most = |at_64: u32, at_32: u32| 1 << if wide { at_64 - less } else { at_32 - less / 2 };
        let rows = || Cells::new(1 << ALWAYS, MAX_ROWS >> if wide { 0 } else { 6 });
        Some(Memory {
            heap: Cells::new(1 << 19, most(32, 24))?,
            stack: Cells::new(2 * CONTEXT, most(30, 21))?,
            rows: [rows()?, rows()?, rows()?],
            aside: OnceCell::new(),
        })
    }
}

pub struct Machine<'h> {
    pub(crate) g: &'h Globals,
    pub terms: &'h Terms,
    pub(crate) pen: Pen,
    pub meter: Meter,
    heap: Room<'h>,
    top: usize,
    stack: Room<'h>,
    memory: &'h Memory,
    /// where heap and stack end for this task, and where the stack's room does
    ends: [usize; 3],
    /// the words that the task holds outside the heap, and the most that it may hold in all
    beside: [u64; 2],
    /// up to where the heap may grow with no look, and up to where its pages have been asked for
    ready: usize,
    committed: usize,
    /// the words below have been given back
    given_back: usize,
    /// in units of `AHEAD` words: how much of the heap is free or has had its rent paid
    paid: usize,
    forgotten: bool,
    weighed: usize,
    /// how many times `AHEAD` words the heap had then
    weighed_at: usize,
    /// the most MiB that a writer has had
    written: usize,
    /// the highest place of the stack so far
    high: usize,
    /// the first free place of evaluation's part of the stack
    pub sp: usize,
    /// the first free place of the checker's part
    pub cp: usize,
    /// what was made or met in this generation, and in the one before
    young: Table<'h>,
    old: Table<'h>,
    met_again: usize,
    /// where the heap stood when this generation began
    born: usize,
    kept: Table<'h>,
    next_atom: Atom,
    /// the numbers given by binder and level; and each number's binder and level
    opened: (Exact<1>, Vec<[u32; 2]>),
    pub reads: Reads,
    /// the number of the task
    pub(crate) epoch: u32,
    pub(crate) wide: Map<(Tm, u32), &'h [u32]>,
    pub(crate) pending: Vec<Val>,
    pub(crate) shapes: Shapes,
    /// the head forms of calls at one or two closed texts, as of a method at its instance
    pub(crate) methods: Exact<4>,
    /// the values of closed texts and of constants
    pub(crate) closed_values: Exact<2>,
    /// by kind and aux: whether such an object was kept, and how such calls were remembered (force.rs)
    pub(crate) heads: Exact<1>,
    /// the literals that some constructors were found to equal; of a text, its rest
    pub(crate) literals: Exact<1>,
    /// of cases, what their values tell of the argument that is forced (shape.rs)
    pub(crate) loops: Exact<1>,
    /// of cases that may be seen to force an argument when more is opened: one more than the bodies that were
    pub(crate) unread: Exact<1>,
    /// of definitions that came with no body: what this task has found, plus one
    pub(crate) given: Exact<1>,
    /// the unions of sets of symbols
    pub(crate) joined: Exact<1>,
    pub(crate) calls: Vec<Activation>,
    /// a call in the last place of a direct run moves its frame down to here
    pub(crate) floor: usize,
    /// where the stack stood when the innermost head form was asked for
    pub(crate) base: usize,
    /// how many hypotheses are being carried out, one inside the other
    pub(crate) unrolling: u32,
    /// where the heap stood when the outermost head form was asked for; 0 if none is
    pub(crate) older: usize,
    openings_made: u32,
    pub(crate) again: Exact<2>,
    pub(crate) again_since: u32,
    pub(crate) recurring: Option<(Kind, u32)>,
    /// the work that has gone into that, and how many trials of it have failed
    pub(crate) unrolled: (u64, u32),
    /// how many calls were under way when the innermost head form was asked for
    pub(crate) outer_calls: usize,
    /// when a call was last kept, and what it had cost
    pub(crate) last_kept: (u64, u64),
    /// the checker's context, beside its part of the stack
    pub(crate) entries: Vec<crate::check::Entry>,
    /// sets of symbols with several greatest members, written out
    pub(crate) spans: Map<Held, Span>,
    pub(crate) conv: crate::conv::State<'h>,
    /// the first constructor of the numerals' sort
    pub(crate) zero: ConId,
    /// for what is derived from declarations, and lasts
    pub(crate) lasting: Pen,
    /// the values and types of the context that lies on the checker's stack
    pub(crate) checked_in: [Val; 2],
    /// closed terms too keep their calls folded when they are forced
    pub keeps_folded: bool,
    /// a comparison inside another counts for the nesting
    pub comparisons_nest: bool,
    /// a let whose value is an atom is told from that value
    pub names_atoms: bool,
    /// a blank that was given up, solved or not, and that `zonk` has met
    pub given_up_met: Option<crate::term::BlankId>,
    /// for a host that prints values: lines carry the names of their dimensions, and cofibrations how they were written
    pub names_lines: bool,
    /// if not: the names of the lines that were written
    pub(crate) written_lines: Map<u64, crate::term::Name>,
    /// no argument is forced before it is needed, so that what is stuck holds its arguments folded
    pub lazily: bool,
    /// two elements of an empty type are compared as those of any other
    pub reads_empty_types: bool,
    /// a stuck eliminator is written as it stands, also where it is all that a function's call has left
    pub leaves_matches: bool,
    /// Two values that are built alike are wanted as one word, so the table of objects forgets late.
    pub by_identity: bool,
    /// The table forgets late, as above, but variables are not shared.
    pub forgets_late: bool,
    /// A program is run, which meets its values and calls again much later: the table forgets as late as it can.
    pub computes_at_length: bool,
    /// a lazy run that takes turns with a direct one is under way
    pub(crate) by_turns: bool,
    /// of the last refusal in a context of the elaborator's: the text, its depth, and what was compared
    pub refused: (crate::term::Tm, u32, [Val; 2]),
    pub(crate) refused_at: (u32, Val),
    pub(crate) refused_by: crate::check::RefusedBy,
    /// that text and some around it, with their depths, the innermost first
    pub refused_within: Vec<(crate::term::Tm, u32)>,
    /// of an argument or a field among these, by how many had been listed with it: how many equal texts stand before it
    pub refused_after: Vec<(usize, usize)>,
    /// what was said where the code broke
    pub broke: Vec<String>,
    pub(crate) audit: crate::audit::Audit,
    pub(crate) owed: Vec<crate::hold::Held>,
    pub(crate) owed_first: Vec<crate::hold::Held>,
    /// how many of these went with the values
    pub(crate) dropped_unheld: u32,
    pub(crate) owed_types: Vec<(Tm, crate::scope::Cx, Result<Val, (Tm, crate::Held)>)>,
    pub(crate) owed_args: Vec<Tm>,
    pub(crate) blanks: crate::blank::Blanks,
    pub(crate) reading: crate::read::Reading,
    pub(crate) need: crate::need::Need,
    pub(crate) aside: Option<Box<Machine<'h>>>,
    pub of_items: crate::kept::Kept,
}

impl Drop for Machine<'_> {
    fn drop(&mut self) {
        self.pen.give_back(self.terms);
    }
}

/// An object whose parts are being written.
pub(crate) struct Begun {
    at: usize,
    end: usize,
    hash: u64,
    flags: u64,
    youngest: usize,
}

impl Begun {
    #[inline(always)]
    pub(crate) fn add(&mut self, m: &Machine, p: Val) {
        m.word(self.end).set(p.0);
        (self.end, self.hash) = (self.end.wrapping_add(1), mix(self.hash, p.0));
        (self.flags, self.youngest) = (self.flags | p.flags(), self.youngest.max(p.offset()));
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Stack<'h>(Room<'h>);

impl Stack<'_> {
    #[inline(always)]
    pub(crate) fn get(self, env: Env, ix: u32) -> Val {
        Val(self.0.at(env.top.wrapping_sub(1 + ix as usize)).get())
    }
}

/// The key of `heads`, and the mark there of what was kept.
#[inline(always)]
/// To so many rows at least, if there is room.
pub(crate) fn lengthen<T: Clone>(rows: &mut Vec<T>, len: usize, free: T) {
    if rows
        .try_reserve_exact(len.saturating_sub(rows.len()))
        .is_err()
    {
        limit(Limit::Memory)
    }
    rows.resize(rows.len().max(len), free);
}

pub(crate) fn head_of(kind: Kind, aux: u32) -> [u64; 1] {
    [u64::from(aux) << 8 | kind as u64 | 128]
}
pub(crate) const KEPT: u64 = 1 << 8;

#[inline(always)]
fn mix(h: u64, w: u64) -> u64 {
    (h.rotate_left(23) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

impl<'h> Machine<'h> {
    pub(crate) fn new(g: &'h Globals, memory: &'h Memory) -> Machine<'h> {
        let [young, old, kept] = memory.rows.each_ref().map(|rows| Table {
            rows: rows.room(),
            cells: rows,
            bits: FIRST,
            taken: 0,
            most: FIRST,
        });
        let (heap, stack) = (memory.heap.room(), memory.stack.room());
        let words = heap.all().len();
        heap.at(words - 2).set(words as u64 - 2);
        Machine {
            g,
            terms: &g.terms,
            pen: Pen::default(),
            meter: Meter::default(),
            heap,
            top: 0,
            stack,
            memory,
            ends: [0; 3],
            beside: [0; 2],
            ready: 0,
            committed: AHEAD,
            given_back: 0,
            paid: 0,
            forgotten: false,
            weighed: 0,
            weighed_at: 0,
            written: 0,
            high: CONTEXT,
            sp: CONTEXT,
            cp: 0,
            young,
            old,
            met_again: 0,
            born: 0,
            kept,
            next_atom: FIRST_FRESH,
            opened: Default::default(),
            reads: Reads::default(),
            broke: Vec::new(),
            audit: Default::default(),
            owed: Vec::new(),
            owed_first: Vec::new(),
            dropped_unheld: 0,
            owed_types: Vec::new(),
            owed_args: Vec::new(),
            epoch: 1,
            wide: Map::default(),
            pending: Vec::new(),
            shapes: Shapes::new(),
            methods: Exact::new(),
            closed_values: Exact::new(),
            heads: Exact::new(),
            joined: Exact::new(),
            loops: Exact::new(),
            unread: Exact::new(),
            given: Exact::new(),
            literals: Exact::new(),
            calls: Vec::new(),
            floor: 0,
            base: 0,
            unrolling: 0,
            older: 0,
            openings_made: 0,
            again: Exact::new(),
            again_since: 0,
            recurring: None,
            unrolled: (0, 0),
            outer_calls: 0,
            last_kept: (0, 0),
            entries: Vec::new(),
            spans: Map::default(),
            conv: crate::conv::State::default(),
            zero: ConId(u32::MAX - 1),
            lasting: Pen::default(),
            checked_in: [Val::NONE; 2],
            keeps_folded: false,
            comparisons_nest: false,
            reads_empty_types: false,
            names_atoms: false,
            given_up_met: None,
            names_lines: false,
            written_lines: Map::default(),
            lazily: false,
            leaves_matches: false,
            by_identity: false,
            forgets_late: false,
            computes_at_length: false,
            by_turns: false,
            refused: (crate::term::Tm(0), 0, [Val::NONE; 2]),
            refused_at: (0, Val::NONE),
            refused_by: crate::check::RefusedBy::NOTHING,
            refused_within: Vec::new(),
            refused_after: Vec::new(),
            blanks: Default::default(),
            reading: Default::default(),
            need: Default::default(),
            of_items: Default::default(),
            aside: None,
        }
    }

    pub(crate) fn take_aside(&mut self) -> Box<Machine<'h>> {
        self.aside.take().unwrap_or_else(|| {
            let new = || Box::new(Memory::new(5).unwrap_or_else(|| limit(Limit::Memory)));
            let mut it = Box::new(Machine::new(self.g, self.memory.aside.get_or_init(new)));
            it.pen.smaller = 4;
            it
        })
    }

    /// The limits of the tasks to come: steps of the wire, bytes of values, and the floor of the thread's stack.
    pub(crate) fn begin(&mut self, steps: u64, bytes: u64, floor: usize) {
        self.meter.begin(steps, floor);
        let (words, room) = (
            (bytes / 8).min(1 << 40).min(usize::MAX as u64 / 4) as usize,
            self.stack.all().len() - 64,
        );
        self.ends = [words, CONTEXT + words / 4, room.min(CONTEXT + words / 4)];
        let free = steps.clamp(FREE, 1 << 40);
        (self.beside, self.weighed, self.written) = ([0, bytes / 8], 0, 0);
        self.paid = (free * 10 / AHEAD as u64).min(usize::MAX as u64) as usize;
        self.weighed_at = 0;
        self.reset();
    }

    /// The limits of more work on what is there.
    pub(crate) fn begin_again(&mut self, steps: u64, floor: usize) {
        assert!(self.blanks_made() == [0; 2] && self.pending.is_empty() && self.calls.is_empty());
        self.meter.begin(steps, floor);
        self.pen.price();
        self.price_terms_anew();
        (self.unrolled, self.last_kept, self.conv.trees) = ((0, 0), (0, 0), (0, 0));
        (self.recurring, self.lazily) = (None, false);
    }

    /// The terms that follow are priced as those of a task of their own.
    pub fn price_terms_anew(&mut self) {
        self.pen.count_anew();
    }

    /// The task has come to hold so many bytes more outside the heap.
    pub fn holds_beside(&mut self, bytes: usize) {
        self.beside[0] += bytes as u64 / 8;
        match self.beside[1].checked_sub(self.beside[0]) {
            Some(left) if left < self.ends[0] as u64 => {
                (self.ends[0], self.ready) = (left as usize, 0)
            }
            Some(_) => {}
            None => limit(Limit::Bytes),
        }
        self.heap_room(self.top);
    }

    /// The same of what is about to be made: if it is much, the system is asked first.
    pub fn will_hold_beside(&mut self, bytes: usize) {
        if bytes >= 1 << 16 && Vec::<u8>::new().try_reserve_exact(16 * bytes).is_err() {
            limit(Limit::Memory)
        }
        self.holds_beside(bytes);
    }

    /// A writer has so many bytes. They are copied into the part, the frame and the kernel's lists, and then dropped: the most counts.
    #[inline]
    pub(crate) fn has_written(&mut self, bytes: usize) {
        let more = (bytes >> 20).saturating_sub(self.written);
        if more > 0 {
            self.written += more;
            self.holds_beside(more.saturating_mul(4 << 20));
        }
    }

    /// What its tables and terms have come to counts too.
    #[cold]
    pub(crate) fn weigh(&mut self) {
        let rows = [&self.young, &self.old, &self.kept].map(|it| 1 << it.bits);
        let lists = 3 * (size_of_val(&self.calls[..]) / 8 + self.pending.len());
        let lists = lists + self.opened.0.words() + self.opened.1.len();
        let found = self.methods.words() + self.closed_values.words() + self.heads.words();
        let now = self.reading.words() + self.blanks.words() + self.conv.words() + self.pen.words();
        let now = now + rows.iter().sum::<usize>() + lists + found;
        let more = now.saturating_sub(self.weighed);
        self.weighed += more;
        self.holds_beside(8 * more);
    }

    /// What `work` makes is not weighed, and takes no room from what follows.
    pub(crate) fn unweighed<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let (ends, top, due) = (self.ends, self.top, self.meter.weighs_at(u64::MAX));
        let at = std::mem::replace(&mut self.weighed_at, usize::MAX);
        (self.ends[0], self.ends[1]) = (usize::MAX, usize::MAX);
        let done = work(self);
        self.meter.weighs_at(due);
        (self.ends, self.ready) = (ends, 0);
        self.ends[0] += self.top - top;
        self.weighed_at = at.max(self.top / AHEAD);
        done
    }

    /// Steps of the wire, and the most bytes of values that were held.
    pub fn cost(&self) -> (u64, u64) {
        (
            self.meter.steps_with_the_rent(),
            8 * ((self.top + self.high - CONTEXT) as u64 + self.beside[0]),
        )
    }

    /// After a task: what it has held beyond the usual is given back at once.
    pub(crate) fn rest(&mut self) {
        let (meter, mut next) = (self.meter.beside(u64::MAX), Some(self));
        while let Some(m) = next {
            let much = m.top > USUAL || m.high > CONTEXT + USUAL || m.pen.holds_much();
            if much || m.blanks.holds_much() {
                // (one aside may have been used last on another thread)
                m.meter = meter.beside(0);
                m.reset();
            }
            m.need.rest();
            next = m.aside.as_deref_mut();
        }
    }

    /// Whoever asks needs no value and no blank that has been made, and goes on with finished terms: if the values are
    /// many, their pages are given back. Their places are not used again, and to look at one of them is a panic.
    pub fn forget_values(&mut self) {
        if self.top > MANY_WORDS {
            let (top, sp, high) = (self.top, self.sp, self.high);
            self.dropped_unheld = (self.owed.len() + self.owed_first.len()) as u32;
            self.drop_values();
            release(&self.heap.all()[..self.committed]);
            (self.top, self.born, self.committed, self.given_back) = (top, top, top, top);
            (self.sp, self.high, self.forgotten) = (sp, high, true);
        }
    }

    pub fn has_forgotten(&self) -> bool {
        self.forgotten
    }

    /// Forgets the last task.
    fn reset(&mut self) {
        self.drop_values();
        (self.forgotten, self.recurring, self.openings_made) = (false, None, 0);
        self.dropped_unheld = 0;
        self.meter.reset();
        self.given.clear();
        self.reads.reset();
        self.pen.begin_own(self.terms);
        self.blanks.reset();
        (self.names_lines, self.keeps_folded, self.lazily) = (false, false, false);
        (self.leaves_matches, self.by_identity, self.comparisons_nest) = (false, false, false);
        (self.names_atoms, self.given_up_met, self.forgets_late) = (false, None, false);
        (self.reads_empty_types, self.computes_at_length) = (false, false);
        if self.epoch == u32::MAX {
            (self.shapes, self.epoch) = (Shapes::new(), 0);
        }
        self.epoch += 1;
        self.shapes.reset();
        self.zero = self.bound_zero();
    }

    fn drop_values(&mut self) {
        let from = USUAL.max(std::mem::take(&mut self.given_back));
        release(&self.heap.all()[from.min(self.committed)..self.committed]);
        (self.ready, self.committed) = (0, USUAL.min(self.committed));
        release(&self.stack.all()[(CONTEXT + USUAL / 8).min(self.high)..self.high]);
        for table in [&mut self.young, &mut self.old, &mut self.kept] {
            let most = std::mem::replace(&mut table.most, FIRST);
            table.clear(FIRST);
            release(&table.rows.all()[1 << ALWAYS.min(most)..1 << most]);
        }
        self.met_again = 0;
        (self.top, self.sp, self.cp, self.next_atom) = (0, CONTEXT, 0, FIRST_FRESH);
        (self.high, self.unrolling, self.unrolled, self.older) = (CONTEXT, 0, (0, 0), 0);
        self.opened.0.clear();
        self.opened.1.clear();
        self.opened.1.shrink_to(FEW);
        self.methods.clear();
        self.closed_values.clear();
        self.again.clear();
        self.again_since = 0;
        for table in [
            &mut self.heads,
            &mut self.joined,
            &mut self.loops,
            &mut self.unread,
            &mut self.literals,
        ] {
            table.clear();
        }
        self.wide.clear();
        self.wide.shrink_to(FEW);
        self.written_lines.clear();
        self.written_lines.shrink_to(FEW);
        self.spans.clear();
        self.spans.shrink_to(FEW);
        self.pending.clear();
        self.pending.shrink_to(FEW);
        self.calls.clear();
        self.calls.shrink_to(FEW);
        if self.entries.capacity() > FEW {
            release(&self.stack.all()[FEW..self.entries.capacity().min(CONTEXT)]);
            self.entries = Vec::new();
        }
        (self.outer_calls, self.last_kept) = (0, (0, 0));
        self.conv.reset();
        self.owed.clear();
        self.owed_first.clear();
        self.owed_types.clear();
        self.owed_args.clear();
        (self.audit.declares_data, self.audit.holds) = (false, false);
        self.checked_in = [Val::NONE; 2];
        self.slot(usize::MAX).set(Val::NONE.0);
        self.reading.reset();
    }

    #[inline(always)]
    pub fn tick(&mut self) {
        self.meter.tick(1);
    }

    /// The number of a dimension or cofibration variable that is no context's, from which its level can be told.
    pub(crate) fn opened_at(&mut self, binder: u32, level: u32) -> Atom {
        if binder == 0 {
            return level;
        }
        let key = [u64::from(binder) << 32 | u64::from(level)];
        if let known @ 1.. = self.opened.0.get(key) {
            return known as Atom;
        }
        let new = self.opened_once(binder, level);
        self.opened.0.put(key, new.into());
        new
    }

    /// The same of a binder for which no one asks again.
    pub(crate) fn opened_once(&mut self, binder: u32, level: u32) -> Atom {
        let all = &mut self.opened.1;
        let new = OPENED.checked_add(all.len() as u32);
        all.push([binder, level]);
        new.unwrap_or_else(|| limit(Limit::Ids))
    }

    fn as_opened(&self, x: Atom) -> Option<[u32; 2]> {
        self.opened.1.get(x.checked_sub(OPENED)? as usize).copied()
    }

    /// The level at which such a variable, or one of a context, was bound.
    pub fn level_of_atom(&self, x: Atom) -> u32 {
        self.as_opened(x).map_or(x, |it| it[1])
    }

    /// Of two dimensions: an end comes first, and a variable before those that are bound inside it.
    pub(crate) fn comes_first(&self, r: Val, s: Val) -> bool {
        match [r, s].map(|it| self.as_opened(it.atom()?)) {
            [Some(r), Some(s)] => r < s,
            _ => r.payload() < s.payload(),
        }
    }

    /// A dimension or cofibration variable that occurs in no value whose flags lie within `avoid`.
    pub fn fresh(&mut self, avoid: u64) -> Atom {
        let free = (avoid >> 6).trailing_ones();
        if free < EXACT {
            return free;
        }
        self.next_atom = self
            .next_atom
            .checked_add(1)
            .unwrap_or_else(|| limit(Limit::Ids));
        self.next_atom
    }

    #[inline(always)]
    pub(crate) fn heap_top(&self) -> usize {
        self.top + 1
    }

    #[inline(always)]
    fn word(&self, at: usize) -> &'h Cell<u64> {
        self.heap.at(at)
    }

    #[inline(always)]
    fn heap_room(&mut self, end: usize) {
        if end > self.ready {
            self.more_room(end);
        }
    }

    #[cold]
    fn more_room(&mut self, end: usize) {
        // (this is entered at other places too, which go by what the worker has done before)
        if end / AHEAD > self.weighed_at {
            self.weighed_at = end / AHEAD;
            self.weigh();
            // (nothing is collected, so that what is held past a share of the steps counts as work; a tactic has its own bounds)
            let more = (self.weighed_at + self.weighed / AHEAD).saturating_sub(self.paid);
            if !self.meter.all_counts {
                self.paid += more;
                self.meter.rent((2 * more * AHEAD) as u64);
            }
        }
        if end > self.ends[0] {
            limit(Limit::Bytes)
        }
        if end + AHEAD + 64 > self.heap.all().len() {
            let wider = self.memory.heap.wider(end + AHEAD + 64);
            self.heap = wider.unwrap_or_else(|| limit(Limit::Memory));
            let row = self.heap.all().len() - 2;
            self.word(row).set(row as u64);
        }
        if end > self.committed {
            let to = end + (end / 2).clamp(AHEAD / 16, AHEAD);
            commit(&self.heap.all()[end..to]);
            self.committed = to;
        }
        let next = self.weighed_at.saturating_add(1).saturating_mul(AHEAD) - 1;
        self.ready = self.committed.min(self.ends[0]).min(next);
    }

    #[inline(always)]
    #[track_caller]
    pub fn header(&self, v: Val) -> Header {
        assert!(
            v.0 & 1 == 0 && v.0 & 31 >= Tag::Lit as u64,
            "a value with parts was expected"
        );
        let header = self.word(v.payload().wrapping_sub(1)).get();
        assert!(header != 0, "a value that was given back");
        Header(header)
    }

    #[inline(always)]
    #[track_caller]
    pub fn kind(&self, v: Val) -> Kind {
        self.header(v).kind()
    }

    /// The parts of a value whose kind the rules take for granted.
    #[inline(always)]
    #[track_caller]
    pub fn as_kind(&self, v: Val, kinds: &[Kind]) -> Run<'h> {
        if !self.kind_of(v).is_some_and(|kind| kinds.contains(&kind)) {
            self.ill_typed("a value is not of the kind that its type says")
        }
        self.parts(v)
    }

    /// The kind, if the value is an object.
    pub fn kind_of(&self, v: Val) -> Option<Kind> {
        (v.tag() >= Tag::Lit).then(|| self.kind(v))
    }

    #[inline(always)]
    #[track_caller]
    pub fn aux(&self, v: Val) -> u32 {
        self.header(v).aux()
    }

    #[inline(always)]
    pub fn part(&self, v: Val, k: usize) -> Val {
        Val(self.word(v.payload().wrapping_add(k)).get())
    }

    #[inline(always)]
    #[track_caller]
    pub fn parts(&self, v: Val) -> Run<'h> {
        assert!(v.tag() != Tag::Lit, "a literal has no values for parts");
        self.words_of(v)
    }

    /// The words of an object: its parts, or the limbs of a numeral, or the bytes of a text.
    #[inline(always)]
    #[track_caller]
    pub fn words_of(&self, v: Val) -> Run<'h> {
        let at = v.payload();
        Run(&self.heap.all()[at..at + self.header(v).len()])
    }

    /// What a waiting value came to, which may wait in its turn; of a Π its domain; of a stuck value its type. `NONE` until it is set.
    #[inline(always)]
    pub fn cell(&self, v: Val) -> Val {
        Val(self.word(v.payload().wrapping_sub(3)).get())
    }

    #[inline(always)]
    pub fn set_cell(&self, v: Val, to: Val) {
        assert!(v.tag() >= Tag::Pi);
        self.word(v.payload().wrapping_sub(3)).set(to.0);
    }

    /// Of a call or of an elimination that waits: what one step made of it.
    #[inline(always)]
    pub(crate) fn stepped(&self, v: Val) -> &'h Cell<u64> {
        assert!(matches!(v.tag(), Tag::Call | Tag::Flex));
        self.word(v.payload().wrapping_sub(4))
    }

    /// The object of these parts: one word for equal parts, as far as the table remembers.
    #[inline(always)]
    pub fn mk(&mut self, kind: Kind, aux: u32, parts: impl IntoIterator<Item = Val>) -> Val {
        self.make(kind, kind.tag(), aux, 0, parts)
    }

    /// An elimination of part 0, which is neutral (or, of `Elim`, anything).
    #[inline(always)]
    pub fn mk_frame(
        &mut self,
        kind: Kind,
        aux: u32,
        on: Val,
        rest: impl IntoIterator<Item = Val>,
    ) -> Val {
        let tag = if on.stuck() { Tag::Ne } else { Tag::Flex };
        if on.stale() && kind != Kind::App {
            self.mark_taken_apart(on);
        }
        self.make(kind, tag, aux, 0, [on].into_iter().chain(rest))
    }

    /// The variable of this de Bruijn level and type, for a binder that is opened and under which nothing is kept.
    pub fn var(&mut self, level: usize, ty: Val) -> Val {
        self.var_of(level, ty, 0)
    }

    /// The same with the number of its binder, by which a reading tells it from others of its level; conversion does not.
    pub fn var_of(&mut self, level: usize, ty: Val, binder: u32) -> Val {
        let parts = [ty, Val::nat(binder.into())];
        self.make(Kind::Var, Tag::Var, level as u32, OPEN, parts)
    }

    /// The variable that a reading binds.
    pub fn read_var(&mut self, level: u32, ty: Val) -> Val {
        self.var_of(level as usize, ty, READ)
    }

    /// A variable like no other, for a context or a binder under which something may be kept.
    pub fn fresh_var(&mut self, level: u32, ty: Val) -> Val {
        let binder = self.new_binder();
        self.var_of(level as usize, ty, binder)
    }

    pub(crate) fn new_binder(&mut self) -> u32 {
        self.openings_made += 1;
        self.openings_made
    }

    #[track_caller]
    pub fn binder_of(&self, x: Val) -> u32 {
        assert!(x.tag() == Tag::Var, "a value of another kind");
        (self.part(x, 1).0 >> 1) as u32
    }

    /// `flags`: its own, beside those of its parts.
    #[inline(always)]
    pub fn make(
        &mut self,
        kind: Kind,
        tag: Tag,
        aux: u32,
        flags: u64,
        parts: impl IntoIterator<Item = Val>,
    ) -> Val {
        let parts = parts.into_iter();
        let most = parts.size_hint().1.filter(|&n| n < Header::MAX_PARTS);
        let mut new = self.begin_object(tag, flags, most.unwrap_or(0));
        for p in parts {
            if most.is_none() {
                self.heap_room(new.end + 1);
            }
            new.add(self, p);
        }
        self.end_object(new, kind, tag, aux)
    }

    /// The same of some parts and a run.
    #[inline(always)]
    pub(crate) fn make_of<const N: usize>(
        &mut self,
        (kind, tag, aux): (Kind, Tag, u32),
        flags: u64,
        front: [Val; N],
        rest: Run,
    ) -> Val {
        let mut new = self.begin_object(tag, flags, N + rest.len());
        for p in front {
            new.add(self, p);
        }
        for p in rest.0 {
            new.add(self, Val(p.get()));
        }
        self.end_object(new, kind, tag, aux)
    }

    /// With room for so many parts.
    #[inline(always)]
    pub(crate) fn begin_object(&mut self, tag: Tag, flags: u64, parts: usize) -> Begun {
        let cells = usize::from(tag >= Tag::Pi) + usize::from(matches!(tag, Tag::Call | Tag::Flex));
        let at = self.top + 2 + cells;
        self.heap_room(at + parts);
        let (end, hash, youngest) = (at, 0, 0);
        Begun {
            at,
            end,
            hash,
            flags,
            youngest,
        }
    }

    #[inline(always)]
    pub(crate) fn end_object(&mut self, mut it: Begun, kind: Kind, tag: Tag, aux: u32) -> Val {
        if tag == Tag::Lit {
            (it.flags, it.youngest) = (0, 0);
        }
        let header = Header::new(kind, (it.end - it.at).min(Header::MAX_PARTS - 1), aux);
        let new = Val::object(it.at, tag, it.flags);
        self.commit(header, new, mix(it.hash, header.0), it.youngest)
    }

    /// The numeral of these limbs, which are asked for in order; the last ones may be zero.
    #[inline(always)]
    pub(crate) fn wide(&mut self, len: usize, mut limb: impl FnMut(usize) -> u64) -> Val {
        self.meter.tick(len as u64 / 4);
        if len >= Header::MAX_PARTS {
            self.meter.too_wide()
        }
        let at = self.top + 2;
        self.heap_room(at + len);
        let out = &self.heap.all()[at..at + len];
        out.iter().enumerate().for_each(|(k, w)| w.set(limb(k)));
        let out = &out[..out.iter().rposition(|w| w.get() != 0).map_or(0, |k| k + 1)];
        match out {
            [] => return Val::nat(0),
            [n] if n.get() <= Val::MAX_NAT => return Val::nat(n.get()),
            _ => {}
        }
        let (fours, rest) = out.as_chunks::<4>();
        let lanes = fours
            .iter()
            .fold([0; 4], |h, w| [0, 1, 2, 3].map(|k| mix(h[k], w[k].get())));
        let h = lanes
            .into_iter()
            .chain(rest.iter().map(Cell::get))
            .fold(0, mix);
        let (header, new) = (
            Header::new(Kind::Big, out.len(), 0),
            Val::object(at, Tag::Lit, 0),
        );
        self.commit(header, new, mix(h, header.0), 0)
    }

    /// The object whose parts have just been written, unless its like is known. The first object that is made
    /// over a youngest part is noted beside that part, and the others in the tables.
    #[inline(never)]
    fn commit(&mut self, header: Header, new: Val, h: u64, youngest: usize) -> Val {
        let at = new.payload();
        let end = at + header.len();
        if header.len() >= 8 {
            if header.len() >= Header::MAX_PARTS - 1 {
                self.meter.too_wide()
            }
            self.meter.tick(header.len() as u64 / 8);
        }
        let parts = Run(&self.heap.all()[at..end]);
        let first = self.first_over(youngest);
        if first.get() == 0 {
            first.set(h & HASH | at as u64);
        } else if let Some(known) = self.is(first.get(), h, header, parts) {
            return new.moved_to(known);
        } else {
            let row = match self.find(&self.young, h, header, parts) {
                Ok(known) => return new.moved_to(known),
                Err(row) => row,
            };
            let older = self.old.taken + self.kept.taken > 0;
            let known = if older {
                self.find_older(h, header, parts)
            } else {
                None
            };
            self.young.put(row, h, known.unwrap_or(at));
            if self.young.full() {
                self.next_generation();
            }
            if let Some(known) = known {
                return new.moved_to(known);
            }
        }
        // (the row, and two cells at most)
        for cell in [self.top, (self.top + at) / 2 - 1, at - 2] {
            self.word(cell).set(0);
        }
        self.word(at - 1).set(header.0);
        self.top = end;
        new
    }

    /// The row beside an object. Of no object (0): a row that is taken and names nothing.
    #[inline(always)]
    fn first_over(&self, youngest: usize) -> &'h Cell<u64> {
        self.word(youngest.wrapping_sub(2))
    }

    /// The offset that a row names, if the object there is this one.
    #[inline(always)]
    fn is(&self, row: u64, h: u64, header: Header, parts: Run) -> Option<usize> {
        let at = (row & !HASH) as usize;
        let same = (row ^ h) & HASH == 0
            && self.word(at - 1).get() == header.0
            && parts.same(Run(&self.heap.all()[at..at + parts.len()]));
        same.then_some(at)
    }

    /// The object's offset, or the row where it belongs.
    #[inline(always)]
    fn find(&self, table: &Table, h: u64, header: Header, parts: Run) -> Result<usize, usize> {
        let mut row = (h >> (64 - table.bits)) as usize;
        loop {
            let it = table.rows.at(row).get();
            if it == 0 {
                return Err(row);
            }
            if let Some(at) = self.is(it, h, header, parts) {
                return Ok(at);
            }
            row = (row + 1) & ((1 << table.bits) - 1);
        }
    }

    #[inline]
    fn find_older(&mut self, h: u64, header: Header, parts: Run) -> Option<usize> {
        // an object of the old generation has no part that was made since
        let young = |p: Val| p.tag() >= Tag::Lit && p.payload() >= self.born;
        if (header.kind().tag() == Tag::Lit || !parts.iter().any(young))
            && let Ok(known) = self.find(&self.old, h, header, parts)
        {
            self.met_again += 1;
            return Some(known);
        }
        let kept =
            self.kept.taken > 0 && self.heads.get(head_of(header.kind(), header.aux())) & KEPT != 0;
        kept.then(|| self.find(&self.kept, h, header, parts).ok())?
    }

    fn hash(&self, v: Val) -> u64 {
        mix(
            self.words_of(v).iter().fold(0, |h, p| mix(h, p.0)),
            self.header(v).0,
        )
    }

    /// A small table grows. Else the old generation is forgotten, and the next is larger if the old was of use.
    #[cold]
    fn next_generation(&mut self) {
        let most = match (
            self.computes_at_length,
            self.by_identity || self.forgets_late,
        ) {
            (true, _) => MAX_ROWS.ilog2(),
            (_, true) => BY_IDENTITY,
            _ => ALWAYS,
        };
        if self.young.bits < most {
            return self.young.grow();
        }
        let wider = self.met_again * 16 > self.young.taken && 2 << self.young.bits <= MAX_ROWS;
        self.old.fits(self.young.bits + u32::from(wider));
        self.old.clear(self.young.bits + u32::from(wider));
        std::mem::swap(&mut self.young, &mut self.old);
        (self.met_again, self.born) = (0, self.top);
    }

    /// An object with a cell that cost much to fill: it is found again until the task ends.
    pub fn keep(&mut self, v: Val) {
        let h = self.hash(v);
        if let Err(row) = self.find(&self.kept, h, self.header(v), self.words_of(v)) {
            self.kept.put(row, h, v.payload());
            let head = head_of(self.kind(v), self.aux(v));
            self.heads.put(head, self.heads.get(head) | KEPT);
            if self.kept.full() {
                self.kept.grow();
            }
        }
    }

    /// What the object of these parts came to, if it is known. `dear`: only what was kept is looked for.
    #[inline]
    pub(crate) fn result_of(&mut self, kind: Kind, aux: u32, parts: Run, dear: bool) -> Val {
        let first = self
            .first_over(parts.iter().fold(0, |y, p| y.max(p.offset())))
            .get();
        if first == 0 {
            return Val::NONE;
        }
        let header = Header::new(kind, parts.len(), aux);
        let h = mix(parts.iter().fold(0, |h, p| mix(h, p.0)), header.0);
        let known = self.is(first, h, header, parts).or_else(|| match dear {
            true => self.find(&self.kept, h, header, parts).ok(),
            false => (self.find(&self.young, h, header, parts).ok())
                .or_else(|| self.find_older(h, header, parts)),
        });
        known.map_or(Val::NONE, |at| Val(self.word(at - 3).get()))
    }

    /// Values side by side that are no object.
    #[inline(always)]
    pub fn raw<const N: usize>(&mut self, values: [Val; N]) -> Run<'h> {
        let at = self.top;
        self.heap_room(at + N);
        values
            .iter()
            .enumerate()
            .for_each(|(k, v)| self.word(at + k).set(v.0));
        self.top += N;
        Run(&self.heap.all()[at..at + N])
    }

    #[inline(always)]
    pub fn slot(&self, at: usize) -> &'h Cell<u64> {
        self.stack.at(at)
    }

    #[inline(always)]
    pub(crate) fn stack(&self) -> Stack<'h> {
        Stack(self.stack)
    }

    #[inline(always)]
    pub fn get(&self, env: Env, ix: u32) -> Val {
        self.stack().get(env, ix)
    }

    #[inline(always)]
    pub fn push(&mut self, v: Val) {
        self.slot(self.sp).set(v.0);
        self.raise_sp(self.sp.wrapping_add(1));
    }

    #[inline(always)]
    pub fn raise_sp(&mut self, to: usize) {
        self.sp = to;
        if to > self.high {
            if to > self.ends[2] {
                self.more_stack(to)
            }
            self.high = to;
        }
    }

    #[cold]
    fn more_stack(&mut self, to: usize) {
        if to > self.ends[1] {
            limit(Limit::Bytes)
        }
        let (last, wider) = (
            self.slot(usize::MAX).get(),
            self.memory.stack.wider(to + 64),
        );
        self.stack = wider.unwrap_or_else(|| limit(Limit::Memory));
        self.slot(usize::MAX).set(last);
        self.ends[2] = self.ends[1].min(self.stack.all().len() - 64);
    }

    /// What was pushed since `sp` was `from`.
    #[inline(always)]
    pub fn pushed(&self, from: usize) -> Run<'h> {
        Run(&self.stack.all()[from..self.sp])
    }

    pub fn between(&self, from: usize, to: usize) -> Run<'h> {
        Run(&self.stack.all()[from..to])
    }

    /// An environment of these values, the outermost first. Whoever asks puts `sp` back.
    pub fn frame(&mut self, lv: Lenv, values: impl IntoIterator<Item = Val>) -> Env {
        values.into_iter().for_each(|v| self.push(v));
        Env { top: self.sp, lv }
    }

    /// One more variable, on an environment that is on top of the stack.
    #[inline(always)]
    pub fn bind(&mut self, env: Env, v: Val) -> Env {
        assert!(env.top == self.sp);
        self.push(v);
        Env {
            top: self.sp,
            ..env
        }
    }

    /// The same in the checker's part. Whoever asks puts `cp` back.
    pub fn cx_bind(&mut self, env: Env, v: Val) -> Env {
        assert!(env.top == self.cp);
        if self.cp + 1 >= CONTEXT {
            limit(Limit::Memory)
        }
        self.slot(self.cp).set(v.0);
        self.cp += 1;
        Env {
            top: self.cp,
            ..env
        }
    }

    pub fn inst_levels(&mut self, ls: Levels, args: Levels) -> Levels {
        self.terms.build(&mut self.pen).inst_levels(ls, args)
    }

    pub fn inst_level(&mut self, l: Level, args: Levels) -> Level {
        self.terms.build(&mut self.pen).inst_level(l, args)
    }
}
