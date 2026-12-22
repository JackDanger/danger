// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values back to terms, with calls left folded: the read-back, which under a renaming is also the inversion of a blank's
//! environment. Closures are read by substitution into their texts, and text that does not move is used again.

use crate::bitset::BitSet;
use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{ConId, DataId, DefId, RecId};
use crate::hash::{Map, Set};
use crate::hold::Held as Holds;
use crate::limit::{Limit, limit};
use crate::machine::{Exact, FEW, Machine, OPENED, READ};
use crate::scope::{Cx, Entry, Scope};
use crate::term::{
    Binder, BlankId, Builder, DIM, LEVEL, Level, Levels, Name, Node, Terms, Tm, tag,
};
use crate::value::*;
use crate::view::View;

/// How the variables of a value are written.
#[derive(Clone)]
pub struct Ren {
    /// the values of the context that is read from; its variables below `prefix`, which is no more than `src`, stand for themselves
    pub env: Val,
    pub prefix: u32,
    /// its lets, as `Cx::lets`: below `prefix` their values are written as their variables
    pub lets: Val,
    /// the context whose lets these are; `lets` may be a part of them
    pub home: Cx,
    /// no let is named: a blank stands for the value of a large one until the term is finished
    pub bare: bool,
    /// other levels, with what they become
    pub extra: Sent,
    /// fields of variables that count as variables, with the level that they become
    pub fields: Vec<(Val, u32)>,
    /// levels from `src` on are bound in the reading, and become those from `dst` on
    pub src: u32,
    pub dst: u32,
    /// the blank that is being solved
    pub occurs: Option<BlankId>,
    /// A call whose arguments have no reading is opened, as long as `Machine::openings` lasts. What it drops is not read, and
    /// what does not offend is computed only where no call around may drop it.
    pub opens: bool,
    /// also where the offense lies under an open blank
    pub opens_all: bool,
    /// what offends at a type with one element is written as that element
    pub elements: bool,
    /// a dimension that has no place is noted, and the reading goes on: `Machine::dimensions_met`
    pub notes: bool,
    /// an eliminator that a function's call has left is written as the call
    pub calls: bool,
    pub way: Way,
    /// the definitions whose calls `Way::Normal` computes too
    pub through: Vec<DefId>,
    /// `Way::Normal` computes nothing that is closed, and coercions and compositions in data types, or where a function or record is taken apart
    pub at_data: bool,
    /// but for what is closed
    pub closed_too: bool,
    /// the guards at which the reading stops; none: at all. The others are noted: `Machine::guards_met`.
    pub bars: Option<Vec<BlankId>>,
    /// the renaming's number in the tables (no binder's): `Machine::stamp`, or 0 of a context's own
    pub stamp: u32,
    /// the number of this way of reading, if what it finds holds in each context that begins with the variables that are named; else 0
    pub anywhere: u32,
}

/// Where variables go, by their levels, with the binder whose variable is meant: see `Machine::send`.
#[derive(Clone, Default)]
pub struct Sent(Map<u32, (u32, Option<u32>)>);

impl Sent {
    /// Sends the variable that the renaming's environment has at level `l`, or any variable of that level if it has none. Gives where it
    /// went before.
    pub fn level(&mut self, l: u32, to: u32) -> Option<u32> {
        self.0.insert(l, (to, None)).map(|it| it.0)
    }

    pub fn get(&self, l: u32) -> Option<u32> {
        self.0.get(&l).map(|it| it.0)
    }

    pub fn remove(&mut self, l: u32) -> Option<u32> {
        self.0.remove(&l).map(|it| it.0)
    }

    pub fn retain(&mut self, f: impl Fn(u32) -> bool) {
        self.0.retain(|_, it| f(it.0));
    }

    pub fn sorted(&self) -> Vec<(u32, u32)> {
        Vec::from_iter(self.0.sorted().into_iter().map(|it| (*it.0, it.1.0)))
    }
}

impl Extend<(u32, u32)> for Sent {
    fn extend<T: IntoIterator<Item = (u32, u32)>>(&mut self, all: T) {
        all.into_iter().for_each(|(l, to)| _ = self.level(l, to));
    }
}

impl FromIterator<(u32, u32)> for Sent {
    fn from_iter<T: IntoIterator<Item = (u32, u32)>>(all: T) -> Sent {
        let mut it = Sent::default();
        it.extend(all);
        it
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Way {
    Inner,
    /// what names nothing that offends is not written: the term tells only that there is one
    Scan,
    /// definitions stay folded, and all else is computed
    Normal,
}

impl Ren {
    /// The renaming that writes a context's values in that context.
    pub fn own(cx: Cx) -> Ren {
        Ren {
            env: cx.env.list,
            prefix: cx.depth,
            lets: cx.lets,
            home: cx,
            bare: false,
            extra: Sent::default(),
            fields: Vec::new(),
            src: cx.depth,
            dst: cx.depth,
            occurs: None,
            opens: false,
            opens_all: false,
            elements: false,
            notes: false,
            calls: true,
            way: Way::Inner,
            through: Vec::new(),
            at_data: false,
            closed_too: false,
            bars: None,
            stamp: 0,
            anywhere: 0,
        }
    }

    /// The same for a term that is to hold wherever the bound variables are given.
    pub fn bare(cx: Cx) -> Ren {
        let bare = cx.lets != Val::NONE;
        Ren {
            bare,
            ..Ren::own(cx)
        }
    }

    /// The context for which it was made.
    pub fn home(&self) -> Cx {
        self.home
    }

    /// The context's own texts read as themselves.
    fn takes_texts(&self) -> bool {
        !self.bare && self.lets == self.home.all_lets()
    }

    #[inline]
    pub fn level(&self, l: u32) -> Option<u32> {
        if l < self.prefix {
            Some(l)
        } else if let Some(to) = self.extra.get(l) {
            Some(to)
        } else {
            l.checked_sub(self.src).map(|l| l + self.dst)
        }
    }

    /// The same where the reading has bound the levels from `src` to `d`.
    #[inline]
    fn below(&self, l: u32, d: u32) -> Option<u32> {
        self.level(l)
            .filter(|_| l < d || self.extra.get(l).is_some())
    }

    /// The depth of the term where that of the values is `d`.
    #[inline]
    fn depth(&self, d: u32) -> u32 {
        d - self.src + self.dst
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// a variable of any class that the renaming does not take
    Scope,
    /// the blank that is being solved
    Occurs,
    /// a blank that guards a value
    Guard,
    /// no opening was left
    Bound,
    /// a value that has no term without its type
    Untyped,
}

/// Why a value has no reading.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stop {
    pub why: Why,
    /// the way to it: `Machine::path`
    way: u32,
}

pub type Read = Result<Tm, Stop>;
type Stays = fn(&Terms, Tm, u32) -> bool;
type Rewrites<'f, 'h> = dyn FnMut(&mut Machine<'h>, Tm, u32) -> Option<Tm> + 'f;

#[derive(Default)]
pub struct Reading {
    /// by value, renaming and depth
    values: Exact<3>,
    texts: Exact<5>,
    finished: Exact<4>,
    /// for each binder over the part that is being filled in: whether it is a let, and a name for those so far
    pub(crate) over: Vec<(bool, u64)>,
    moved: Exact<2>,
    /// what `offends` found
    offending: Exact<2>,
    /// the values under renamings that have a stamp
    renamed: Exact<3>,
    /// those under `Ren::anywhere`, each with its depth, and then with the entries that it may name
    pub(crate) anywhere: Exact<3>,
    /// by their places in the heap, the values that were read so
    once: BitSet,
    /// one of them is being read again
    again: bool,
    /// what `turned` has made of their parts
    turned: Exact<2>,
    /// the values of lets, with their levels
    lets: Exact<1>,
    /// lists of types that were found to be of the same variables
    pub(crate) fronts: Exact<2>,
    /// of a value, first entries of a context that give all that it holds
    pub(crate) within: Exact<1>,
    /// Terms are read for a reader: closed lets keep their names, and what a let has come to, and the fields of its record, are written
    /// from it.
    shows: bool,
    parts: Map<Val, (Val, Option<Name>)>,
    /// records, each with the variable or field of one that it is by η
    wholes: Map<Val, Val>,
    spare: Vec<Exact<1>>,
    pub(crate) memos: Vec<Exact<2>>,
    stamps: u32,
    /// the stamps for `names_what_is_dead`, by the entries up to the last that is dead
    strictly: Exact<1>,
    openings: u32,
    /// the innermost call that has been put for cases, and is being read
    named: Option<Val>,
    /// how many folded calls the value in hand is an argument of
    calls: u32,
    guards: Vec<BlankId>,
    dimensions: Vec<u32>,
    /// how often a reading met what is written otherwise in another place
    local: u32,
    /// how often a blank was found at the end of a path
    ends: u32,
    /// a value, the link further in, why, and an open blank whose solution may take the offense away
    ways: Vec<(Val, u32, Why, Option<BlankId>)>,
    stack: Vec<Tm>,
    binders: Vec<Val>,
    /// of wide texts that are being read, the variables around them that do not read as themselves
    moving: Vec<BitSet>,
    /// the faces under which the text in hand stands, and the first of them that was put into a value
    faces: Vec<Face>,
    leaned: usize,
    /// those below are of a reading that waits for this one, or have been put into the value in hand
    floor: usize,
    /// solved blanks are written as blanks (share.rs); the blanks by their solutions, but for the one in hand
    pub(crate) folds: bool,
    /// so are those of `term_for`
    pub(crate) names_stay: bool,
    /// the text outlives the trial in hand, so that it takes none of the trial's blanks for a value
    pub(crate) lasts: bool,
    /// how often a finished term has met a blank that may yet be given up
    pub(crate) tried: u32,
    /// no text with a blank is taken as it stands
    afresh: bool,
    pub(crate) solutions: Exact<1>,
    pub(crate) listed: usize,
    /// the functions that this task has opened, with their bodies, by the cases that these bind
    functions: Map<Tm, Vec<(DefId, Tm)>>,
    /// whether such a function takes what some cases hold
    taken: Exact<3>,
    /// by the definitions that hold their bodies, the sealed names that were opened, and whether those take a proof
    sealed: Map<DefId, (DefId, bool)>,
    opened: Set<DefId>,
    pub(crate) but: Val,
    /// the type of the value that is read next, if that is in hand
    pub(crate) of: Val,
    pub(crate) seen: Set<Tm>,
}

/// A cofibration, or its text under `binders` from one place to another; with the mark, the dimension that is 0.
#[derive(Clone, Copy)]
enum Face {
    Known(Val),
    Text(Scope, usize, usize, Tm, bool),
}

/// The face under which child `k` stands, whether it is a dimension that is 0, and how many of the node's binders are over it.
pub fn face_over(terms: &Terms, t: Tm, k: usize) -> Option<(Tm, bool, usize)> {
    use tag::*;
    let kids = terms.children(t);
    Some(match terms.tag(t) {
        SYS if k % 2 == 1 => (kids[k - 1], false, 0),
        LAMP if k == 1 => (kids[0], false, 0),
        PI if k == 1 && terms.tag(kids[0]) == PRFTYPE => (terms.children(kids[0])[0], false, 0),
        SUBTY if k == 2 => (kids[1], false, 0),
        EXT if k >= 2 && k.is_multiple_of(2) => {
            (kids[k - 1], false, terms.kids(t).next()?.1 as usize)
        }
        HCOM | CAP if k >= 4 && k % 2 == 1 => (kids[k - 1], false, 0),
        BOX if k >= 4 && k % 3 != 1 => (kids[k - (k - 1) % 3], false, 0),
        VTY | VPROJ | VIN if matches!(k, 1 | 3) => (kids[0], true, 0),
        VIN if k == 4 => (kids[0], true, 0),
        _ => return None,
    })
}

/// Some closed node of the sort of child `k`, if that is a dimension or a cofibration.
fn atom_at(of: u8, k: usize) -> Option<Node<'static>> {
    use tag::*;
    let dimension = match of {
        COE | FCOE | TCOE | HCOM | CAP | BOX if k < 2 => true,
        VTY | VPROJ | VIN if k == 0 => true,
        EXTAPP if k > 0 => true,
        COFEQ => true,
        HCOM | CAP if k >= 4 && k.is_multiple_of(2) => false,
        BOX if k >= 4 && k % 3 == 1 => false,
        SYS if k.is_multiple_of(2) => false,
        EXT | SUBTY if k % 2 == 1 => false,
        PRFTYPE | LAMP if k == 0 => false,
        COFAND | COFOR => false,
        _ => return None,
    };
    Some(if dimension { Node::Zero } else { Node::Bot })
}

pub(crate) type Mark = ([usize; 5], [usize; 2], (usize, Val), Option<Val>);

impl Reading {
    pub(crate) fn reset(&mut self) {
        self.forget_texts();
        self.over.clear();
        self.moved.clear();
        self.offending.clear();
        self.lets.clear();
        self.fronts.clear();
        self.within.clear();
        self.parts.clear();
        self.wholes.clear();
        self.shows = false;
        self.ways.clear();
        self.guards.clear();
        (self.openings, self.leaned) = (0, usize::MAX);
        self.cut_to(Mark::default());
        self.ways.shrink_to(FEW);
        self.stack.shrink_to(FEW);
        self.binders.shrink_to(FEW);
        self.faces.shrink_to(FEW);
        self.seen.shrink_to(FEW);
        self.stamps = 0;
        self.strictly.clear();
        (self.but, self.of, self.lasts) = (Val::NONE, Val::NONE, false);
        self.solutions.clear();
        self.listed = 0;
        self.functions.clear();
        self.taken.clear();
        self.sealed.clear();
        self.opened.clear();
    }

    /// What is being read may be written otherwise in another place, or later.
    fn is_local(&mut self, is: bool) {
        self.local = self.local.wrapping_add(is.into());
    }

    fn by(&mut self, depth: u64) -> &mut Exact<3> {
        match depth >> 32 & 3 {
            2 => &mut self.renamed,
            _ => &mut self.values,
        }
    }

    pub(crate) fn forget_texts(&mut self) {
        self.values.clear();
        self.renamed.clear();
        self.anywhere.clear();
        self.once = BitSet::NONE;
        self.turned.clear();
        self.texts.clear();
        self.finished.clear();
    }

    pub(crate) fn words(&self) -> usize {
        let tables = self.values.words() + self.texts.words() + self.moved.words();
        let tables = tables + self.finished.words() + self.within.words() + self.anywhere.words();
        let tables = tables + self.turned.words() + self.once.words() + self.offending.words();
        tables + self.lets.words() + 3 * self.ways.len()
    }

    /// How many readings of values are remembered.
    pub(crate) fn readings(&self) -> usize {
        self.values.len()
    }

    pub(crate) fn mark(&self) -> Mark {
        let ways =
            usize::from(self.folds) | usize::from(self.afresh) << 1 | usize::from(self.lasts) << 2;
        let ways = ways | usize::from(self.names_stay) << 3 | usize::from(self.again) << 4;
        let ways = ways | (self.calls as usize) << 5;
        let lists = [
            self.stack.len(),
            self.binders.len(),
            self.faces.len(),
            self.over.len(),
            self.moving.len(),
        ];
        let rest = (self.leaned, self.but);
        (lists, [self.floor, ways], rest, self.named)
    }

    /// After an unwinding.
    pub(crate) fn stopped(&mut self, at: Mark) {
        self.cut_to(at);
        (self.leaned, self.but) = at.2;
    }

    #[cold]
    fn cut_moving_to(&mut self, len: usize) {
        self.moving.truncate(len);
    }

    #[inline]
    pub(crate) fn cut_to(&mut self, (lists, [floor, ways], _, named): Mark) {
        let [stack, binders, faces, over, moving] = lists;
        self.over.truncate(over);
        if self.moving.len() > moving {
            self.cut_moving_to(moving);
        }
        self.floor = floor;
        (self.folds, self.afresh, self.lasts) = (ways & 1 == 1, ways & 2 == 2, ways & 4 == 4);
        (self.names_stay, self.again) = (ways & 8 == 8, ways & 16 == 16);
        (self.of, self.named, self.calls) = (Val::NONE, named, (ways >> 5) as u32);
        self.stack.truncate(stack);
        self.binders.truncate(binders);
        self.faces.truncate(faces);
    }
}

/// In a key: no eliminator is written as a call; matches are left as they stand.
const LETTER: u64 = 3 << 37;
/// The work that it may take to see that a function takes some values.
const TYPES: u64 = 1 << 12;
const FAILED: u64 = 1 << 32;
/// In what is kept: it may be written otherwise at another depth.
const LOCAL: u64 = 1 << 63;
/// From this weight on a text's reading is remembered.
const SHARED: u8 = if crate::share::ALWAYS { 3 } else { 40 };
/// Lets are put in around so many others at most: each moves all that stands in it.
const NESTED_LETS: u64 = 16;
/// No term that is written by levels is so deep.
const BOUND: u32 = 1 << 20;

/// Of the variables around a text, those that read as themselves.
#[derive(Clone, Copy)]
enum Same {
    /// a context's own text is read there
    All,
    But(u64),
    /// but those at this place of `Reading::moving`
    ButMany(usize),
    None,
}

impl<'h> Machine<'h> {
    /// A number for a new renaming; also after a change to one.
    pub fn stamp(&mut self) -> u32 {
        self.reading.stamps += 1;
        self.reading.stamps
    }

    /// Between readings: what was found under earlier renamings need not be kept.
    pub fn forget_renamings(&mut self) {
        if self.reading.renamed.len() + self.reading.offending.len() > 1 << 15 {
            self.reading.renamed.clear();
            self.reading.offending.clear();
        }
    }

    /// How many more calls readings may open.
    pub fn openings(&mut self) -> &mut u32 {
        &mut self.reading.openings
    }

    pub fn dimensions_met(&mut self) -> Vec<u32> {
        std::mem::take(&mut self.reading.dimensions)
    }

    pub fn ends_read(&self) -> u32 {
        self.reading.ends
    }

    /// The guards that readings have gone past since the last call.
    pub fn guards_met(&mut self) -> Vec<BlankId> {
        std::mem::take(&mut self.reading.guards)
    }

    /// The values that the reading went through, the outermost first: neutrals, calls, blanks, cofibrations, forms of the
    /// cube, and `STAR` for a face; the last is what offends.
    pub fn path(&self, stop: Stop) -> impl Iterator<Item = Val> {
        let next = |&at: &u32| Some(self.reading.ways[at as usize].1).filter(|&at| at != u32::MAX);
        std::iter::successors(Some(stop.way), next).map(|at| self.reading.ways[at as usize].0)
    }

    /// The innermost open blank on the way in whose environment the offense lies, or on which a value there is stuck.
    pub fn flexible(&self, stop: Stop) -> Option<BlankId> {
        self.reading.ways[stop.way as usize].3
    }

    fn stop(&mut self, why: Why, what: Val, blank: Option<BlankId>) -> Stop {
        self.reading.is_local(why != Why::Untyped);
        self.reading.ways.push((what, u32::MAX, why, blank));
        let way = self.reading.ways.len() as u32 - 1;
        Stop { why, way }
    }

    fn through(&mut self, v: Val, stop: Stop, blank: Option<BlankId>) -> Stop {
        let blank = self.flexible(stop).or(blank);
        self.reading.ways.push((v, stop.way, stop.why, blank));
        let way = self.reading.ways.len() as u32 - 1;
        Stop { way, ..stop }
    }

    pub(crate) fn is_let(&mut self, v: Val, level: u32) {
        let mut of = v;
        while of.tag() == Tag::Ne && self.kind(of) == Kind::Proj {
            of = self.part(of, 0);
        }
        if v.tag() >= Tag::Lit && of.tag() != Tag::Var {
            self.reading.lets.put([v.0], u64::from(level) + 1);
        }
    }

    /// From now on terms are read for a person (`Reading::shows`).
    pub fn read_to_show(&mut self) {
        self.reading.values.clear();
        self.reading.texts.clear();
        self.reading.shows = true;
    }

    /// The record, which may keep its type, is `whole` by η, and is read so from now on.
    pub fn is_shown_as(&mut self, record: Val, whole: Val) {
        let fields = self.force(record);
        self.reading.wholes.insert(fields, whole);
        self.reading.anywhere.clear();
        if self.keeps_its_type(record) {
            self.set_cell(record, whole);
        }
    }

    pub fn shown_for(&self, record: Val) -> Option<Val> {
        self.reading.wholes.get(&record).copied()
    }

    /// The parts of a let's value, as far as it is computed.
    pub fn list_parts(&mut self, whole: Val) {
        let mut todo = vec![(whole, 0)];
        while let Some((of, deep)) = todo.pop() {
            let mut v = of;
            while v.tag() == Tag::Cell && self.cell(v) != Val::NONE {
                v = self.cell(v);
                if v.tag() > Tag::Rec && v.tag() != Tag::Var && !self.is_an_atom(v) {
                    self.reading.parts.entry(v).or_insert((of, None));
                }
            }
            if let (View::Rec(labels, all), ..3) = (self.view(v), deep) {
                for (&label, x) in self.terms.labels(labels).iter().zip(all.iter()) {
                    if x.tag() > Tag::Lit && x.tag() != Tag::Var && !self.is_an_atom(x) {
                        self.reading.parts.entry(x).or_insert((of, Some(label)));
                        todo.push((x, deep + 1));
                    }
                }
            }
        }
    }

    fn as_a_part(&mut self, r: &Ren, v: Val, d: u32) -> Option<Tm> {
        self.meter.probe();
        let (whole, label) = *self.reading.parts.get(&v)?;
        let of = match self.as_variable(r, whole) {
            Some(level) => self.out().var(r.depth(d) - 1 - level),
            None => self.as_a_part(r, whole, d)?,
        };
        Some(label.map_or(of, |it| self.out().mk(Node::Proj(of, it))))
    }

    /// A let whose value was the blank `head` has the value `v` now.
    pub(crate) fn let_is_solved(&mut self, head: Val, v: Val) {
        if let n @ 1.. = self.reading.lets.get([head.0])
            && self.tells_its_type(v)
        {
            self.is_let(v, n as u32 - 1);
        }
    }

    /// The reading of a value of this context.
    pub fn quote(&mut self, cx: Cx, v: Val) -> Tm {
        self.quote_at(cx, v, Val::NONE)
    }

    /// The same where the type is in hand, which a few values need.
    pub fn quote_at(&mut self, cx: Cx, v: Val, ty: Val) -> Tm {
        // (a solution's term may name any let of its context)
        if cx.lets != cx.all_lets() {
            let t = (self.read_at(&Ren::own(cx), v, ty, cx.depth))
                .unwrap_or_else(|stop| self.has_no_term(stop));
            self.audit_reading("a quotation", &Ren::own(cx), t, [v, ty]);
            return self.as_computed(t);
        }
        let t = self.folded_reading(&Ren::own(cx), v, ty);
        let t = self.as_computed(t);
        if self.reading.folds {
            t
        } else {
            self.zonk(cx, t)
        }
    }

    #[cold]
    fn has_no_term(&self, stop: Stop) -> ! {
        let way = Vec::from_iter(self.path(stop).map(|v| self.kind_of(v).ok_or(v.as_imm())));
        panic!(
            "a value has no term in its own context: {:?}, by {way:?}",
            stop.why
        )
    }

    /// The same where large solutions are left as their blanks.
    pub(crate) fn folded_reading(&mut self, r: &Ren, v: Val, ty: Val) -> Tm {
        let before = self.reading.mark();
        (self.reading.folds, self.reading.floor, self.reading.calls) = (true, before.0[2], 0);
        self.reading.of = if v.tag() == Tag::Con { ty } else { Val::NONE };
        let read = self.read_at(r, v, ty, r.src);
        self.reading.cut_to(before);
        let t = read.unwrap_or_else(|stop| self.has_no_term(stop));
        self.audit_reading("a folded reading", r, t, [v, ty]);
        if self.terms.hole(t) && r.stamp == 0 && !r.bare {
            self.hold(Holds::Read(r.home, t, [v, ty]));
        }
        t
    }

    /// A term of this context with no let named, and what takes a solved blank apart computed.
    pub(crate) fn read_afresh(&mut self, cx: Cx, t: Tm, ty: Val) -> Tm {
        let (v, afresh) = (
            self.later_in(cx.env, t),
            std::mem::replace(&mut self.reading.afresh, true),
        );
        let new = self.folded_reading(&Ren::bare(cx), v, ty);
        self.reading.afresh = afresh;
        new
    }

    /// A term of this context with all that has been solved put in.
    pub fn zonk(&mut self, cx: Cx, t: Tm) -> Tm {
        assert!(
            self.terms.fits(t, cx.depth),
            "a term names a variable that its context lacks"
        );
        if !self.terms.hole(t) {
            return t;
        }
        let folds = std::mem::replace(&mut self.reading.folds, false);
        let first = !std::mem::replace(&mut self.audit.finishing, true);
        let new = self.fill_in(&Ren::own(cx), t, 0, false);
        (self.reading.folds, self.audit.finishing) = (folds, !first);
        let both = |m: &mut Self| {
            let cx = m.revived(cx);
            [new, t].map(|t| m.later_in(cx.env, t))
        };
        self.audit("a finished term", cx.depth, Val::NONE, both, &[new, t]);
        if first {
            self.hold(Holds::Finished(cx, new, t));
        }
        new
    }

    /// The same, but for what `term_for` has named.
    pub fn zonk_but_names(&mut self, cx: Cx, t: Tm) -> Tm {
        let outer = std::mem::replace(&mut self.reading.names_stay, true);
        let new = self.zonk(cx, t);
        self.reading.names_stay = outer;
        new
    }

    /// The blank whose solution the value is, if it was made in this context.
    fn as_solution(&mut self, r: &Ren, v: Val, of: Val, d: u32) -> Option<Tm> {
        let id = self.solved_by(v)?;
        (!self.reading.lasts || self.is_frozen(id) || self.row(id).of_a_let).then_some(())?;
        let typed = self.tells_its_type(v)
            || self.shows_its_type(v)
            || of != Val::NONE && self.force(of) == self.force(self.row(id).ty);
        // (a text that is read again names no blank that it did not: that one may name it)
        (typed && v != self.reading.but && !self.row(id).busy && !self.reading.afresh)
            .then(|| self.by_its_term(r, id, d))?
    }

    pub(crate) fn is_a_let(&self, v: Val) -> bool {
        self.reading.lets.get([v.0]) != 0
    }

    /// The value of the let that has come to what is stuck, which is read as its name.
    pub fn as_its_let(&mut self, cx: Cx, v: Val) -> Val {
        let lets = (v.tag() == Tag::Ne && cx.lets != Val::NONE).then(|| self.count(cx.lets));
        self.meter.walk(lets.unwrap_or(0).into());
        let came = |&it: &Val| it.tag() == Tag::Cell && self.cell(it) == v && self.is_a_let(it);
        let all = (0..lets.unwrap_or(0))
            .rev()
            .map(|l| self.at_level(cx.env, l));
        all.into_iter().find(came).unwrap_or(v)
    }

    /// A solution with this text is written by its blank as long as that may be.
    pub(crate) fn is_large(&self, t: Tm) -> bool {
        self.terms.hole(t) || self.is_heavy(t)
    }

    pub fn is_heavy(&self, t: Tm) -> bool {
        self.terms.weight(t) > SHARED
    }

    /// Of a function that keeps its type, at arguments: the two.
    pub(crate) fn as_applied(&self, v: Val) -> Option<(Val, Run<'h>)> {
        (v.tag() == Tag::Cell && self.kind(v) == Kind::Put && self.aux(v) == 0).then_some(())?;
        Some((self.part(v, 0), self.parts(v).from(1))).filter(|it| self.keeps_its_type(it.0))
    }

    /// Notes the cases that the body of a function binds under its parameters.
    pub(crate) fn may_recur(&mut self, d: DefId, body: Tm) {
        if body != Tm(0)
            && let Some((holder, star)) = crate::shape::referent(self.terms, body)
            && self.is_sealed(d)
            && let Some((holder, ls)) = self.terms.def(holder)
            && self.are_themselves(ls)
        {
            self.reading.sealed.insert(holder, (d, star));
        }
        if body != Tm(0)
            && let Node::Let(_, cases, _) = self.node(self.terms.lams(body).1)
            && self.terms.cases(cases).is_some()
        {
            let mut alike = self.reading.functions.remove(&cases).unwrap_or_default();
            if alike.iter().all(|it| it.0 != d) {
                alike.push((d, body));
                alike.sort_by_key(|it| self.rank(it.0));
            }
            self.reading.functions.insert(cases, alike);
        }
    }

    /// Its cases are not written as its call.
    pub fn stays_open(&mut self, d: DefId) {
        self.reading.opened.insert(d);
    }

    /// The function takes these arguments, as far as they tell their types, and its faces hold; with `all`, each has to tell.
    fn takes_these(&mut self, d: DefId, lv: Lenv, args: &[Val], all: bool, depth: u32) -> bool {
        let mut ty = self.def_type(d, lv);
        args.iter().all(|&x| {
            let (pi, v) = (self.force(ty), self.open(x));
            let dom = self.pi_dom(pi);
            let its = v.neutral().then(|| self.type_of(v).some()).flatten();
            let takes = match (self.view(dom), its) {
                (View::ProofSort(face), _) => face == Val::TOP,
                (_, Some(its)) => self.conv_ty(depth as usize, its, dom),
                _ => !all || x == Val::STAR,
            };
            if takes {
                ty = self.pi_cod(pi, x);
            }
            takes
        })
    }

    /// An eliminator at the cases of a function, as the call of that function: of those that are written alike, the earliest
    /// that takes what the cases hold.
    fn as_its_call(&mut self, r: &Ren, v: Val, depth: u32) -> Option<Val> {
        r.calls.then_some(())?;
        let on = if self.kind(v) == Kind::App {
            self.open(self.part(v, 0))
        } else {
            v
        };
        let View::Elim(sort, _, cases, _) = self.view(on) else {
            return None;
        };
        let text = (self.kind(cases) == Kind::Cases).then(|| self.text_in(cases))?;
        // (the hypothesis for a field of another sort has the same cases)
        (self.terms.cases(text)?.0 == sort).then_some(())?;
        self.reading.is_local(true);
        let alike = self.reading.functions.get(&text)?.clone();
        let first = self.type_text(alike[0].0);
        let all = alike.iter().any(|it| self.type_text(it.0) != first);
        // (levels that stand for themselves do not tell how many they are)
        let given = match Lenv::of(self.part(cases, 0)).levels() {
            own if self.are_themselves(own) => alike.iter().map(|it| self.levels_of(it.0)).min()?,
            some => self.terms.levels(some).len() as u32,
        };
        (alike.into_iter()).find_map(|it| {
            (self.levels_of(it.0) == given).then_some(())?;
            self.as_a_call_of(r, v, it, (all, depth))
        })
    }

    fn as_a_call_of(
        &mut self,
        r: &Ren,
        v: Val,
        (d, body): (DefId, Tm),
        (told, depth): (bool, u32),
    ) -> Option<Val> {
        let (elim, rest) = match self.view(v) {
            View::App(f, args) => (self.open(f), args),
            _ => (v, Run::EMPTY),
        };
        let View::Elim(_, on, cases, indices) = self.view(elim) else {
            return None;
        };
        let (text, terms) = (self.text_in(cases), self.terms);
        (!self.reading.opened.contains(&d)).then_some(())?;
        let (params, inner) = terms.lams(body);
        let Node::Let(_, _, inner) = terms.node(inner) else {
            unreachable!()
        };
        let (columns, inner) = terms.lams(inner);
        let (f, places) = terms.app(inner)?;
        (terms.var(f) == Some(columns)).then_some(())?;
        let mut all = Vec::from_iter((0..params).rev().map(|x| self.held_at(cases, x)));
        if let Node::Lam(Binder::Proof(_), _) = terms.node(body) {
            all[0] = Val::STAR;
        }
        all.resize((params + columns) as usize, Val::NONE);
        let mut given = indices.iter().chain([on]).chain(rest.iter());
        for (k, &place) in places.iter().enumerate() {
            let x = terms.var(place).filter(|&x| x < columns)?;
            match given.next() {
                Some(v) => all[(params + columns - 1 - x) as usize] = v,
                None => (x as usize == places.len() - 1 - k && all.pop() == Some(Val::NONE))
                    .then_some(())?,
            }
        }
        (!all.contains(&Val::NONE)).then_some(())?;
        let (mut lv, levels) = (Lenv::of(self.part(cases, 0)), self.levels_of(d));
        if levels > 0 && self.are_themselves(lv.levels()) {
            (terms.flags(text) & LEVEL != 0).then_some(())?;
            lv = Lenv::new(self.out().identity(levels), lv.held());
        }
        // (the symbols that hold where the text will stand; what is closed is read once for all places)
        let held = match r.occurs {
            _ if v.flags() & (OPEN | META) == 0 => crate::held::Held::NONE,
            Some(id) => self.row(id).cx.held(),
            None => r.home.held(),
        };
        let there = Lenv::new(lv.levels(), held);
        let takes = |m: &mut Self| m.takes_these(d, there, &all[..params as usize], told, depth);
        let key = [
            cases.0,
            there.word().0,
            u64::from(d.0) << 1 | u64::from(told),
        ];
        let now = (1 + u64::from(cases.meta()) * u64::from(self.blanks.moves)) << 1;
        if self.reading.taken.get(key) & !1 != now {
            let found = self.within(TYPES, takes) == Some(true);
            self.reading.taken.put(key, now | u64::from(found));
        }
        (self.reading.taken.get(key) & 1 == 1).then_some(())?;
        all.extend(given);
        let Some(&(name, star)) = self.reading.sealed.get(&d) else {
            return (self.may_be_named(d)).then(|| self.call_value(d, lv, &all));
        };
        // (a sealed name says the same only where the blank sees through it)
        let face = self.face_of(name);
        let seen = r.occurs.is_some() && self.includes(held, face);
        (seen && self.may_be_named(name)).then_some(())?;
        Some(self.call_value(name, there, &all[star.into()..]))
    }

    /// It is the value of the `n`th entry of a context.
    pub(crate) fn is_the_let(&self, v: Val, n: u32) -> bool {
        self.reading.lets.get([v.0]) == n.into()
    }

    /// A term of this context with the values of the lets that it names.
    pub fn without_lets(&mut self, cx: Cx, t: Tm) -> Tm {
        let mut written = match self.terms.rooted(t) {
            true => self.written(t, false),
            false => self.free(t, false),
        };
        let is_let = |m: &Self, l| m.entry_at(cx, l) == Entry::Let;
        if !written.any(|x| is_let(self, cx.depth - 1 - x)) {
            // (a blank may share a let for a variable of its own)
            let shares = cx.lets != Val::NONE && self.terms.rooted(t);
            let named = shares.then(|| self.levels_named(t, cx.depth, true));
            if !named.into_iter().flatten().any(|l| is_let(self, l)) {
                return t;
            }
        }
        let r = Ren::bare(cx);
        let (before, of) = (self.reading.mark(), self.reading.of);
        (self.reading.folds, self.reading.floor, self.reading.calls) = (true, before.0[2], 0);
        let read = self.read_text(&r, cx.env, t, cx.depth);
        self.reading.cut_to(before);
        self.reading.of = of;
        let new = read.unwrap_or_else(|stop| self.has_no_term(stop));
        let both = |m: &mut Self| [new, t].map(|t| m.later_in(cx.env, t));
        self.audit(
            "a term without its lets",
            cx.depth,
            Val::NONE,
            both,
            &[new, t],
        );
        new
    }

    /// Of a solution: it names neither the blank that is solved nor a guard.
    pub fn is_clear(&mut self, r: &Ren, v: Val) -> bool {
        r.occurs
            .is_none_or(|it| self.in_no_solution(it) || !self.names_open(Some((it, r.stamp)), v))
    }

    fn node_is_clear(&mut self, r: &Ren, id: BlankId) -> bool {
        r.occurs.is_none_or(|it| {
            self.in_no_solution(it) || !self.solution_names_open(Some((it, r.stamp)), id)
        })
    }

    /// The same of a value that is no solution yet: it may hold the blank where its texts do not look.
    pub fn may_be_kept(&mut self, r: &Ren, v: Val) -> bool {
        self.names_open(None, v);
        self.is_clear(r, v)
    }

    /// Where blanks are written for their solutions: the values, with the types of those that do not tell them.
    fn read_typed(
        &mut self,
        r: &Ren,
        run: Run<'h>,
        d: u32,
        ty: &dyn Fn(&mut Self, usize) -> Val,
    ) -> Result<usize, Stop> {
        let base = self.reading.stack.len();
        for (k, x) in run.iter().enumerate() {
            let opened = self.open(x);
            let untold = opened.tag() == Tag::Con && !self.shows_its_type(opened);
            let of = if untold { ty(self, k) } else { Val::NONE };
            self.reading.of = of;
            let read = self.read_back(r, if of == Val::NONE { x } else { opened }, d);
            self.reading.of = Val::NONE;
            let t = read.inspect_err(|_| self.reading.stack.truncate(base))?;
            self.reading.stack.push(t);
        }
        Ok(base)
    }

    /// A solution by its term, or by its blank if it is large, where the blank's context is a part of the one that is read from.
    fn by_its_term(&mut self, r: &Ren, id: BlankId, d: u32) -> Option<Tm> {
        let home = self.row(id).cx;
        let folds = r.occurs.is_some() || self.reading.folds && r.stamp == 0;
        (folds && self.is_read_at_home(r, home)).then_some(())?;
        (self.solution(id).is_some() && self.node_is_clear(r, id)).then_some(())?;
        let (t, skip) = (self.bare(id).text(), r.depth(d) - home.depth);
        if !self.is_large(t) {
            return Some(self.shift(t, skip));
        }
        Some(self.node_at(id, home.depth, r.depth(d), &[]))
    }

    fn is_read_at_home(&self, r: &Ren, home: Cx) -> bool {
        home.depth <= r.prefix
            && self.cut(r.env, home.depth) == home.env.list
            && home.held() == r.home.held()
    }

    /// The levels of an open blank's context whose entries in its value `v` have no reading.
    pub fn unread(&mut self, r: &Ren, v: Val) -> Vec<u32> {
        let d = r.src + (1 << 20);
        let at = self.place_of(v).list;
        let from = self.count(self.common(self.cut(r.env, r.prefix), at));
        let all = self.placed(BlankId(self.aux(v)), at, from).into_iter();
        let unread = |&(_, x): &(u32, Val)| x != Val::DEAD && self.read_back(r, x, d).is_err();
        all.filter(unread).map(|it| it.0).collect()
    }

    #[inline]
    pub fn read(&mut self, r: &Ren, v: Val) -> Read {
        let t = self.read_back(r, v, r.src)?;
        self.audit_reading("a reading", r, t, [v, Val::NONE]);
        Ok(t)
    }

    /// It holds a variable that is not the context's. A yes may say too much.
    pub(crate) fn strays(&mut self, cx: Cx, v: Val) -> bool {
        (self.front_for(&Ren::own(cx), v, cx.depth, &mut Map::default())).is_none()
    }

    /// How many of the context's first entries give all that it holds. A solution holds only what its place gives, so none is gone
    /// into, and the answer holds wherever these entries are the first.
    fn front_for(
        &mut self,
        r: &Ren,
        v: Val,
        d: u32,
        lined: &mut Map<(Val, u32), u32>,
    ) -> Option<u32> {
        self.meter.probe();
        if v.flags() & (OPEN | ATOMS) == 0 {
            return Some(0);
        }
        if let View::Var(l) | View::Dim(l) | View::CofVar(l) = self.view(v) {
            // (a variable of a number that no context has is taken for no other)
            let apart = v.tag() == Tag::Var && l >= 1 << 20;
            let own = apart || self.goes_to(r, v, l, d).is_some();
            return own.then_some(if l < r.src { l + 1 } else { 0 });
        }
        if v.tag() <= Tag::Lit {
            return Some(0);
        }
        let known = self.reading.within.get([v.0]);
        let first = Val(known & !1);
        if known != 0 && self.cut(r.env, self.count(first)) == first {
            return Some(self.count(first));
        }
        if d > r.src
            && let Some(&known) = lined.get(&(v, d))
        {
            return Some(known);
        }
        self.deeper();
        let from = |m: &Self, list| m.count(m.common(r.env, list));
        let (mut front, mut under) = (0, d);
        let all = match self.kind(v) {
            Kind::Blank => {
                let (id, list) = (BlankId(self.aux(v)), self.part(v, 0));
                let list = self.cut(list, self.row(id).cx.depth);
                front = from(self, list);
                let mut all = self.placed(id, list, front);
                if !all.is_empty() && self.solution(id).is_some() {
                    let named = self.may_name(id);
                    all.retain(|it| named(it.0));
                }
                Vec::from_iter(all.into_iter().map(|it| it.1))
            }
            Kind::Link => {
                front = from(self, v);
                self.entries_from(v, front)
            }
            Kind::Moved => vec![self.open(v)],
            Kind::DimClo => {
                under += 1;
                vec![self.inst_dim_clo(v, Val::dim(d))]
            }
            _ => Vec::from_iter(self.parts(v).iter()),
        };
        for x in all {
            front = front.max(self.front_for(r, x, under, lined)?);
        }
        // (under a line it may hold the line's dimension)
        if d == r.src || v.flags() & ATOMS == 0 {
            let list = self.cut(r.env, front);
            self.reading.within.put([v.0], list.0 | 1);
        } else {
            lined.insert((v, d), front);
        }
        Some(front)
    }

    /// As it stands, it names a variable that the renaming does not take, the blank that is solved, or a guard that bars the way.
    /// No call is computed and nothing is written. A yes may say too much.
    pub fn offends(&mut self, r: &Ren, v: Val, d: u32) -> bool {
        self.meter.probe();
        if v.flags() & (OPEN | ATOMS | META) == 0 || self.as_variable(r, v).is_some() {
            return false;
        }
        if let View::Var(l) | View::Dim(l) | View::CofVar(l) = self.view(v) {
            return self.goes_to(r, v, l, d).is_none();
        }
        if v.tag() <= Tag::Lit {
            return false;
        }
        assert!(r.stamp != 0);
        self.offends_once([v.0, r.stamp.into()], v.meta(), |m| {
            if let Some((id, at)) = m.away(v) {
                let t = m.bare(id).text();
                return m.through_solution((2, id), false, |m| m.text_offends(r, at, 0, t, d));
            }
            // (a solution names what its blank's context holds: a chain of them is not walked at each link)
            let solved = match m.view(v) {
                View::Blank(id, at) if m.row(id).cx.env == at => Some(id),
                _ => m.solved_by(v),
            };
            if let Some((home, it)) = solved.and_then(|id| Some((m.row(id).cx, m.solution(id)?)))
                && home.depth <= r.prefix
                && m.cut(r.env, home.depth) == home.env.list
                && r.occurs.is_some()
                && m.is_clear(r, it)
            {
                return false;
            }
            let (now, kind, parts) = (m.peek(v), m.kind(v), m.parts(v));
            match kind {
                Kind::Blank if now != v => {
                    m.through_solution((2, BlankId(m.aux(v))), false, |m| m.offends(r, now, d))
                }
                _ if now != v => m.offends(r, now, d),
                Kind::Blank => {
                    let (id, from) = (
                        BlankId(m.aux(v)),
                        m.common(m.cut(r.env, r.prefix), parts.get(0)),
                    );
                    m.bars(r, id)
                        || m.lacks_all_from(r, v).is_some()
                        || (m.placed(id, parts.get(0), m.count(from)).iter())
                            .any(|x| m.offends(r, x.1, d))
                }
                Kind::Link => {
                    let from = m.count(m.common(m.cut(r.env, r.prefix), v));
                    let all = m.entries_from(v, from);
                    // (the value of a solution may hold the list in which the blank is the value of a let)
                    all.into_iter().any(|x| match m.view(x) {
                        View::Blank(id, at) if m.solution(id).is_some() => {
                            let (t, list) = (m.bare(id).text(), m.cut(at.list, m.row(id).cx.depth));
                            m.text_offends(r, Scope { list, ..at }, 0, t, d)
                        }
                        _ => m.offends(r, x, d),
                    })
                }
                Kind::Moved => {
                    let now = m.open(v);
                    m.offends(r, now, d)
                }
                Kind::DimClo => {
                    let body = m.inst_dim_clo(v, Val::dim(d));
                    m.offends(r, body, d + 1)
                }
                Kind::Put if m.aux(v) == crate::scope::TYPED => {
                    let [it, ty] = [0, 1].map(|k| parts.get(k));
                    let written = matches!(m.kind_of(it), Some(Kind::VIn | Kind::Box));
                    let bare = written && m.part(it, 3) == Val::NONE;
                    m.offends(r, it, d) || bare && m.offends(r, ty, d)
                }
                _ => {
                    m.is_closure(v) && m.is_barred(r, m.text_in(v))
                        || parts.iter().any(|x| m.offends(r, x, d))
                }
            }
        })
    }

    fn offends_once(
        &mut self,
        key: [u64; 2],
        open: bool,
        f: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        let now = if open { self.blanks.moves + 1 } else { 0 };
        let now = u64::from(now) << 2 | 2;
        match self.reading.offending.get(key) {
            known if known & !1 == now => known & 1 == 1,
            _ => {
                self.deeper();
                let (it, whole) = self.all_the_way(f);
                if it || whole {
                    self.reading.offending.put(key, now | u64::from(it));
                }
                it
            }
        }
    }

    fn bars(&self, r: &Ren, id: BlankId) -> bool {
        Some(id) == r.occurs
            || self.row(id).guard
                && r.occurs.is_some()
                && r.bars.as_ref().is_none_or(|bars| bars.contains(&id))
    }

    /// Such a blank stands in the text.
    fn is_barred(&mut self, r: &Ren, t: Tm) -> bool {
        self.meter.probe();
        self.terms.hole(t)
            && self.offends_once([u64::from(t.0) << 1 | 1, r.stamp.into()], true, |m| {
                let own = match m.node(t) {
                    Node::Blank(id) if m.solution(id).is_none() => m.bars(r, id),
                    Node::Blank(id) => {
                        let t = m.bare(id).text();
                        m.through_solution((2, id), false, |m| m.is_barred(r, t))
                    }
                    Node::Moved(inner, _) => m.is_barred(r, inner),
                    _ => false,
                };
                own || (m.terms.children(t).iter()).any(|&c| m.is_barred(r, c))
            })
    }

    /// The same as `offends` of a text under `k` variables beyond those of `at`.
    fn text_offends(&mut self, r: &Ren, at: Scope, k: u32, t: Tm, d: u32) -> bool {
        self.meter.probe();
        if self.is_barred(r, t) {
            return true;
        }
        if self.terms.rooted(t) {
            return self.offends(r, at.list, d);
        }
        // (by its parts, since they are asked next)
        if self.terms.flags(t) & crate::term::FUZZY != 0 {
            let it = self.mk_tuple([at.list, Val::nat(t.0.into()), Val::nat(k.into())]);
            return self.offends_once([it.0, r.stamp.into()], it.meta(), |m| {
                (m.terms.kids(t)).any(|(part, more)| m.text_offends(r, at, k + more, part, d))
            });
        }
        let mut outer = self.free(t, false).filter_map(|x| x.checked_sub(k));
        outer.any(|x| self.offends(r, self.at_index(at, x), d))
    }

    /// The kernel infers its type.
    pub fn infers(&self, mut t: Tm) -> bool {
        loop {
            t = match self.node(t) {
                Node::Let(_, _, body) | Node::Both(body, _) | Node::Moved(body, _) => body,
                Node::Lam(..) | Node::Con(..) | Node::Rec(..) | Node::ExtLam(_) => return false,
                Node::InS(_) | Node::Sys(_) | Node::VIn(_) | Node::Box(..) => return false,
                _ => return true,
            }
        }
    }

    /// The head of a reference or a declared constant at arguments.
    pub fn constant_node(&mut self, v: Val) -> Tm {
        let (id, ls, sort) = (self.aux(v), self.levels_at(v), |m: &Self| {
            (m.part(v, 1).0 >> 1) as u32
        });
        match self.kind(v) {
            Kind::Data | Kind::DataPart => self.reference(Node::Data(DataId(id), sort(self), ls)),
            Kind::ElimPart => self.elim_node(DataId(id), sort(self), ls),
            Kind::Record | Kind::RecordPart => self.reference(Node::Record(RecId(id), ls)),
            Kind::PathCon | Kind::PathConPart => self.reference(Node::PathCon(ConId(id), ls)),
            Kind::Rigid | Kind::Call | Kind::Op => self.reference(Node::Def(DefId(id), ls)),
            _ => unreachable!("a value of another kind"),
        }
    }

    fn universe_node(&mut self, l: Level) -> Tm {
        let l = self.solved_level(l);
        self.out().mk(Node::Type(l))
    }

    /// The values, read onto the stack.
    fn read_run(&mut self, r: &Ren, run: Run<'h>, d: u32) -> Result<usize, Stop> {
        let base = self.reading.stack.len();
        for x in run.iter() {
            match self.read_back(r, x, d) {
                Ok(t) => self.reading.stack.push(t),
                Err(stop) => {
                    self.reading.stack.truncate(base);
                    return Err(stop);
                }
            }
        }
        Ok(base)
    }

    /// The same former over what `f` makes of each child and the number of variables that it stands under.
    pub(crate) fn over_kids(
        &mut self,
        t: Tm,
        mut f: impl FnMut(&mut Self, Tm, u32) -> Option<Tm>,
    ) -> Option<Tm> {
        let from = self.reading.stack.len();
        for (c, more) in self.terms.kids(t) {
            let Some(c) = f(self, c, more) else {
                self.reading.stack.truncate(from);
                return None;
            };
            self.reading.stack.push(c);
        }
        Some(self.of_stack(from, |out, kids| out.remake(t, kids)))
    }

    fn of_stack(&mut self, base: usize, make: impl FnOnce(&mut Builder, &[Tm]) -> Tm) -> Tm {
        let t = make(
            &mut self.terms.build(&mut self.pen),
            &self.reading.stack[base..],
        );
        self.reading.stack.truncate(base);
        t
    }

    pub(crate) fn lasting_over(&mut self, t: Tm, mut f: impl FnMut(&mut Self, Tm) -> Tm) -> Tm {
        let from = self.reading.stack.len();
        for &c in self.terms.children(t) {
            let c = f(self, c);
            self.reading.stack.push(c);
        }
        let new = (self.terms.build(&mut self.lasting)).remake(t, &self.reading.stack[from..]);
        self.reading.stack.truncate(from);
        new
    }

    fn read_applied(&mut self, r: &Ren, head: Tm, args: Run<'h>, d: u32) -> Read {
        let base = self.read_run(r, args, d)?;
        Ok(self.of_stack(base, |out, args| out.app(head, args)))
    }

    /// The arguments of `v`, an application or a constant at arguments, after its head.
    fn read_call(&mut self, r: &Ren, v: Val, head: Tm, args: Run<'h>, d: u32) -> Read {
        let at = |m: &mut Self, k| {
            let ty = m.function(v).0;
            m.along(ty, args.to(k), true)
        };
        let much = self.reading.folds && self.reading.readings() >= crate::share::MUCH;
        let read = match much {
            true => (self.read_typed(r, args, d, &at))
                .map(|base| self.of_stack(base, |out, args| out.app(head, args))),
            false => self.read_applied(r, head, args, d),
        };
        match read {
            Err(stop) if stop.why == Why::Untyped || r.elements => {
                let args = self.read_each(r, args, d, &at)?;
                Ok(self.out().app(head, &args))
            }
            read => read,
        }
    }

    fn read_each(
        &mut self,
        r: &Ren,
        all: Run<'h>,
        d: u32,
        ty: &dyn Fn(&mut Self, usize) -> Val,
    ) -> Result<Vec<Tm>, Stop> {
        let one = |(k, x)| match self.read_back(r, x, d) {
            Err(stop) if stop.why == Why::Untyped => {
                let ty = ty(self, k);
                self.read_at(r, x, ty, d)
            }
            Err(stop) if r.elements => {
                let ty = ty(self, k);
                self.element_for(r, x, ty, d).ok_or(stop)
            }
            read => read,
        };
        all.iter().enumerate().map(one).collect()
    }

    /// The value as a term, by its type where it has no reading without.
    pub fn read_at(&mut self, r: &Ren, v: Val, ty: Val, d: u32) -> Read {
        self.meter.probe();
        // (what a vin or a box carries may name more than its type does)
        let carries = matches!(self.kind_of(v), Some(Kind::VIn | Kind::Box));
        let stop = match self.read_back(r, v, d) {
            Err(stop) if stop.why == Why::Untyped || carries && ty != Val::NONE => stop,
            read => return read,
        };
        self.deeper();
        let (v, ty) = (self.to_call(v), self.force(ty));
        let entry = |which, all: Run<'h>| {
            move |m: &mut Self, k| m.entry_type(ty, which, k, |_, j| all.get(j))
        };
        let node = match (self.view(v), self.view(ty)) {
            _ if v.waits() => {
                let next = self.step(v);
                return self.read_at(r, next, ty, d);
            }
            (_, View::Pi(..)) if !v.neutral() => {
                let dom = self.pi_dom(ty);
                if let View::ProofSort(face) = self.view(dom) {
                    let (written, mut rows) = (self.read_back(r, face, d)?, Vec::new());
                    for s in self.clauses(face) {
                        let [v, ty] = [v, ty].map(|it| self.subst(it, s));
                        let (at, cod) = (self.app(v, Val::STAR), self.pi_cod(ty, Val::STAR));
                        let clause = self.clause(s);
                        let clause = self.read_back(r, clause, d + 1)?;
                        rows.push([clause, self.read_at(r, at, cod, d + 1)?]);
                    }
                    let body = match rows[..] {
                        [[_, one]] => one,
                        _ => self.out().mk(Node::Sys(&rows)),
                    };
                    return Ok(self.out().mk(Node::Lam(Binder::Proof(written), body)));
                }
                let (class, x) = self.read_variable(d, dom);
                let (at, cod) = (self.app(v, x), self.pi_cod(ty, x));
                let binder = match class {
                    Entry::Dim => Binder::Dim,
                    Entry::Cof => Binder::Cof,
                    _ => Binder::Term,
                };
                Node::Lam(binder, self.read_at(r, at, cod, d + 1)?)
            }
            (View::Rec(labels, all), View::RecTy(..) | View::Record(..)) => {
                let all = self.read_each(r, all, d, &entry(FIELDS, all))?;
                return Ok(self.out().mk(Node::Rec(labels, &all)));
            }
            (View::Con(c, all), View::Data(..)) => {
                let all = self.read_each(r, all, d, &entry(self.con_ref(c).at, all))?;
                return Ok(self.out().mk(Node::Con(c, &all)));
            }
            (View::InS(x), View::Sub(a, ..)) => Node::InS(self.read_at(r, x, a, d)?),
            (View::ExtLam(_), View::Ext(n, ..)) => {
                let dims = self.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let (at, family) = (self.ext_app(v, dims, ty), self.family(ty, dims));
                let body = self.read_at(r, at, family, d + n)?;
                return Ok((0..n).fold(body, |t, _| self.out().mk(Node::ExtLam(t))));
            }
            (View::Cube(Kind::VIn), View::Cube(Kind::V)) => {
                let (p, face) = (self.parts(v), self.cof_eq(self.part(v, 0), Val::ZERO));
                let [i, a, b, e] = self.read_v(r, self.parts(ty), d)?;
                let u = match self.read_partial(r, face, p.get(1), d) {
                    Err(stop) if stop.why == Why::Untyped => self.read_side(r, face, [v, ty], d),
                    read => read,
                }?;
                Node::VIn([
                    i,
                    a,
                    b,
                    e,
                    u,
                    self.read_at(r, p.get(2), self.part(ty, 2), d)?,
                ])
            }
            (View::Cube(Kind::Box), View::Cube(Kind::HComType)) => {
                let (p, q) = (self.parts(v), self.parts(ty));
                let [from, to, a] = self.read_all(r, [q.get(0), q.get(1), q.get(3)], d)?;
                let (cap, mut sides) = (self.read_at(r, p.get(2), q.get(3), d)?, Vec::new());
                for (k, [face, line]) in self.read_tubes(r, q.from(4), d)?.into_iter().enumerate() {
                    let side = self.read_side(r, q.get(4 + 2 * k), [v, ty], d)?;
                    sides.push([face, line, side]);
                }
                let names = self.tube_names(q.from(4));
                return Ok((self.out()).named(Node::Box([from, to, a, cap], &sides), &names));
            }
            _ => return Err(stop),
        };
        Ok(self.out().mk(node))
    }

    /// The value, whose variables are below `d`, as a term.
    pub fn read_back(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        let node = match self.view(v) {
            View::Nat(n) => return Ok(self.nat_node(n)),
            View::Var(l) | View::Dim(l) | View::CofVar(l) => match self.goes_to(r, v, l, d) {
                Some(to) => return Ok(self.out().var(r.depth(d) - 1 - to)),
                None => return self.out_of_scope(r, v, d),
            },
            View::Zero => Node::Zero,
            View::One => Node::One,
            View::Star => Node::Star,
            View::Nothing => return Err(self.stop(Why::Untyped, v, None)),
            View::Interval => Node::Interval,
            View::CofSort => Node::CofSort,
            View::Top => Node::Top,
            View::Bot => Node::Bot,
            View::Symbol(p) => Node::Sym(p),
            View::Char(c) => Node::Char(char::from_u32(c).expect("a character")),
            View::Type(l) => return Ok(self.universe_node(l)),
            View::Con(c, fields) if fields.is_empty() => Node::Con(c, &[]),
            View::Rigid(f, _, args) | View::Call(f, _, args)
                if args.is_empty() && !(v.waits() && r.through.contains(&f)) =>
            {
                return Ok(self.constant_node(v));
            }
            view => return self.read_once(r, v, view, d),
        };
        Ok(self.out().mk(node))
    }

    /// From now on this variable, and no other of its level, goes to that level. Gives where it went before.
    pub fn send(&self, r: &mut Ren, x: Val, to: u32) -> Option<u32> {
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = self.view(x) else {
            return None;
        };
        let binder = (x.tag() == Tag::Var).then(|| self.binder_of(x));
        r.extra.0.insert(l, (to, binder)).map(|it| it.0)
    }

    /// The level at which a variable is written, if it is.
    fn goes_to(&self, r: &Ren, v: Val, l: u32, d: u32) -> Option<u32> {
        // (with no context and all in hand, or for a person, by its level)
        let all = self.reading.shows || r.env == Val::NONE && r.prefix == r.src && r.src > 0;
        let shown = all && l >= OPENED && r.extra.get(l).is_none();
        let l = if shown { self.level_of_atom(l) } else { l };
        let to = (r.below(l, d)).filter(|_| !self.is_hidden(r, v, l))?;
        if l < r.prefix || self.reading.shows || v.tag() != Tag::Var {
            return Some(to);
        }
        let own = || {
            let there =
                (l < self.count(r.env)).then(|| self.last(self.cut(r.env, l + 1), l + 1))?;
            matches!(self.view(there), View::Var(k) if k == l).then(|| self.binder_of(there))
        };
        let binder = match r.extra.0.get(&l) {
            Some(it) => it.1.or_else(own),
            None => Some(READ),
        };
        binder
            .is_none_or(|it| it == self.binder_of(v))
            .then_some(to)
    }

    /// At this level the context that is read from has something else than `v`: a let's value, what a face has fixed, another binder's
    /// variable or a dead entry.
    fn is_hidden(&self, r: &Ren, v: Val, l: u32) -> bool {
        // (a person is shown the name that the level has)
        let asked = r.occurs.is_some() || !self.reading.shows;
        asked && l < r.prefix.min(self.count(r.env)) && {
            let there = self.last(self.cut(r.env, l + 1), l + 1);
            let same = || v.tag() == Tag::Var && self.binder_of(there) == self.binder_of(v);
            // (a match may have said what it is)
            let said = || {
                let may = !r.bare && r.occurs.is_none() && v.tag() == Tag::Var && l < r.home.depth;
                may && self.last(self.cut(r.home.born, l + 1), l + 1) == self.part(v, 1)
            };
            there != v && !matches!(self.view(there), View::Var(k) if k == l && same()) && !said()
        }
    }

    /// In 32 bits; 0 of the empty one.
    fn list_number(&self, list: Val) -> u64 {
        let at = if list == Val::NONE {
            0
        } else {
            1 + list.payload()
        };
        u32::try_from(at)
            .expect("a list lies past 32 bits of the heap")
            .into()
    }

    /// What names the renaming, for a value or text with these flags.
    fn key(&self, r: &Ren, flags: u64, d: u32) -> [u64; 2] {
        assert!(
            r.prefix <= r.src,
            "a renaming keeps more variables than it has"
        );
        assert!(r.stamp != 0 || r.src == r.dst && r.src == r.prefix && r.occurs.is_none());
        // (how a value is written turns on what is assumed where it is read)
        let held = u64::from(r.home.held().0) << 32;
        let env = self.list_number(r.env) | held;
        let [a, b] = match r.stamp {
            _ if flags & (OPEN | ATOMS | META) == 0
                && r.way != Way::Normal
                && !self.reading.shows =>
            {
                [held, 0]
            }
            0 if r.bare => [env, u64::from(d) | 1 << 36],
            0 if r.takes_texts() => [env, u64::from(d) | 1 << 32],
            0 => [
                env,
                u64::from(d) | 3 << 32 | u64::from(1 + self.count(r.lets)) << 40,
            ],
            stamp => [stamp.into(), u64::from(d) | 2 << 32],
        };
        let left = u64::from(!r.calls) | u64::from(self.leaves_matches) << 1;
        [a, b | left << 37]
    }

    /// A reading that names a blank, and a failure, hold until something is solved.
    fn kept(&self, read: Read) -> u64 {
        let now = u64::from(self.blanks.moves + 1) << 33;
        match read {
            Ok(t) if self.terms.hole(t) => now | u64::from(t.0),
            Ok(t) => t.0.into(),
            Err(stop) if stop.why == Why::Untyped => now | FAILED | u64::from(stop.way),
            Err(stop) => now | FAILED | LOCAL | u64::from(stop.way),
        }
    }

    pub(crate) fn finished(&mut self, key: [u64; 4]) -> Option<Tm> {
        let kept = self.reading.finished.get(key);
        let t = self.recalled(kept)?.ok()?;
        self.reading.tried += u32::from(kept >> 33 != 0);
        Some(t)
    }

    /// `tried`: it rests on what a trial has made, and may be given up with that.
    pub(crate) fn keep_finished(&mut self, key: [u64; 4], t: Tm, tried: bool) {
        let now = (u64::from(self.blanks.moves + 1) << 33) * u64::from(tried);
        let kept = self.kept(Ok(t)) | now;
        self.reading.finished.put(key, kept);
    }

    fn recalled(&mut self, kept: u64) -> Option<Read> {
        self.reading.is_local(kept >= LOCAL);
        let kept = if cfg!(antt_plain_way) {
            0
        } else {
            kept % LOCAL
        };
        let good = kept != 0 && (kept >> 33 == 0 || kept >> 33 == u64::from(self.blanks.moves + 1));
        good.then(|| match kept & FAILED {
            0 => Ok(Tm(kept as u32)),
            _ => Err(Stop {
                why: self.reading.ways[kept as u32 as usize].2,
                way: kept as u32,
            }),
        })
    }

    fn read_once(&mut self, r: &Ren, v: Val, view: View<'h>, d: u32) -> Read {
        self.meter.probe();
        match self.as_variable(r, v) {
            Some(level) if r.bare && level < r.prefix => self.name_the_let(r.home, level, v),
            Some(level) => return Ok(self.out().var(r.depth(d) - 1 - level)),
            None => {}
        }
        if self.reading.shows
            && !r.bare
            && let Some(t) = self.as_a_part(r, v, d)
        {
            return Ok(t);
        }
        if v.tag() == Tag::Rec
            && let Some(&whole) = self.reading.wholes.get(&v)
            && let Ok(t) = self.read_back(r, whole, d)
        {
            return Ok(t);
        }
        if r.at_data && !r.closed_too && v.flags() & (OPEN | ATOMS | META) == 0 {
            return self.read_back(&Ren::own(r.home), v, d);
        }
        if r.way == Way::Scan && !self.offends(r, v, d) {
            return Ok(self.out().mk(Node::Star));
        }
        let of = std::mem::replace(&mut self.reading.of, Val::NONE);
        if (self.reading.folds || r.occurs.is_some())
            && let Some(t) = self.as_solution(r, v, of, d)
        {
            return Ok(t);
        }
        // (what is kept of it may be recalled under a face, where it reads otherwise)
        self.reading.is_local(v.flags() & ATOMS != 0);
        let [mut a, mut b] = self.key(r, v.flags(), d);
        let renamed = b & !LETTER != 0;
        let own = r.stamp == 0 && renamed;
        b |= u64::from(self.reading.folds && renamed) << 34;
        b |= u64::from(self.reading.afresh && renamed) << 39;
        b |= u64::from(self.reading.lasts && renamed) << 62;
        b |= u64::from(r.opens && self.reading.calls > 0 && renamed) << 35;
        if of != Val::NONE && own && v.tag() == Tag::Con {
            let parts = [Val::nat(a >> 32), Val::nat(a as u32 as u64), of];
            (a, b, self.reading.of) = (self.mk_tuple(parts).0, b | 1 << 63, of);
        }
        let known = self.reading.by(b).get([v.0, a, b]);
        if let Some(known) = self.recalled(known) {
            self.reading.of = Val::NONE;
            return known;
        }
        // (a face may be put into what holds a dimension, and under one an eliminator is run otherwise)
        let anywhere = r.anywhere != 0 && renamed && v.flags() & ATOMS == 0;
        let anywhere = anywhere && self.reading.faces.is_empty() && !self.reading.shows;
        let anywhere = anywhere.then_some([v.0, r.anywhere.into(), b | u64::from(u32::MAX)]);
        let moved = anywhere.and_then(|key| self.read_elsewhere(r, key, d));
        if let Some(t) = moved.filter(|_| !cfg!(antt_audit_read_back)) {
            self.reading.by(b).put([v.0, a, b], t.0.into());
            return Ok(t);
        }
        self.deeper();
        self.meter.enters();
        let outer = std::mem::replace(&mut self.reading.leaned, usize::MAX);
        let (local, inside) = (self.reading.local, self.reading.again);
        // (a value is kept from its second reading on, but not inside another that is read again)
        let again = anywhere.is_some() && self.reading.once.has(v.payload());
        if anywhere.is_some() {
            self.reading.once.add(v.payload());
        }
        self.reading.again |= again;
        let read = match v.neutral() {
            true => self.read_neutral(r, v, d),
            false => (self.read_object(r, v, view, d)).map_err(|stop| match view {
                View::Eq(..) | View::And(..) | View::Or(..) => self.through(v, stop, None),
                View::ExtLam(_) | View::PathCon(..) | View::Cube(_) => self.through(v, stop, None),
                _ => stop,
            }),
        };
        self.meter.leaves();
        self.reading.again = inside;
        assert!(
            moved.is_none_or(|t| read == Ok(t)),
            "a reading turns on its place"
        );
        if self.holds_anywhere(outer) && !read.is_err_and(|stop| stop.why == Why::Bound) {
            let here = renamed && (r.anywhere == 0 || self.was_local(local, v.flags()));
            let kept = self.kept(read);
            (self.reading.by(b)).put([v.0, a, b], kept | (LOCAL * u64::from(here)));
            if let (Some(key), Ok(t), false) = (anywhere, read, here)
                && (again && !inside && !self.terms.hole(t))
            {
                let front = self.front_named(r, d - self.terms.least(t).min(d));
                (self.reading.anywhere).put(key, u64::from(d) << 32 | u64::from(t.0));
                (self.reading.anywhere).put([key[0], key[1], key[2] - 1], front);
            }
        }
        if !renamed {
            self.reading.local = local;
        }
        read
    }

    /// What was read since the count was `since` may turn on its place, or on a type that is found later.
    fn was_local(&self, since: u32, flags: u64) -> bool {
        let later = self.blanks.hidden && flags & META != 0;
        self.reading.local != since || !self.reading.faces.is_empty() || later
    }

    /// The entries of the context that is read from, as far as they are below this level.
    fn front_named(&self, r: &Ren, level: u32) -> u64 {
        let [env, born] = [r.env, r.home.born].map(|it| self.list_number(self.cut(it, level)));
        (env << 32 | born) + 1
    }

    /// What was read at another depth, or in another context with the variables that it names, as it is written here.
    fn read_elsewhere(&mut self, r: &Ren, key: [u64; 3], d: u32) -> Option<Tm> {
        let kept = self.reading.anywhere.get(key);
        (kept != 0 && !cfg!(antt_plain_way)).then_some(())?;
        let (t, then) = (Tm(kept as u32), (kept >> 32) as u32);
        let named = then - self.terms.least(t).min(then);
        let front = self.reading.anywhere.get([key[0], key[1], key[2] - 1]);
        (named <= d && front == self.front_named(r, named)).then_some(())?;
        if d == then {
            return Some(t);
        }
        // (by way of levels, so that a part which many readings hold is written once for each depth; then each part lists its variables, so they are to be few)
        let listed = self.terms.flags(t) & crate::term::FUZZY == 0;
        (listed && self.free(t, false).nth(8).is_none()).then_some(())?;
        let by_levels = self.turned(t, then, 0);
        let here = self.turned(by_levels, d, BOUND);
        let back = [here.0.into(), u64::from(d) << 32];
        self.reading.turned.put(back, by_levels.0.into());
        Some(here)
    }

    /// A term of depth `d` with its variables past the innermost `under` turned from indices into levels, or back.
    /// A level is written as a variable from twice `BOUND` on.
    fn turned(&mut self, t: Tm, d: u32, under: u32) -> Tm {
        if self.terms.loose(t) <= under {
            return t;
        }
        if d >= BOUND {
            limit(Limit::Rows)
        }
        if let Some(x) = self.terms.var(t) {
            return self.out().var(2 * BOUND + d - 1 - x);
        }
        let under = self.terms.innermost_named(t, under).min(BOUND);
        let key = [t.0.into(), u64::from(d) << 32 | u64::from(under)];
        if let known @ 1.. = self.reading.turned.get(key) {
            return Tm(known as u32);
        }
        self.deeper();
        let from = self.reading.stack.len();
        for (c, more) in self.terms.kids(t) {
            let c = self.turned(c, d + more, under + more);
            self.reading.stack.push(c);
        }
        let new = self.of_stack(from, |out, kids| out.remake(t, kids));
        self.reading.turned.put(key, new.0.into());
        new
    }

    /// No face around what was just read was put into it. `outer`: what was noted before.
    fn holds_anywhere(&mut self, outer: usize) -> bool {
        let own = self.reading.leaned;
        self.reading.leaned = own.min(outer);
        own >= self.reading.faces.len()
    }

    /// The value that `make` gives under the solution of the faces around; a system, if they have not one solution.
    /// `flags`: of what it is made from.
    fn under_faces(
        &mut self,
        r: &Ren,
        (d, flags): (u32, u64),
        make: &dyn Fn(&mut Self, Subst) -> Val,
    ) -> Read {
        let (all, first) = self.faces_around();
        if all != Val::BOT && all.flags() & flags & ATOMS == 0 {
            let v = make(self, Subst::ID);
            return self.read_back(r, v, d);
        }
        self.reading.leaned = self.reading.leaned.min(first);
        let (clauses, mut rows) = (self.clauses(all), Vec::new());
        let one = clauses.len() == 1;
        for s in clauses {
            let v = make(self, s);
            // (these need no face, and no system stands for them)
            let sort = matches!(
                self.view(v),
                View::Interval | View::CofSort | View::ProofSort(_)
            );
            if !one && (sort || v.tag() == Tag::Dim || self.is_cof(v)) {
                let v = make(self, Subst::ID);
                return self.read_back(r, v, d);
            }
            if one {
                return self.read_back(r, v, d);
            }
            // (it has been moved to the clause, so that its parts do not split again by the faces around)
            let floor = std::mem::replace(&mut self.reading.floor, self.reading.faces.len());
            let t = self.read_back(r, v, d);
            self.reading.floor = floor;
            let (t, face) = (t?, self.clause(s));
            rows.push([self.read_back(r, face, d)?, t]);
        }
        Ok(self.out().mk(Node::Sys(&rows)))
    }

    /// The conjunction of the faces under which the reading stands, and the first that does not hold.
    fn faces_around(&mut self) -> (Val, usize) {
        let (mut all, mut first) = (Val::TOP, usize::MAX);
        for k in self.reading.floor..self.reading.faces.len() {
            let face = match self.reading.faces[k] {
                Face::Known(face) => face,
                Face::Text(at, from, to, t, zero) => {
                    let more = self.reading.binders[from..to].to_vec();
                    let it = self.eval_with(at, &more, t);
                    if zero { self.cof_eq(it, Val::ZERO) } else { it }
                }
            };
            self.reading.faces[k] = Face::Known(face);
            if face != Val::TOP {
                first = first.min(k);
            }
            all = self.cof_and(all, face);
        }
        (all, first)
    }

    /// The faces around cannot hold: what stands there is the empty system.
    fn is_dead(&mut self) -> bool {
        self.reading.is_local(true);
        let (all, first) = self.faces_around();
        let own = matches!(self.reading.faces.last(), Some(Face::Known(Val::BOT)));
        let dead = own || all != Val::TOP && self.entails(all, Val::BOT);
        if dead && !own {
            self.reading.leaned = self.reading.leaned.min(first);
        }
        dead
    }

    fn on_face(&mut self, face: Val, read: impl FnOnce(&mut Self) -> Read) -> Read {
        self.reading.faces.push(Face::Known(face));
        let read = match self.is_dead() {
            true => Ok(self.out().mk(Node::Sys(&[]))),
            false => read(self),
        };
        self.reading.faces.pop();
        read
    }

    /// One field of one variable, wherever the two values lie.
    fn is_that_field(&self, mut a: Val, mut b: Val) -> bool {
        loop {
            match (self.view(a), self.view(b)) {
                (View::Proj(x, l), View::Proj(y, k)) if l == k => (a, b) = (x, y),
                (View::Var(l), View::Var(k)) => {
                    return (l, self.binder_of(a)) == (k, self.binder_of(b));
                }
                _ => return false,
            }
        }
    }

    /// The level of the let whose value it is, or of the field that it is.
    pub(crate) fn as_variable(&mut self, r: &Ren, v: Val) -> Option<u32> {
        if let Some(field) = r.fields.iter().find(|f| self.is_that_field(f.0, v)) {
            return Some(field.1);
        }
        // (the reading of a closed value is one node wherever it stands)
        let closed = v.flags() & (OPEN | ATOMS | META) == 0;
        if r.lets == Val::NONE || closed && (!self.reading.shows || self.is_an_atom(v)) {
            return None;
        }
        let n = self.reading.lets.get([v.0]) as u32;
        let is = n > 0 && n <= r.prefix.min(self.count(r.lets));
        let holds = |it: Val| {
            let blank = || it.stale() && self.kind(it) == Kind::Blank;
            let id = || BlankId(self.aux(it));
            it == v || blank() && self.row(id()).head == it && self.solution(id()) == Some(v)
        };
        let is =
            is && holds(self.last(self.cut(r.env, n), n)) && (!v.meta() || self.is_clear(r, v));
        // (a blank that was pruned does not see through a let what it has lost)
        let pruned = (r.occurs.map(|id| self.row(id))).filter(|it| is && it.pruned != 0);
        let lost = pruned.and_then(|it| it.dead().iter().rfind(|&&l| l < n).copied());
        (is && !lost.is_some_and(|l| self.names_what_is_dead(r.home, l, v))).then(|| n - 1)
    }

    /// `last`: the last level that is dead below the let whose value this is.
    fn names_what_is_dead(&mut self, mut cx: Cx, last: u32, v: Val) -> bool {
        let key = [self.cut(cx.env.list, last + 1).0];
        if self.reading.strictly.get(key) == 0 {
            let stamp = self.stamp();
            self.reading.strictly.put(key, stamp.into());
        }
        cx.lets = Val::NONE;
        let mut r = Ren::own(cx);
        (r.bare, r.stamp) = (true, self.reading.strictly.get(key) as u32);
        self.offends(&r, v, cx.depth)
    }

    /// A blank for the value of a let, if it has none and is none.
    fn name_the_let(&mut self, cx: Cx, level: u32, v: Val) {
        if self.kind(v) != Kind::Blank && self.solved_by(v).is_none() {
            let outer = self.outer(cx, level);
            let (id, _) = self.new_blank(
                self.outer(outer, outer.bound),
                self.type_at(cx, level),
                u32::MAX,
            );
            (self.row_mut(id).of_a_let, self.row_mut(id).entry) =
                (true, self.at_level(cx.env, level));
            self.names(id, v);
        }
    }

    fn out_of_scope(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        if let (true, View::Dim(i)) = (r.notes, self.view(v)) {
            self.reading.dimensions.push(i);
            return Ok(self.out().mk(Node::Zero));
        }
        (self.its_element(r, v, d)).ok_or_else(|| self.stop(Why::Scope, v, None))
    }

    fn its_element(&mut self, r: &Ren, v: Val, d: u32) -> Option<Tm> {
        (r.elements && v.neutral()).then_some(())?;
        let ty = self.type_of(v);
        self.element_for(r, v, ty, d)
    }

    fn element_for(&mut self, r: &Ren, v: Val, ty: Val, d: u32) -> Option<Tm> {
        (self.is_read(d, ty) == crate::conv::Reads::One).then(|| self.element(r, v, ty, d).ok())?
    }

    /// What η makes of `v` at such a type.
    fn element(&mut self, r: &Ren, v: Val, ty: Val, d: u32) -> Read {
        self.deeper();
        let ty = self.force(ty);
        let node = match self.view(ty) {
            View::Pi(..) => {
                let dom = self.pi_dom(ty);
                let (class, x) = self.read_variable(d, dom);
                let binder = match class {
                    Entry::Dim => Binder::Dim,
                    Entry::Cof => Binder::Cof,
                    Entry::Proof => Binder::Proof(self.read_back(r, self.part(dom, 0), d)?),
                    _ => Binder::Term,
                };
                let (mut rows, clauses) = (
                    Vec::new(),
                    (class == Entry::Proof).then(|| self.clauses(self.part(dom, 0))),
                );
                for s in clauses.into_iter().flatten() {
                    let [v, ty, clause] = [self.subst(v, s), self.subst(ty, s), self.clause(s)];
                    let (at, cod) = (self.app(v, x), self.pi_cod(ty, x));
                    rows.push([
                        self.read_back(r, clause, d + 1)?,
                        self.element(r, at, cod, d + 1)?,
                    ]);
                }
                let body = match class {
                    Entry::Proof => self.out().mk(Node::Sys(&rows)),
                    _ => {
                        let (at, cod) = (self.app(v, x), self.pi_cod(ty, x));
                        self.element(r, at, cod, d + 1)?
                    }
                };
                Node::Lam(binder, body)
            }
            View::Sub(_, face @ Val::TOP, u) => Node::InS(self.read_partial(r, face, u, d)?),
            View::Sub(base, ..) => {
                let inside = self.out_s(v);
                Node::InS(self.element(r, inside, base, d)?)
            }
            View::Ext(n, ..) => {
                let dims = self.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let body = match self.on_a_face(ty, dims) {
                    Some(side) => self.read_back(r, side, d + n)?,
                    None => {
                        let (at, family) = (self.ext_app(v, dims, ty), self.family(ty, dims));
                        self.element(r, at, family, d + n)?
                    }
                };
                return Ok((0..n).fold(body, |t, _| self.out().mk(Node::ExtLam(t))));
            }
            _ => {
                let (labels, mut fields) = (self.labels(ty), Vec::new());
                for (k, &label) in self.terms.labels(labels).iter().enumerate() {
                    let (at, field) = (self.proj(v, label), self.field_type(ty, v, k));
                    fields.push(self.element(r, at, field, d)?);
                }
                return Ok(self.out().mk(Node::Rec(labels, &fields)));
            }
        };
        Ok(self.out().mk(node))
    }

    /// A function, under one more variable `x`.
    fn read_under(&mut self, r: &Ren, f: Val, x: Val, d: u32) -> Read {
        let f = self.to_call(f);
        let body = match self.view(f) {
            View::Lam(_, body) => body,
            View::Function if self.kind(f) == Kind::Line => self.text_in(f),
            _ => {
                return self.under_faces(r, (d + 1, f.flags()), &|m, s| {
                    let f = m.subst(f, s);
                    m.app(f, x)
                });
            }
        };
        let (at, base) = (self.scope_of(f), self.reading.binders.len());
        let same = self.unmoved(r, at, body, 1, d);
        self.reading.binders.push(x);
        let own = self.are_themselves(at.lv.levels());
        let t = self.put_in(r, at, (same, own), base, body, d);
        self.reading.binders.truncate(base);
        self.has_read(same);
        t
    }

    fn read_line(&mut self, r: &Ren, line: Val, d: u32) -> Read {
        self.read_under(r, line, Val::dim(d), d)
    }

    /// What a value and its type come to on a face.
    fn read_side(&mut self, r: &Ren, face: Val, both: [Val; 2], d: u32) -> Read {
        let make = |m: &mut Self, s| {
            let [v, ty] = both.map(|it| {
                let whole = m.mk(Kind::Delay, 0, [it]);
                let whole = m.subst(whole, s);
                m.app(whole, Val::STAR)
            });
            let v = m.open(v);
            m.with_its_type(v, ty)
        };
        self.on_face(face, |m| m.under_faces(r, (d, !0), &make))
    }

    fn read_partial(&mut self, r: &Ren, face: Val, u: Val, d: u32) -> Read {
        let u = self.to_call(u);
        let read = self.on_face(face, |m| match m.kind(u) {
            Kind::Delay => m.read_back(r, m.part(u, 0), d),
            _ => m.under_faces(r, (d, u.flags()), &|m, s| {
                let u = m.subst(u, s);
                m.app(u, Val::STAR)
            }),
        });
        read.map_err(|stop| self.through(Val::STAR, stop, None))
    }

    fn read_all<const N: usize>(&mut self, r: &Ren, vs: [Val; N], d: u32) -> Result<[Tm; N], Stop> {
        let mut all = [Tm(0); N];
        for k in 0..N {
            all[k] = self.read_back(r, vs[k], d)?;
        }
        Ok(all)
    }

    fn read_tubes(&mut self, r: &Ren, tubes: Run<'h>, d: u32) -> Result<Vec<[Tm; 2]>, Stop> {
        let tube = |k| {
            let (face, line) = (tubes.get(2 * k), tubes.get(2 * k + 1));
            let written = self.read_back(r, face, d)?;
            Ok([written, self.on_face(face, |m| m.read_line(r, line, d))?])
        };
        (0..tubes.len() / 2).map(tube).collect()
    }

    pub fn tube_names(&mut self, tubes: Run<'h>) -> Vec<Name> {
        (tubes.iter().skip(1).step_by(2))
            .map(|line| self.line_name(line))
            .collect()
    }

    fn read_object(&mut self, r: &Ren, v: Val, view: View<'h>, d: u32) -> Read {
        let (p, kind) = (self.words_of(v), self.kind(v));
        let node = match view {
            View::Big => {
                let digits = self.as_wide(v).to_u32_digits();
                return Ok(self.out().mk(Node::Big(&digits)));
            }
            View::Str => {
                let text = self.as_text(v);
                Node::Str(self.out().name(text.as_bytes()))
            }
            View::Con(c, fields) => {
                let of = std::mem::replace(&mut self.reading.of, Val::NONE);
                let own = |m: &mut Self, k| match m.con_row(c) {
                    row if row.plain.is_some() && m.recurs_at(row, k) => of,
                    _ => Val::NONE,
                };
                let base = match of {
                    Val::NONE => self.read_run(r, fields, d)?,
                    _ => self.read_typed(r, fields, d, &own)?,
                };
                return Ok(self.of_stack(base, |out, all| out.mk(Node::Con(c, all))));
            }
            View::Rec(labels, fields) => {
                let base = self.read_run(r, fields, d)?;
                return Ok(self.of_stack(base, |out, all| out.mk(Node::Rec(labels, all))));
            }
            View::Lam(..) if self.is_run_alone(self.text_in(v)) => {
                let Some(dom) = self.domain_by_rule(v) else {
                    return Err(self.stop(Why::Untyped, v, None));
                };
                let x = self.read_var(d, dom);
                let at = self.app(v, x);
                Node::Lam(Binder::Term, self.read_back(r, at, d + 1)?)
            }
            View::Lam(..) | View::Pi(..) | View::RecTy(..) | View::Ext(..) => {
                return self.read_text(r, self.scope_of(v), self.text_in(v), d);
            }
            View::Function => match kind {
                Kind::Cases => return self.read_text(r, self.scope_of(v), self.text_in(v), d),
                Kind::Line | Kind::DimClo | Kind::Native => {
                    Node::Lam(Binder::Dim, self.read_line(r, v, d)?)
                }
                Kind::Delay if self.aux(v) == CONSTANT => {
                    Node::Lam(Binder::Dim, self.read_back(r, p.get(0), d + 1)?)
                }
                Kind::Delay => return Err(self.stop(Why::Untyped, v, None)),
                _ => {
                    let front = 1 + usize::from(matches!(kind, Kind::DataPart | Kind::ElimPart));
                    let head = self.constant_node(v);
                    return match kind {
                        Kind::ElimPart => self.read_call(r, v, head, p.from(front), d),
                        _ => self.read_applied(r, head, p.from(front), d),
                    };
                }
            },
            View::Data(.., args) | View::Record(.., args) | View::PathCon(.., args) => {
                let head = self.constant_node(v);
                return self.read_call(r, v, head, args, d);
            }
            View::ExtLam(line) => {
                let (body, name) = (self.read_line(r, line, d)?, Name(self.aux(v)));
                return Ok(self.out().named(Node::ExtLam(body), &[name]));
            }
            View::InS(x) => Node::InS(self.read_back(r, x, d)?),
            View::ProofSort(c) => Node::PrfSort(self.read_back(r, c, d)?),
            View::Sub(a, c, u) => {
                let [a, face] = self.read_all(r, [a, c], d)?;
                Node::Sub(a, face, self.read_partial(r, c, u, d)?)
            }
            View::Eq(a, b) | View::And(a, b) | View::Or(a, b) => {
                let end = matches!(a, Val::ZERO | Val::ONE);
                let [a, b] = self.read_all(r, [a, b], d)?;
                match kind {
                    Kind::CofEq if end => Node::Eq(b, a),
                    Kind::CofEq => Node::Eq(a, b),
                    Kind::CofAnd => Node::And(a, b),
                    _ => Node::Or(a, b),
                }
            }
            View::Cube(Kind::V) => Node::V(self.read_v(r, p, d)?),
            View::Cube(Kind::VIn) if p.get(3) != Val::NONE => {
                let of = self.run_of(&[0, 3, 4, 5].map(|k| p.get(k)));
                let ([i, a, b, e], face) =
                    (self.read_v(r, of, d)?, self.cof_eq(p.get(0), Val::ZERO));
                let u = self.read_partial(r, face, p.get(1), d)?;
                Node::VIn([i, a, b, e, u, self.read_at(r, p.get(2), p.get(4), d)?])
            }
            View::Cube(Kind::Box) if p.get(3) != Val::NONE => {
                let of = self.force(p.get(3));
                let (of, mut sides) = (self.parts(of), Vec::new());
                let lines = Vec::from_iter(Self::possible(of.from(1)));
                let lines = self.run_of(&lines);
                let [from, to, a] = self.read_all(r, [p.get(0), p.get(1), of.get(0)], d)?;
                let cap = self.read_at(r, p.get(2), of.get(0), d)?;
                for (k, [face, line]) in self.read_tubes(r, lines, d)?.into_iter().enumerate() {
                    let side = self.read_partial(r, p.get(4 + 2 * k), p.get(5 + 2 * k), d)?;
                    sides.push([face, line, side]);
                }
                let names = self.tube_names(lines);
                return Ok((self.out()).named(Node::Box([from, to, a, cap], &sides), &names));
            }
            View::Cube(Kind::HComType | Kind::FHCom) => return self.read_composition(r, p, d),
            View::Cube(Kind::FCoe) => return self.read_coercion(r, v, d),
            _ => return Err(self.stop(Why::Untyped, v, None)),
        };
        Ok(self.out().mk(node))
    }

    /// [i, A, B, e]
    fn read_v(&mut self, r: &Ren, p: Run<'h>, d: u32) -> Result<[Tm; 4], Stop> {
        let [i, b] = self.read_all(r, [p.get(0), p.get(2)], d)?;
        let face = self.cof_eq(p.get(0), Val::ZERO);
        let a = self.read_partial(r, face, p.get(1), d)?;
        Ok([i, a, b, self.read_partial(r, face, p.get(3), d)?])
    }

    fn read_composition(&mut self, r: &Ren, p: Run<'h>, d: u32) -> Read {
        let [from, to, ty] = self.read_all(r, [0, 1, 2].map(|k| p.get(k)), d)?;
        let first = [from, to, ty, self.read_at(r, p.get(3), p.get(2), d)?];
        let tubes = self.read_tubes(r, p.from(4), d)?;
        let names = self.tube_names(p.from(4));
        Ok(self.out().named(Node::HCom(first, &tubes), &names))
    }

    fn read_coercion(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        let (p, kind) = (self.parts(v), self.kind(v));
        let [from, to] = self.read_all(r, [p.get(0), p.get(1)], d)?;
        let start = |m: &mut Self, _| m.app(p.get(2), p.get(0));
        let t = self.read_each(r, p.from(3).to(1), d, &start)?[0];
        let line = if let Kind::TCoe | Kind::StuckTCoe = kind {
            // (the line of a value may have the indices too)
            let sort = self.app(p.get(2), Val::dim(d));
            let sort = self.force(sort);
            let head = self.constant_node(sort);
            self.read_applied(r, head, self.params(sort), d + 1)?
        } else {
            self.read_line(r, p.get(2), d)?
        };
        let first = [from, to, line, t];
        let (base, name) = (self.read_run(r, p.from(4), d)?, self.line_name(p.get(2)));
        Ok(self.of_stack(base, |out, more| {
            let node = match kind {
                Kind::FCoe => Node::FCoe(first),
                Kind::TCoe | Kind::StuckTCoe => Node::TCoe(first, more),
                _ => Node::Coe(first),
            };
            out.named(node, &[name])
        }))
    }

    fn read_neutral(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        if let View::Blank(id, at) = self.view(v)
            && self.solution(id).is_some()
            && (self.row(id).head == v || self.row(id).cx.env == at)
            && let Some(t) = self.by_its_term(r, id, d)
        {
            return Ok(t);
        }
        // (a solution that names others is not written out while one more is found)
        if let Some((id, at)) = self.away(v) {
            let t = self.bare(id).text();
            if self.is_large(t)
                && (self.reading.folds || r.occurs.is_some())
                && self.node_is_clear(r, id)
                && let Ok(node) = self.read_place(r, id, at.list, d)
            {
                return Ok(node);
            }
            return self.read_text(r, at, t, d);
        }
        let new = self.peek(v);
        if new != v {
            return self.read_back(r, new, d);
        }
        let lazy = v.tag() == Tag::Cell && matches!(self.view(v), View::Lazy);
        if r.elements
            && !lazy
            && self.offends(r, v, d)
            && let Some(one) = self.its_element(r, v, d)
        {
            return Ok(one);
        }
        let subject = (self.reading.faces.is_empty().then(|| self.subject_of(v))).flatten();
        self.reading.is_local(subject.is_some());
        let mut on = subject.filter(|&on| !self.to_call(on).neutral());
        if on.is_some() {
            // It is about to take a constructor apart. It runs, as long as that shows more than cases; then it is written as its call.
            let (mut last, mut next) = (v, v);
            while let Some(was) = on {
                (last, next) = (next, self.step(next));
                next = self.open(next);
                let ahead = if was.waits() { self.step(was) } else { was };
                let known = [was, self.open(ahead)];
                let subject = self.subject_of(next);
                on = subject.filter(|on| known.contains(on) || !self.to_call(*on).neutral());
            }
            if next.tag() != Tag::Lam && !(next.stuck() && self.is_eliminated(next)) {
                return self.read_back(r, next, d);
            }
            match self.as_its_call(r, last, d) {
                // (opened, that call has come to these cases again)
                Some(call) if r.opens && self.is_named_now(call) => {
                    return self.read_back(r, next, d);
                }
                Some(call) => {
                    let outer = self.reading.named.replace(call);
                    let read = self.read_back(r, call, d);
                    self.reading.named = outer;
                    return read;
                }
                None if r.opens && self.offends(r, v, d) => return self.read_back(r, next, d),
                None => {}
            }
        }
        if r.opens && self.kind(v) == Kind::Call {
            if self.drops_what_offends(r, v, d) {
                return self.read_next(r, v, d);
            }
            self.reading.calls += 1;
            let read = self.read_frame(r, v, d);
            self.reading.calls -= 1;
            return read.or_else(|stop| self.or_opened(r, v, stop, d));
        }
        if r.way == Way::Normal && v.waits() && !lazy {
            let on = self.principal_of(v);
            if r.at_data && self.stays_put_off(on, on != v, d) {
                return self.read_frame(r, v, d);
            }
            if on.tag() != Tag::Call {
                return self.under_faces(r, (d, v.flags()), &|m, s| {
                    let v = m.subst(v, s);
                    let mut v = m.one_rule(v);
                    // (a reading of each step would run the eliminator again, to the end that was reached above)
                    while subject.is_some() && m.peek(v) == v && m.subject_of(v).is_some() {
                        let on = m.principal_of(v);
                        let closed = !r.closed_too && v.flags() & (OPEN | ATOMS | META) == 0;
                        let stays = |m: &mut Self| closed || m.stays_put_off(on, true, d);
                        if on.tag() == Tag::Call || r.at_data && stays(m) {
                            break;
                        }
                        v = m.one_rule(v);
                    }
                    v
                });
            }
            if r.through.contains(&DefId(self.aux(on))) {
                return self.read_next(r, v, d);
            }
        }
        match self.read_frame(r, v, d) {
            Err(stop) if !lazy => self.or_opened(r, v, stop, d),
            read => read,
        }
    }

    fn is_named_now(&self, call: Val) -> bool {
        (self.reading.named).is_some_and(|it| {
            self.header(it) == self.header(call)
                && self.parts(it).iter().eq(self.parts(call).iter())
        })
    }

    /// Some arguments of the call offend, and its body looks at none of them. (Out of line: a limit that unwinds through readings
    /// stops at each frame that has something to drop.)
    #[inline(never)]
    fn drops_what_offends(&mut self, r: &Ren, call: Val, d: u32) -> bool {
        let (args, held) = (
            self.parts(call).from(1),
            Lenv::of(self.part(call, 0)).held(),
        );
        let named = BitSet::from_iter((0..args.len()).filter(|&k| self.offends(r, args.get(k), d)));
        !named.is_empty() && (named.less(&self.dropped_by(DefId(self.aux(call)), held))).is_empty()
    }

    /// A coercion or composition in what is no data type, nor a function or record that is taken apart.
    fn stays_put_off(&mut self, v: Val, eliminated: bool, d: u32) -> bool {
        let ty = match self.kind_of(v) {
            Some(Kind::Coe) => self.app(self.part(v, 2), Val::dim(d)),
            Some(Kind::HCom) => self.part(v, 2),
            _ => return false,
        };
        let ty = self.force(ty);
        match self.view(ty) {
            View::Data(..) => false,
            View::Pi(..) | View::RecTy(..) | View::Record(..) => !eliminated,
            _ => true,
        }
    }

    /// A neutral whose parts have no reading.
    fn or_opened(&mut self, r: &Ren, v: Val, stop: Stop, d: u32) -> Read {
        let rigid = r.opens_all || self.flexible(stop).is_none();
        // (what waits and stands on no call is not folded, only put off)
        let folded = v.waits() && self.principal_of(v).tag() == Tag::Call;
        if v.waits() && (r.opens || !folded) && rigid && stop.why != Why::Bound {
            let Some(left) = self.reading.openings.checked_sub(r.opens.into()) else {
                return Err(self.stop(Why::Bound, v, None));
            };
            self.reading.openings = left;
            let on = self.principal_of(v);
            if r.opens && folded && on != v && !self.offends(r, on, d) {
                return match self.reading.calls {
                    0 => self.under_faces(r, (d, v.flags()), &|m, s| {
                        let v = m.subst(v, s);
                        m.on_its_head_form(v)
                    }),
                    _ => Err(self.through(v, stop, None)),
                };
            }
            return self.read_next(r, v, d);
        }
        let blank = self.blocker(v).filter(|&b| Some(b) != r.occurs);
        Err(self.through(v, stop, blank))
    }

    /// Of an eliminator that waits, at arguments or none: what it stands on.
    fn subject_of(&mut self, v: Val) -> Option<Val> {
        let elim = if self.kind_of(v) == Some(Kind::App) {
            self.below(v)
        } else {
            v
        };
        (v.waits() && self.kind_of(elim) == Some(Kind::Elim)).then_some(())?;
        Some(self.below(elim))
    }

    pub fn is_eliminated(&self, mut v: Val) -> bool {
        while self.is_frame(v) && self.kind(v) != Kind::Elim {
            v = self.part(v, 0);
        }
        self.is_frame(v)
    }

    /// The frames, on the head form of what they stand on.
    pub fn on_its_head_form(&mut self, v: Val) -> Val {
        self.deeper();
        let v = self.open(v);
        if !v.waits() || !self.is_frame(v) {
            return self.force(v);
        }
        let on = self.on_its_head_form(self.part(v, 0));
        self.replay(v, on)
    }

    /// As `open`, but a solution away from its context stays.
    fn open_to_read(&mut self, v: Val) -> Val {
        let v = if v.tag() == Tag::Cell {
            self.open_cell(v)
        } else {
            v
        };
        if self.away(v).is_some() {
            v
        } else {
            self.open(v)
        }
    }

    /// What the innermost rule that can fire makes of it, whatever has been computed of it before.
    fn one_rule(&mut self, v: Val) -> Val {
        self.deeper();
        let (v, mark) = (self.open(v), self.sp);
        let next = match self.kind_of(v) {
            _ if !v.waits() || v.tag() == Tag::Call => v,
            Some(Kind::Coe | Kind::HCom | Kind::TCoe) => self.force_cube(v),
            _ => {
                let on = self.one_rule(self.part(v, 0));
                self.replay(v, on)
            }
        };
        self.sp = mark;
        next
    }

    /// What a value that waits comes to in one step.
    fn read_next(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        self.under_faces(r, (d, v.flags()), &|m, s| match m.subst(v, s) {
            v if matches!(m.view(v), View::Lazy) => m.open_to_read(v),
            v if v.waits() => m.step(v),
            v => v,
        })
    }

    fn read_frame(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        self.meter.probe();
        let (kind, p) = (self.kind(v), self.parts(v));
        if matches!(kind, Kind::Elim | Kind::App)
            && r.way == Way::Inner
            && !self.leaves_matches
            && let Some(call) = self.as_its_call(r, v, d)
            && let Ok(t) = self.read_frame(r, call, d)
        {
            return Ok(t);
        }
        match kind {
            Kind::Unmet => return self.read_text(r, self.scope_of(v), self.text_in(v), d),
            Kind::Thunk => {
                let read = self.read_text(r, self.scope_of(v), self.text_in(v), d);
                // (a face may hold in the value)
                if read.is_ok() || self.terms.flags(self.text_in(v)) & DIM == 0 {
                    return read;
                }
                return self.read_next(r, v, d);
            }
            Kind::Put
                if let Some((f, args)) = self.as_applied(v)
                    && (self.reading.folds || r.occurs.is_some())
                    && let Some(head) = self.as_solution(r, f, Val::NONE, d)
                    && self.infers(head)
                    && let Ok(t) = self.read_applied(r, head, args, d) =>
            {
                return Ok(t);
            }
            Kind::Put if self.aux(v) == crate::scope::TYPED => {
                return self.read_at(r, p.get(0), p.get(1), d);
            }
            Kind::Moved | Kind::Put => return self.read_next(r, v, d),
            Kind::Blank => return self.read_blank(r, v, d),
            Kind::Coe | Kind::StuckCoe | Kind::TCoe | Kind::StuckTCoe => {
                return self.read_coercion(r, v, d);
            }
            Kind::HCom | Kind::StuckHCom => return self.read_composition(r, p, d),
            Kind::Elim => {
                let cases = p.get(1);
                let text = (self.kind(cases) == Kind::Cases).then(|| self.text_in(cases));
                let own = text.and_then(|t| self.terms.cases(t));
                let elim = match own.is_some_and(|c| c.0 == self.aux(v)) {
                    true => cases,
                    false => self.elim_part(cases, Some(self.aux(v))),
                };
                let elim = self.read_back(r, elim, d)?;
                let head = self.read_applied(r, elim, p.from(2), d)?;
                return self.read_applied(r, head, p.to(1), d);
            }
            Kind::Call | Kind::Op | Kind::Rigid => {
                let head = self.constant_node(v);
                return self.read_call(r, v, head, p.from(1), d);
            }
            _ => {}
        }
        let below = self.open(p.get(0));
        let head = self.read_back(r, below, d)?;
        if v.waits() && !self.infers(head) {
            return self.read_next(r, v, d);
        }
        let node = match kind {
            Kind::App => return self.read_call(r, v, head, p.from(1), d),
            Kind::Proj => Node::Proj(head, crate::term::Name(self.aux(v))),
            Kind::OutS => Node::OutS(head),
            Kind::ExtApp => {
                let base = self.read_run(r, p.from(1), d)?;
                return Ok(self.of_stack(base, |out, all| out.mk(Node::ExtApp(head, all))));
            }
            Kind::VProj => {
                let [i, a, b, e] = self.read_v(r, p.from(1), d)?;
                Node::VProj([i, a, b, e, head])
            }
            _ => {
                let [from, to, a] = self.read_all(r, [p.get(1), p.get(2), p.get(3)], d)?;
                let tubes = self.read_tubes(r, p.from(4), d)?;
                let names = self.tube_names(p.from(4));
                return Ok(self
                    .out()
                    .named(Node::Cap([from, to, a, head], &tubes), &names));
            }
        };
        Ok(self.out().mk(node))
    }

    /// Of a blank in its own context: the level from which on the renaming takes none of its variables, which are terms.
    pub fn lacks_all_from(&self, r: &Ren, v: Val) -> Option<u32> {
        let (cx, at) = (self.row(BlankId(self.aux(v))).cx, self.place_of(v));
        (r.occurs.is_some() && at == cx.env && cx.depth <= r.src && r.fields.is_empty())
            .then_some(())?;
        let from = self.count(self.common(self.cut(r.env, r.prefix), at.list));
        let last = cx
            .bound
            .checked_sub(1)
            .filter(|&l| l >= from.max(r.prefix))?;
        let taken = r.extra.0.any(|&l, _| l < cx.depth);
        let cube = self.cube_levels(cx).next().is_some_and(|l| l >= from);
        let bound = matches!(self.view(self.at_level(at, last)), View::Var(l) if l == last);
        (from == r.prefix && !taken && !cube && bound).then_some(from)
    }

    /// An open blank. What its environment has in common with the context is not written.
    fn read_blank(&mut self, r: &Ren, v: Val, d: u32) -> Read {
        let (id, at) = (BlankId(self.aux(v)), self.place_of(v).list);
        if Some(id) == r.occurs {
            return Err(self.stop(Why::Occurs, v, None));
        }
        if self.row(id).guard && r.occurs.is_some() {
            match &r.bars {
                Some(bars) if !bars.contains(&id) => self.reading.guards.push(id),
                _ => return Err(self.stop(Why::Guard, v, Some(id))),
            }
        }
        if let Some(from) = self.lacks_all_from(r, v) {
            let last = self.value_at(self.row(id).cx, self.row(id).cx.bound - 1);
            assert!(from < self.row(id).cx.bound);
            return Err(self.stop(Why::Scope, last, None));
        }
        self.read_place(r, id, at, d)
    }

    /// A blank's node at this environment.
    fn read_place(&mut self, r: &Ren, id: BlankId, at: Val, d: u32) -> Read {
        // (as far as the values are the same, and of the same binders)
        let shared = self.count(self.common(self.cut(r.env, r.prefix), at));
        let shared = shared.min(self.count(self.common(r.home.born, self.row(id).cx.born)));
        let (depth, count, mut all) = (r.depth(d), self.count(at), Vec::new());
        let (mut next, bound) = (shared, self.placed(id, at, shared));
        for (l, x) in bound.into_iter().chain([(count, Val::NONE)]) {
            all.extend((next < l).then_some((l - next, None)));
            if l == count {
                break;
            }
            // (what the solution does not name, its type may, or a later spelling)
            let read = (x != Val::DEAD).then(|| self.read_back(r, x, d));
            all.push(match read {
                Some(Err(_)) if self.solution(id).is_some() && !self.may_name(id)(l) => {
                    self.blanks.short.insert((id, l));
                    (1, None)
                }
                read => (1, read.transpose()?),
            });
            next = l + 1;
        }
        Ok(self.node_at(id, shared, depth, &all))
    }

    /// Which of the variables around a text read as themselves.
    fn unmoved(&mut self, r: &Ren, at: Scope, t: Tm, under: u32, d: u32) -> Same {
        let to = r.depth(d);
        let own = at.list == r.env && to == r.prefix && r.src == r.dst && r.takes_texts();
        let own = own && self.count(at.list) == to && !(self.reading.afresh && self.terms.hole(t));
        if r.way == Way::Normal || !own && self.terms.rooted(t) {
            return Same::None;
        }
        if own {
            return Same::All;
        }
        let all = self.free(t, under == 1);
        let moves = |&ix: &u32| {
            let x = self.at_index(at, ix);
            let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = self.view(x) else {
                return true;
            };
            (self.goes_to(r, x, l, d)).is_none_or(|l| l + 1 + ix != to)
        };
        let moved = BitSet::from_iter(all.filter(moves).map(|ix| ix as usize));
        moved.as_word().map(Same::But).unwrap_or_else(|| {
            self.reading.moving.push(moved);
            Same::ButMany(self.reading.moving.len() - 1)
        })
    }

    fn has_read(&mut self, same: Same) {
        if let Same::ButMany(at) = same {
            self.reading.moving.truncate(at);
        }
    }

    /// The text, under `k` more binders, names none of those that move.
    #[cold]
    fn names_none_that_moves(&mut self, same: Same, t: Tm, k: u32) -> bool {
        let moved = match same {
            Same::But(moved) => BitSet::word(moved),
            Same::ButMany(at) => self.reading.moving[at].clone(),
            _ => return false,
        };
        let outermost = (self.terms.loose(t) - 1 - k) as usize;
        !moved.has(outermost) && self.variables_among(t, k, &moved).is_empty()
    }

    /// The list is the first parameters in order.
    #[inline]
    fn are_themselves(&mut self, ls: Levels) -> bool {
        ls.stand_for_themselves() || {
            let (terms, all) = (self.terms, self.terms.levels(ls));
            let own = |&(&l, p): &(&Level, u32)| terms.atom(l) == Some((p, 0));
            let own = all.iter().zip(0..).take_while(own).count();
            self.meter.walk(own as u64 / 8);
            own == all.len()
        }
    }

    /// A text in an environment, with nothing computed that need not be.
    pub fn read_text(&mut self, r: &Ren, at: Scope, t: Tm, d: u32) -> Read {
        let same = self.unmoved(r, at, t, 0, d);
        let own = self.are_themselves(at.lv.levels());
        let read = self.put_in(r, at, (same, own), self.reading.binders.len(), t, d);
        self.has_read(same);
        read
    }

    fn under_binders(&mut self, at: Scope, base: usize, t: Tm, lazy: bool) -> Val {
        struct Lent<'a, 'h>(&'a mut Machine<'h>, Vec<Val>);
        impl Drop for Lent<'_, '_> {
            fn drop(&mut self) {
                self.0.reading.binders = std::mem::take(&mut self.1);
            }
        }
        let binders = std::mem::take(&mut self.reading.binders);
        let Lent(m, binders) = &mut Lent(self, binders);
        match lazy {
            true => m.later_with(at, &binders[base..], t),
            false => m.eval_with(at, &binders[base..], t),
        }
    }

    fn by_value(&mut self, r: &Ren, at: Scope, base: usize, t: Tm, d: u32) -> Read {
        let k = (self.reading.binders.len() - base) as u32;
        let blank = matches!(self.node(t), Node::Blank(_));
        if self.reading.faces.is_empty() {
            let v = self.under_binders(at, base, t, false);
            let v = if blank { v } else { self.open_to_read(v) };
            return self.read_back(r, v, d + k);
        }
        let more = self.reading.binders[base..].to_vec();
        if blank {
            let v = self.eval_with(at, &more, t);
            return self.read_back(r, v, d + k);
        }
        let mut flags = (more.iter()).fold(at.list.flags(), |all, x| all | x.flags());
        if !self.terms.hole(t) {
            // (what it does not name does not count, nor a dimension of which the faces say nothing)
            let clauses = self.faces_around().0;
            let clauses = Vec::from_iter(self.clauses(clauses));
            flags = 0;
            for x in self.free(t, false) {
                let x = x
                    .checked_sub(k)
                    .map_or_else(|| more[(k - 1 - x) as usize], |x| self.at_index(at, x));
                if x.tag() != Tag::Dim || clauses.iter().any(|&s| self.subst(x, s) != x) {
                    flags |= x.flags();
                }
            }
        }
        self.under_faces(r, (d + k, flags), &|m, s| {
            let at = m.subst_scope(at, s);
            let more = Vec::from_iter(more.iter().map(|&x| m.subst(x, s)));
            let v = m.eval_with(at, &more, t);
            m.open_to_read(v)
        })
    }

    fn is_an_end(&self, at: Scope, k: u32, i: Tm) -> bool {
        match self.node(i) {
            Node::Var(x) => x >= k && matches!(self.at_index(at, x - k), Val::ZERO | Val::ONE),
            _ => true,
        }
    }

    /// The same of an application whose child at `place` has no reading. If its value has those parts, they are not read again.
    fn by_its_parts(
        &mut self,
        r: &Ren,
        (at, base): (Scope, usize),
        t: Tm,
        (place, stop): (usize, Stop),
        d: u32,
    ) -> Read {
        let (terms, k) = (self.terms, (self.reading.binders.len() - base) as u32);
        let (f, args) = terms.app(t).expect("an application");
        let kept = self.reading.faces.is_empty()
            && stop.why != Why::Untyped
            && match terms.node(f) {
                Node::Def(..) => true,
                Node::Var(ix) => ix < k || self.at_index(at, ix - k).tag() == Tag::Var,
                _ => place == 0 && terms.cases(f).is_some_and(|it| it.1 + 1 == args.len()),
            };
        if !kept {
            return self.by_value(r, at, base, t, d);
        }
        let v = self.under_binders(at, base, t, false);
        let cases = |m: &Self| m.kind(m.part(v, 1)) == Kind::Cases && m.aux(m.part(v, 1)) == f.0;
        let now = self.open_to_read(v);
        if now != v || place == 0 && !(self.kind_of(v) == Some(Kind::Elim) && cases(self)) {
            return self.read_back(r, now, d + k);
        }
        let [a, b] = self.key(r, v.flags(), d + k);
        let read = self.or_opened(r, v, stop, d + k);
        if read.is_err_and(|stop| stop.why != Why::Bound) {
            let kept = self.kept(read);
            self.reading.by(b).put([v.0, a, b], kept);
        }
        read
    }

    /// The value of the variable that the text applies or projects shows what it is: the text computes.
    fn computes(&mut self, r: &Ren, at: Scope, k: u32, f: Tm) -> bool {
        let Some(x) = self.shown_head(r, at, k, f) else {
            return false;
        };
        match self.kind_of(x) {
            Some(Kind::Clo | Kind::Line | Kind::Rec | Kind::ExtLam | Kind::InS) => {
                self.as_variable(r, x).is_none()
            }
            Some(Kind::Elim) => x.waits() && !self.part(x, 0).neutral(),
            _ => false,
        }
    }

    /// The value of a variable, or of a field of a record that one holds, unless it has a name.
    fn shown_head(&mut self, r: &Ren, at: Scope, k: u32, f: Tm) -> Option<Val> {
        self.meter.probe();
        let x = match self.node(f) {
            Node::Var(x) => self.at_index(at, x.checked_sub(k)?),
            Node::Proj(of, label) => {
                let of = self.shown_head(r, at, k, of)?;
                let solved = self.kind_of(of) == Some(Kind::Blank) || self.keeps_its_type(of);
                let of = if solved { self.open(of) } else { of };
                let shows = of.tag() == Tag::Rec && self.as_variable(r, of).is_none();
                shows.then(|| self.proj(of, label))?
            }
            _ => return None,
        };
        self.as_variable(r, x).is_none().then_some(())?;
        // (what is put off may rest on a face)
        let free = self.reading.faces.is_empty() || x.flags() & ATOMS == 0;
        let opens = free && !self.keeps_its_type(x) && self.as_applied(x).is_none();
        Some(if x.tag() == Tag::Cell && opens {
            self.open(x)
        } else {
            x
        })
    }

    /// The variable that a node binds over a child, with no type.
    pub(crate) fn bound_by(&mut self, t: Tm, level: u32) -> Val {
        let of = match self.node(t) {
            Node::Pi(a, _) => self.terms.tag(a),
            Node::Lam(Binder::Cof, _) => tag::COFTYPE,
            Node::Lam(Binder::Proof(_), _) => tag::PRFTYPE,
            Node::Lam(Binder::Term, _) | Node::Let(..) | Node::RecTy(..) => tag::TYPE,
            _ => tag::ITYPE,
        };
        match of {
            tag::ITYPE => Val::dim(level),
            tag::COFTYPE => Val::cof_var(level),
            tag::PRFTYPE => Val::STAR,
            _ => self.read_var(level, Val::NONE),
        }
    }

    /// `t` is under the variables that `binders` holds from `base` on, then under `at`. `own`: its levels are themselves.
    fn put_in(
        &mut self,
        r: &Ren,
        at: Scope,
        (same, own): (Same, bool),
        base: usize,
        t: Tm,
        d: u32,
    ) -> Read {
        self.meter.probe();
        let (terms, k) = (self.terms, (self.reading.binders.len() - base) as u32);
        let (all, levels) = (
            matches!(same, Same::All),
            terms.flags(t) & LEVEL == 0 || own,
        );
        let may_stay = !terms.hole(t) && levels && (!r.closed_too || terms.children(t).is_empty());
        let stays = |m: &mut Self| match (same, terms.exact_mask(t)) {
            _ if all || terms.loose(t) <= k => true,
            (Same::But(moved), Some(mask)) => moved & mask >> k == 0,
            (Same::ButMany(at), Some(mask)) => {
                !m.reading.moving[at].meets(&BitSet::word(mask >> k))
            }
            (Same::None, _) => false,
            _ => m.names_none_that_moves(same, t, k),
        };
        if may_stay && stays(self) && !self.is_run_alone(t) {
            return Ok(t);
        }
        if all && r.stamp == 0 && own {
            let mark = self.reading.over.len();
            self.reading.over.resize(mark + k as usize, (false, 0));
            let new = self.fill_in(r, t, k, false);
            self.reading.over.truncate(mark);
            return Ok(new);
        }
        self.deeper();
        let principal = match terms.node(t) {
            Node::Var(ix) => {
                let x = self.at_index(at, ix - k);
                return self.read_back(r, x, d + k);
            }
            Node::Type(l) => {
                let l = self.level_in(at.lv, l);
                return Ok(self.universe_node(l));
            }
            _ if let Some(ls) = terms.levels_at(t) => {
                let ls = self.lenv_of(at.lv, t, ls).levels();
                let ls = self.solved_levels(ls);
                return Ok(self.at_levels(t, ls));
            }
            Node::Moved(inner, with) => {
                let mut inside = Scope::empty(at.lv);
                for &x in with {
                    let x = self.under_binders(at, base, x, true);
                    inside = self.push_on(inside, x);
                }
                return self.read_text(r, inside, inner, d + k);
            }
            node if !matches!(node, Node::Pi(..) | Node::RecTy(..) | Node::Ext(..))
                && self.is_run_alone(t) =>
            {
                return self.by_value(r, at, base, t, d);
            }
            // (what a guard stands for is written text)
            Node::Blank(id) if !self.row(id).guard => {
                let read = self.by_value(r, at, base, t, d);
                return read.map(|t| self.as_computed(t));
            }
            Node::Blank(_) | Node::Later(_) | Node::Delay(_) | Node::Prim(..) => {
                return self.by_value(r, at, base, t, d);
            }
            // (at an end a path is what its type says)
            Node::ExtApp(_, dims) if !all && dims.iter().any(|&i| self.is_an_end(at, k, i)) => {
                let read = self.by_value(r, at, base, t, d);
                self.reading.ends += u32::from(read.is_ok_and(|t| terms.hole(t)));
                return read;
            }
            Node::App(f, args)
                if let Some(&on) = terms.cases(f).and_then(|it| args.get(it.1))
                    && self.is_solved(on) =>
            {
                return self.by_value(r, at, base, t, d);
            }
            Node::App(f, _) | Node::Proj(f, _) | Node::ExtApp(f, _) | Node::OutS(f) => Some(f),
            _ => None,
        };
        if !all && principal.is_some_and(|f| self.computes(r, at, k, f)) {
            return self.by_value(r, at, base, t, d);
        }
        if r.opens || r.way != Way::Inner {
            use tag::*;
            let shows = matches!(
                terms.tag(t),
                PI | LAM | ILAM | CLAM | LAMP | RECTY | EXT | REC | CON
            ) || matches!(terms.tag(t), INS | SUBTY | EXTLAM | SYS)
                || terms.cases(t).is_some();
            let offends = r.way == Way::Normal || self.text_offends(r, at, k, t, d + k);
            if !offends && r.way == Way::Scan {
                return Ok(self.out().mk(Node::Star));
            }
            if offends && !shows {
                return self.by_value(r, at, base, t, d);
            }
        }
        let shared = terms.weight(t) > SHARED;
        let [a, b] = self.key(r, OPEN, d);
        let (text, folds) = (
            u64::from(t.0) << 32 | u64::from(at.lv.levels().0),
            u64::from(self.reading.folds) << 34
                | u64::from(self.reading.afresh) << 39
                | u64::from(self.reading.lasts) << 62,
        );
        let held = u64::from(at.lv.held().0) << 32;
        let key = match terms.loose(t) {
            0 => [
                text,
                held | u64::from(r.home.held().0),
                r.stamp.into(),
                b & LETTER | folds,
                0,
            ],
            _ => [
                text,
                held | self.list_number(at.list),
                a,
                b | folds,
                k.into(),
            ],
        };
        if shared && let Some(Ok(known)) = self.recalled(self.reading.texts.get(key)) {
            return Ok(known);
        }
        let (from, mark) = (self.reading.stack.len(), self.reading.binders.len());
        let outer = std::mem::replace(&mut self.reading.leaned, usize::MAX);
        let (cube, local) = (terms.flags(t) & DIM != 0, self.reading.local);
        for (place, (c, more)) in terms.kids(t).enumerate() {
            for j in (self.reading.binders.len() - mark) as u32..more {
                let x = self.bound_by(t, d + k + j);
                self.reading.binders.push(x);
            }
            let face = cube.then(|| face_over(terms, t, place)).flatten();
            let face = face.map(|(t, zero, own)| Face::Text(at, base, mark + own, t, zero));
            self.reading.faces.extend(face);
            let read = match face.is_some() && self.is_dead() {
                true => Ok(self.out().mk(Node::Sys(&[]))),
                false => self.put_in(r, at, (same, own), base, c, d),
            };
            // (the next field of a record type stands under the same variables and one more)
            let goes_on =
                read.is_ok() && terms.tag(t) == tag::RECTY && place + 1 < terms.children(t).len();
            self.reading
                .binders
                .truncate(if goes_on { mark + more as usize } else { mark });
            if face.is_some() {
                self.reading.faces.pop();
            }
            if read.is_err() || principal.is_some() && place == 0 {
                self.reading.leaned = self.reading.leaned.min(outer);
            }
            match read {
                // (a reading may put a λ or a record at a head)
                Ok(c)
                    if principal.is_some()
                        && self.reading.stack.len() == from
                        && (!self.infers(c) || terms.tag(t) != tag::APP && self.is_solved(c)) =>
                {
                    return self.by_value(r, at, base, t, d);
                }
                // (where no face holds, no system stands for a dimension or a cofibration)
                Ok(c)
                    if matches!(terms.node(c), Node::Sys([]))
                        && let Some(atom) = atom_at(terms.tag(t), place) =>
                {
                    let atom = self.out().mk(atom);
                    self.reading.stack.push(atom);
                }
                Ok(c) => self.reading.stack.push(c),
                Err(stop) => {
                    let later = self.reading.stack.len() > from;
                    self.reading.stack.truncate(from);
                    use tag::*;
                    let proof =
                        |t| matches!(terms.node(t), Node::Pi(a, _) if terms.tag(a) == PRFTYPE);
                    return match terms.tag(t) {
                        EXT | SUBTY | LAMP if later => Err(self.through(Val::STAR, stop, None)),
                        PI if later && proof(t) => Err(self.through(Val::STAR, stop, None)),
                        EXTLAM | SYS => Err(self.through(Val::STAR, stop, None)),
                        PI | LAM | ILAM | CLAM | LAMP | RECTY | EXT => Err(stop),
                        REC | CON | INS | SUBTY => Err(stop),
                        APP if terms.cases(t).is_some() => Err(stop),
                        APP => self.by_its_parts(r, (at, base), t, (place, stop), d),
                        // (its value tells what is needed of it)
                        _ => self.by_value(r, at, base, t, d),
                    };
                }
            }
        }
        let new = self.of_stack(from, |out, kids| out.remake(t, kids));
        if self.holds_anywhere(outer) && shared && (terms.loose(t) > 0 || terms.loose(new) == 0) {
            let here = self.was_local(local, 0) || terms.loose(t) > 0 && r.anywhere == 0;
            let kept = self.kept(Ok(new)) | (LOCAL * u64::from(here));
            self.reading.texts.put(key, kept);
        }
        Ok(new)
    }

    /// A solution as a comparison by η writes it: its leading binders are called x, a type that was written on one is not
    /// copied, and the record of a variable's fields is the variable, if that has the type `ty` as it is written.
    pub fn as_found(&mut self, cx: Cx, t: Tm, ty: Val) -> Tm {
        let t = self.as_computed(t);
        self.by_eta(cx, t, ty)
    }

    /// Without lets, but for those of large values or around many others, and with the literal for the zero of the bound sort.
    pub fn as_computed(&mut self, t: Tm) -> Tm {
        let (terms, zero) = (self.terms, self.zero);
        let is_zero = matches!(terms.node(t), Node::Con(c, []) if c == zero);
        let key = [t.0.into(), u64::MAX];
        if terms.children(t).is_empty() && !is_zero {
            return t;
        }
        if let (known @ 1.., false) = (self.reading.moved.get(key), cfg!(antt_plain_way)) {
            return Tm(known as u32);
        }
        self.deeper();
        let new = match terms.node(t) {
            Node::Let(..) if self.runs_of_lets(t) <= NESTED_LETS => self.lets_put_in(t),
            _ if is_zero => self.nat_node(0),
            _ => {
                let from = self.reading.stack.len();
                for &kid in terms.children(t) {
                    let kid = self.as_computed(kid);
                    self.reading.stack.push(kid);
                }
                if self.reading.stack[from..] == *terms.children(t) {
                    self.reading.stack.truncate(from);
                    t
                } else {
                    let new = self.of_stack(from, |out, kids| out.remake(t, kids));
                    self.reduced(new)
                }
            }
        };
        self.reading.moved.put(key, new.0.into());
        new
    }

    /// How many runs of lets stand in one another.
    fn runs_of_lets(&mut self, t: Tm) -> u64 {
        let key = [t.0.into(), u64::MAX - 1];
        if self.terms.children(t).is_empty() {
            return 0;
        }
        if let known @ 1.. = self.reading.moved.get(key) {
            return known - 1;
        }
        self.deeper();
        let terms = self.terms;
        let is_let = |t| matches!(terms.node(t), Node::Let(..));
        let each = |&kid| self.runs_of_lets(kid) - u64::from(is_let(t) && is_let(kid));
        let inside = terms.children(t).iter().map(each).max().unwrap_or(0);
        let all = inside + u64::from(is_let(t));
        self.reading.moved.put(key, all + 1);
        all
    }

    /// Of a run of lets.
    fn lets_put_in(&mut self, mut t: Tm) -> Tm {
        // for each let its value under so many that are kept, or none if it is the next of those
        let (mut all, mut kept) = (Vec::<(Option<Tm>, u32)>::new(), Vec::new());
        // (only a text that shares variables with a blank tells its depth)
        let (depth, told) = (self.terms.loose(t), self.terms.rooted(t));
        let moved = |m: &mut Self, all: &[(Option<Tm>, u32)], under: u32, t| {
            let t = m.as_computed(t);
            let from = depth + all.len() as u32;
            let put = |m: &mut Self, l: u32| match l.checked_sub(depth).map(|k| all[k as usize]) {
                Some((Some(value), then)) => Some(m.shift(value, under - then)),
                Some((None, then)) => Some(m.out().var(under - 1 - then)),
                None => Some(m.out().var(depth + under - 1 - l)),
            };
            let moved = match told {
                true => m.moved_by(t, [from, depth + under, depth], &put),
                false => m.moved_off(t, from, &put),
            };
            moved.expect("each let has a term")
        };
        while let Node::Let(ty, x, rest) = self.node(t) {
            let under = kept.len() as u32;
            let named = self.names_inner(rest, 1);
            let value = if named {
                moved(self, &all, under, x)
            } else {
                x
            };
            let stays = named && self.terms.weight(value) == u8::MAX;
            if stays {
                kept.push((self.terms.binder(t), moved(self, &all, under, ty), value));
            }
            all.push(((!stays).then_some(value), under));
            t = rest;
        }
        let body = moved(self, &all, kept.len() as u32, t);
        (kept.into_iter().rev()).fold(body, |t, (x, ty, value)| self.out().let_in(x, ty, value, t))
    }

    fn by_eta(&mut self, mut cx: Cx, t: Tm, mut ty: Val) -> Tm {
        self.meter.probe();
        if !matches!(self.node(self.terms.lams(t).1), Node::Rec(..)) {
            ty = Val::NONE;
        }
        let Node::Lam(binder @ (Binder::Term | Binder::Dim | Binder::Cof), body) = self.node(t)
        else {
            let whole = ty.some().and_then(|_| self.whole_of(t)?);
            let same = |&whole: &Tm| {
                let v = self.eval_in(cx.env, whole);
                let [of, ty] = [self.type_of(v), ty].map(|it| self.force(it));
                of == ty
                    || of != Val::NONE && {
                        let [a, b] = [of, ty].map(|it| self.quote(cx, it));
                        self.one_tree(a, b, &mut Set::default())
                    }
            };
            return whole.filter(same).unwrap_or(t);
        };
        self.deeper();
        let pi = self.force(ty);
        ty = Val::NONE;
        if pi.tag() == Tag::Pi {
            let x;
            let dom = self.pi_dom(pi);
            (cx, x) = self.assume(cx, dom);
            ty = self.pi_cod(pi, x);
        }
        let (body, x) = (self.by_eta(cx, body, ty), self.name("x"));
        self.out().lam(x, binder, body)
    }

    /// Texts of different items are different nodes. A no may be wrong.
    fn one_tree(&mut self, a: Tm, b: Tm, seen: &mut Set<(Tm, Tm)>) -> bool {
        if a == b || !seen.insert((a, b)) {
            return true;
        }
        self.deeper();
        self.meter.walk(1);
        let terms = self.terms;
        let alike = match (terms.node(a), terms.node(b)) {
            (Node::RecTy(l, _), Node::RecTy(m, _)) => terms.labels(l) == terms.labels(m),
            (Node::Data(d, s, l), Node::Data(e, r, m)) => {
                (d, s, terms.levels(l)) == (e, r, terms.levels(m))
            }
            (Node::Record(d, l), Node::Record(e, m)) => {
                (d, terms.levels(l)) == (e, terms.levels(m))
            }
            (Node::Def(d, l), Node::Def(e, m)) => (d, terms.levels(l)) == (e, terms.levels(m)),
            (Node::Type(l), Node::Type(m)) => l == m,
            (Node::Con(c, _), Node::Con(d, _)) => c == d,
            (Node::Pi(..), Node::Pi(..)) | (Node::App(..), Node::App(..)) => true,
            _ => false,
        };
        let [xs, ys] = [a, b].map(|t| terms.children(t));
        alike
            && xs.len() == ys.len()
            && (xs.iter().zip(ys)).all(|(&x, &y)| self.one_tree(x, y, seen))
    }

    /// Of `λ x̄. f x̄`, with f a variable or a field of one: f.
    pub fn shortened(&mut self, t: Tm) -> Tm {
        let whole = (self.terms.lams(t).0 > 0).then(|| self.whole_of(t)?);
        whole.flatten().unwrap_or(t)
    }

    /// `λ x̄. f x̄`, over the binders that the type writes.
    pub fn applied_all_the_way(&mut self, f: Tm, mut ty: Tm) -> Tm {
        let (mut binders, x) = (Vec::new(), self.name("x"));
        while let Node::Pi(dom, cod) = self.node(ty) {
            binders.push(crate::check::binder_for(self.terms, dom));
            ty = cod;
        }
        if binders.iter().any(|it| matches!(it, Binder::Proof(_))) {
            return f;
        }
        let n = binders.len() as u32;
        let f = self.shift(f, n);
        let xs = Vec::from_iter((0..n).rev().map(|k| self.out().var(k)));
        let body = self.out().app(f, &xs);
        let body = self.reduced(body);
        (binders.into_iter().rev()).fold(body, |t, it| self.out().lam(x, it, t))
    }

    /// The blank's solution is written so, if it is neutral.
    pub(crate) fn write_applied(&mut self, id: BlankId, ty: Tm) {
        let solved = self.solution(id).map(|v| self.open(v));
        if solved.is_some_and(|v| v.neutral() && !v.stale()) {
            let it = self.own_term(id);
            let tm = self.applied_all_the_way(it.tm, ty);
            self.respell(id, crate::At { tm, ..it });
        }
    }

    /// The variable, or field of one, that the term is up to η; none for a record with no field.
    fn whole_of(&mut self, t: Tm) -> Option<Option<Tm>> {
        self.deeper();
        let terms = self.terms;
        let Node::Rec(labels, fields) = terms.node(t) else {
            let (k, body) = terms.lams(t);
            let (f, args) = terms.app(body).unwrap_or((body, &[]));
            let mut root = f;
            while let Node::Proj(of, _) = terms.node(root) {
                root = of;
            }
            let applied = args
                .iter()
                .map(|&a| terms.var(a))
                .eq((0..k).rev().map(Some));
            (applied && terms.var(root)? >= k).then_some(())?;
            let lower = |m: &mut Self, ix| m.out().var(ix - k);
            return Some(Some(if k == 0 {
                f
            } else {
                self.substitute(f, &lower)
            }));
        };
        let mut found = None;
        for (&label, &field) in terms.labels(labels).iter().zip(fields) {
            match self.whole_of(field)?.map(|it| terms.node(it)) {
                None => {}
                Some(Node::Proj(of, l)) if l == label && found.is_none_or(|it| it == of) => {
                    found = Some(of)
                }
                _ => return None,
            }
        }
        Some(found)
    }

    /// The term under `by` more variables.
    pub fn shift(&mut self, t: Tm, by: u32) -> Tm {
        if by == 0 { t } else { self.shifted(t, by, 0) }
    }

    /// The same, where the innermost `under` variables stay innermost.
    pub fn shifted(&mut self, t: Tm, by: u32, under: u32) -> Tm {
        let key = [t.0.into(), u64::from(by) << 32 | u64::from(under)];
        if self.reading.moved.len() > 1 << 18 && self.reading.moved.get(key) == 0 {
            self.reading.moved.clear();
        }
        self.moved_out(t, by, under)
    }

    fn moved_out(&mut self, t: Tm, by: u32, under: u32) -> Tm {
        if self.terms.loose(t) <= under && !self.terms.rooted(t) {
            return t;
        }
        if let Some(x) = self.terms.var(t) {
            return self.out().var(x.wrapping_add(by));
        }
        let under = self.terms.innermost_named(t, under);
        let key = [t.0.into(), u64::from(by) << 32 | u64::from(under)];
        if let (known @ 1.., false) = (self.reading.moved.get(key), cfg!(antt_plain_way)) {
            return Tm(known as u32);
        }
        self.deeper();
        let from = self.reading.stack.len();
        for (c, more) in self.terms.kids(t) {
            let c = self.moved_out(c, by, under + more);
            self.reading.stack.push(c);
        }
        let new = if let Node::Blank(_) = self.node(t) {
            let kids = self.reading.stack.split_off(from);
            self.node_weakened(t, by, under, &kids)
        } else {
            self.of_stack(from, |out, kids| out.remake(t, kids))
        };
        self.reading.moved.put(key, new.0.into());
        new
    }

    /// The spine, with what its root makes reducible reduced.
    pub(crate) fn without_redex(&mut self, mut t: Tm) -> Tm {
        let terms = self.terms;
        loop {
            let spine = std::iter::successors(Some(t), |&t| terms.eliminated(t));
            if self.infers(spine.clone().last().expect("a root")) {
                return t;
            }
            let frames = Vec::from_iter(spine);
            let again = |head, &frame| {
                let kids = [&[head], &terms.children(frame)[1..]].concat();
                let new = self.out().remake(frame, &kids);
                self.reduced(new)
            };
            let (root, frames) = frames.split_last().expect("a root");
            let new = frames.iter().rev().fold(*root, again);
            if std::mem::replace(&mut t, new) == new {
                return t;
            }
        }
    }

    /// The term, or what it comes to if it eliminates a bare introduction, as putting a term for its head may make it.
    pub fn reduced(&mut self, t: Tm) -> Tm {
        let (Node::App(head, _) | Node::Proj(head, _) | Node::ExtApp(head, _) | Node::OutS(head)) =
            self.node(t)
        else {
            return t;
        };
        if self.infers(head) {
            return t;
        }
        self.deeper();
        let rest = &self.terms.children(t)[1..];
        let on = |m: &mut Self, head: Tm, rest: &[Tm]| {
            let new = m.out().remake(t, &[&[head], rest].concat());
            m.reduced(new)
        };
        match (self.node(t), self.node(head)) {
            (_, Node::Moved(inner, at)) => {
                let head = self.instantiate(inner, at);
                on(self, head, rest)
            }
            (_, Node::Both(head, _)) => on(self, head, rest),
            (_, Node::Sys(rows)) => {
                let holds = |m: &mut Self, face| match m.node(face) {
                    Node::Eq(r, s) if r == s => true,
                    _ => m.terms.loose(face) == 0 && m.closed(Lenv::NONE, face) == Val::TOP,
                };
                if let Some(row) = rows.iter().find(|row| holds(self, row[0])) {
                    return on(self, row[1], rest);
                }
                let rows = Vec::from_iter(rows.iter().map(|row| [row[0], on(self, row[1], rest)]));
                self.out().mk(Node::Sys(&rows))
            }
            // (these are taken apart only where one of their faces holds)
            (_, Node::VIn([r, .., u, v])) => {
                let mut out = self.out();
                let ends = [Node::Zero, Node::One].map(|end| out.mk(end));
                let [zero, one] = ends.map(|end| out.mk(Node::Eq(r, end)));
                let head = out.mk(Node::Sys(&[[zero, u], [one, v]]));
                drop(out);
                on(self, head, rest)
            }
            (_, Node::Box([r, s, _, cap], sides)) => {
                let mut rows = Vec::from_iter(sides.iter().map(|&[phi, _, u]| [phi, u]));
                rows.push([self.out().mk(Node::Eq(r, s)), cap]);
                let head = self.out().mk(Node::Sys(&rows));
                on(self, head, rest)
            }
            (_, Node::Let(a, x, body)) => {
                let rest = Vec::from_iter(rest.iter().map(|&c| self.shift(c, 1)));
                let (body, name) = (on(self, body, &rest), self.terms.binder(head));
                self.out().let_in(name, a, x, body)
            }
            (Node::App(..), Node::Lam(_, body)) | (Node::ExtApp(..), Node::ExtLam(body)) => {
                let put = |m: &mut Self, x: u32| if x == 0 { rest[0] } else { m.out().var(x - 1) };
                let body = self.substitute(body, &put);
                if rest.len() == 1 {
                    body
                } else {
                    on(self, body, &rest[1..])
                }
            }
            (Node::Proj(_, label), Node::Rec(labels, fields)) => {
                let at = self.terms.labels(labels).iter().position(|&l| l == label);
                at.map_or(t, |k| fields[k])
            }
            (Node::OutS(_), Node::InS(x)) => x,
            _ => t,
        }
    }

    /// A body whose free variables are all given, the outermost first.
    pub fn instantiate(&mut self, body: Tm, with: &[Tm]) -> Tm {
        self.substitute(body, &|_, x| with[with.len() - 1 - x as usize])
    }

    /// A term of depth `from` at depth `to`, each level going to what `f` gives. Where it gives none, only a blank may stand
    /// at the variable, and does not read it.
    pub fn rename(&mut self, t: Tm, from: u32, to: u32, f: &dyn Fn(u32) -> Option<u32>) -> Tm {
        (self.renamed(t, [from, to], f))
            .expect("a renaming has no place for a variable of the term")
    }

    /// The term of this depth with each blank sharing the variables at which it is written out.
    pub fn shared_again(&mut self, t: Tm, depth: u32) -> Tm {
        self.meter.probe();
        let whole = |terms: &Terms, t, _| !terms.hole(t);
        self.rewrite_but(t, whole, &mut |m, t, under| match m.node(t) {
            Node::Blank(_) => {
                Some(m.sharing(t, depth + under, |m, x| m.shared_again(x, depth + under)))
            }
            _ => None,
        })
    }

    /// The term with what `f` gives, where it gives something, for each part and the number of variables bound over it;
    /// elsewhere the children are gone into. A part is asked for once. Blanks are met written out at all their entries.
    pub fn rewrite(&mut self, t: Tm, f: &mut dyn FnMut(&mut Self, Tm, u32) -> Option<Tm>) -> Tm {
        self.rewrite_but(t, |_, _, _| false, f)
    }

    /// The same but for the parts of which `stays` holds.
    fn rewrite_but(&mut self, t: Tm, stays: Stays, f: &mut Rewrites<'_, 'h>) -> Tm {
        let mut done = self.reading.spare.pop().unwrap_or_default();
        let new = self.rewritten(t, 0, stays, f, &mut done);
        done.clear();
        self.reading.spare.push(done);
        new
    }

    fn rewritten(
        &mut self,
        mut t: Tm,
        under: u32,
        stays: Stays,
        f: &mut Rewrites<'_, 'h>,
        done: &mut Exact<1>,
    ) -> Tm {
        if stays(self.terms, t, under) {
            return t;
        }
        let key = [u64::from(t.0) << 32 | u64::from(under)];
        if let known @ 1.. = done.get(key) {
            return Tm(known as u32);
        }
        self.deeper();
        if let Node::Blank(_) = self.node(t) {
            t = self.written_out(t);
        }
        let new = f(self, t, under).unwrap_or_else(|| {
            let from = self.reading.stack.len();
            for (c, more) in self.terms.kids(t) {
                let c = self.rewritten(c, under + more, stays, f, done);
                self.reading.stack.push(c);
            }
            match self.terms.children(t) {
                [] => t,
                _ => {
                    let new = self.of_stack(from, |out, kids| out.remake(t, kids));
                    self.reduced(new)
                }
            }
        });
        done.put(key, new.0.into());
        new
    }
}
