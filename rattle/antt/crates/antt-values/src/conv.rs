// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversion. It is typed, but a type is made only where η asks for it or a variable is bound.
//!
//! Two calls of one definition are first compared by their arguments (an attempt, whose no is never the answer); else
//! the later definition is unfolded. The last premise of a rule is taken up in a loop, and what may still decide
//! after a no waits on a stack of goals.
//!
//! Where a blank stands in the way the host is asked. A pair that must wait answers no and is parked; the places
//! beside it go on if their types do not name it.

use crate::bitset::BitSet;
use crate::blank::Open;
use crate::cube::FIELDS;
use crate::globals::{DataId, DefId};
use crate::hash::Set;
use crate::level::FIRST_BLANK;
use crate::limit::{Limit, limit, narrow};
use crate::machine::{Exact, FEW, Machine};
use crate::read::Ren;
use crate::scope::{Entry, Scope};
use crate::term::{BlankId, Level, Levels, Node, Tm};
use crate::value::*;
use crate::view::Stopped;
use std::cmp::Ordering;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};

/// Attempts on a path beneath one that failed.
const TRIES: u8 = 64;
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
const AT_ONCE: u64 = 64;
/// From so many goals on, not every unfolded pair is remembered.
const MANY: usize = 1 << 12;
/// The room for goals, and for types to make.
const MOST: usize = 1 << 26;
/// The room for binders in a row with which a comparison of function types begins.
const RUN: usize = 32;
/// The work from which a yes, and an attempt's no, is remembered.
const WORTH: [u64; 2] = [8, 8];

/// A table keyed by two words. It forgets all when it is full.
#[derive(Default)]
pub struct Pairs(Exact<2>);

impl Pairs {
    const MOST: usize = 1 << 21;

    #[inline]
    pub fn get(&self, a: Val, b: Val) -> Option<Val> {
        self.0.find([a.0, b.0]).map(Val)
    }

    /// The same of a table that only spares work.
    #[inline]
    fn recall(&self, a: Val, b: Val) -> Option<Val> {
        self.get(a, b).filter(|_| !cfg!(antt_plain_way))
    }

    pub fn put(&mut self, a: Val, b: Val, v: Val) {
        if self.0.len() >= Self::MOST {
            self.0.clear();
        }
        self.0.put([a.0, b.0], v.0);
    }
}

/// Where the type of a judgment is to be had.
#[derive(Clone, Copy)]
pub enum How<'h> {
    Given(Val),
    /// the domain at argument k of an application or a constant
    Arg(Val, u32),
    /// entry k of a telescope of the type, at these entries
    Entry(Ty, u32, u32, Run<'h>),
    /// what is left of the function type after these arguments
    Cod(Ty, Run<'h>),
    /// of the entries at this level of two values of a blank
    Place(Val, Val, u32),
}

/// A place in `State::types_to_make`.
#[derive(Clone, Copy, PartialEq)]
pub struct Ty(pub u32);

/// The two sides are types.
pub const SORT: Ty = Ty(u32::MAX);

#[derive(Clone, Copy)]
pub struct Cx {
    /// no variable in hand has this level or a greater one
    pub depth: u32,
    /// the flags of the dimension and cofibration variables in hand
    used: u32,
    /// how many solutions there were when `tries` was whole
    since: u32,
    tries: u8,
    /// inside an attempt
    flex: bool,
    /// nothing is solved or parked: the sides are compared as they stand
    dry: bool,
    /// beneath two calls that were unfolded for want of a blank: the first wait ends the comparison
    stops: bool,
    /// at a horizon (lib.rs): nothing is put off for its cost
    pub late: bool,
    /// names what the host may do
    stage: u32,
    /// the number of the binders that this comparison opens, if it may keep something
    opens: u32,
    /// a place that may solve what is wanted here is still to come
    ahead: bool,
    /// the kernel will make the same comparison
    leave: bool,
}

impl Cx {
    /// Nothing will be computed with what rests on the pair in hand.
    fn leaves(self) -> bool {
        self.leave && !self.dry && !self.ahead
    }

    fn attempt(self, tries: u8) -> Cx {
        let (flex, dry) = (true, true);
        Cx {
            flex,
            dry,
            tries,
            ..self
        }
    }
}

#[derive(Clone, Copy)]
pub struct Judgment {
    pub cx: Cx,
    ty: Ty,
    pub a: Val,
    pub b: Val,
    /// the sides as the comparison met them
    pub met: [Val; 2],
    /// the type has been looked at, and η does not act yet
    looked: bool,
    /// how often the sides have been unfolded side by side, and from when on their head forms are tried again
    layers: u32,
    wait: u32,
    /// `as_functions` has not decided these sides
    asked: bool,
    /// how often an attempt on these sides has been given up
    given_up: u32,
    /// the sides have one type only if a place holds that waits
    behind: bool,
}

impl Judgment {
    /// The sides are types.
    pub fn types(self) -> bool {
        self.ty == SORT
    }
}

fn judge(cx: Cx, ty: Ty, a: Val, b: Val) -> Step {
    Next(judgment(cx, ty, a, b))
}

fn judgment(cx: Cx, ty: Ty, a: Val, b: Val) -> Judgment {
    let (looked, layers, wait, asked, given_up) = (false, 0, 0, false, 0);
    Judgment {
        cx,
        ty,
        a,
        b,
        met: [a, b],
        looked,
        layers,
        wait,
        asked,
        given_up,
        behind: false,
    }
}

enum Step {
    Done(bool),
    Next(Judgment),
}
use Step::*;

#[derive(Clone, Copy, PartialEq)]
enum Then {
    Nothing,
    /// the sides are stuck, and η may still make them equal
    Eta,
    Unfold,
    /// the same after the arguments of two fields that are equal as functions
    Layer,
    /// the sides were unfolded for want of a blank, and wait folded if something beneath waits
    Fold,
}

/// What a comparison may wait for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum On {
    Blank(BlankId),
    /// a level blank, by its parameter
    Level(u32),
}

impl On {
    fn word(self) -> Val {
        match self {
            On::Blank(b) => Val::nat(u64::from(b.0) << 1),
            On::Level(l) => Val::nat(u64::from(l) << 1 | 1),
        }
    }

    fn of(word: Val) -> On {
        match word.0 >> 1 {
            n if n & 1 == 0 => On::Blank(BlankId((n >> 1) as u32)),
            n => On::Level((n >> 1) as u32),
        }
    }
}

/// A comparison that waits. With no type the sides are types.
#[derive(Clone, Copy)]
pub struct Pair {
    pub depth: u32,
    pub ty: Val,
    pub a: Val,
    pub b: Val,
    /// the host's word for the reason
    pub why: u8,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Answer {
    Holds,
    Waits,
    Differs,
}
use Answer::*;

/// The reasons that conversion gives itself; the host's lie above.
pub const TYPE_NOT_KNOWN: u8 = 0;
pub const LEVELS_APART: u8 = 1;

/// What the host says of a pair in which a blank heads or blocks a side.
pub enum Said {
    Is(bool),
    /// for what it has noted, for this reason
    Waits(u8),
    /// these are compared in its place
    Again(Val, Val),
    Eta,
    /// as conversion goes on by itself
    GoesOn,
}

/// Whoever compares values in which blanks may stand.
pub trait Host<'h>: Sized {
    fn machine(&self) -> &Machine<'h>;
    fn machine_mut(&mut self) -> &mut Machine<'h>;
    fn blank(conv: &mut Conv<'_, 'h, Self>, it: Judgment) -> Said;
    /// Two levels that differ, one of them open. If the equation waits, the host keeps it.
    fn levels(&mut self, l: Level, m: Level) -> Answer;
    fn park(&mut self, pair: Pair, on: &[On]);
    /// Runs what solutions have let through. No: something of it failed, and the comparison is given up.
    fn catch_up(&mut self) -> bool;
    /// Of a pair with nothing open that may be left to the kernel: whether it is to be compared all the same.
    fn keeps(conv: &mut Conv<'_, 'h, Self>, it: Judgment) -> bool;
    /// The kernel's word on the comparison in hand, which is long and has nothing open. None: it is to be made here.
    /// `share`: the work that the question may take to read; `None` if that was too little.
    fn judges(&mut self, share: &mut Option<u64>) -> Option<bool>;
    /// No, if that is seen at once.
    fn may_judge(&mut self) -> bool;
    /// A tactic would choose it, if it were left open.
    fn would_be_chosen(&self, _: BlankId) -> bool {
        false
    }
    /// No later stage will take up what waits.
    fn is_last(&self) -> bool {
        false
    }
    /// See [`Conv::look`].
    fn types_first(_: &mut Conv<'_, 'h, Self>, _: Judgment) {}
    /// Two calls of one definition have met, and an argument may be an open blank.
    fn calls_have_met(&mut self, _depth: u32, _both: [Val; 2]) {}
}

/// With no host a blank is compared as it stands.
impl<'h> Host<'h> for Machine<'h> {
    fn machine(&self) -> &Machine<'h> {
        self
    }
    fn machine_mut(&mut self) -> &mut Machine<'h> {
        self
    }
    fn blank(_: &mut Conv<'_, 'h, Self>, _: Judgment) -> Said {
        unreachable!()
    }
    fn levels(&mut self, _: Level, _: Level) -> Answer {
        unreachable!()
    }
    fn park(&mut self, _: Pair, _: &[On]) {
        unreachable!()
    }
    fn catch_up(&mut self) -> bool {
        unreachable!()
    }
    fn keeps(_: &mut Conv<'_, 'h, Self>, _: Judgment) -> bool {
        unreachable!()
    }
    fn judges(&mut self, _: &mut Option<u64>) -> Option<bool> {
        unreachable!()
    }
    fn may_judge(&mut self) -> bool {
        unreachable!()
    }
}

pub struct Conv<'a, 'h, H> {
    pub host: &'a mut H,
    heap: PhantomData<&'h ()>,
}

impl<'h, H: Host<'h>> Deref for Conv<'_, 'h, H> {
    type Target = Machine<'h>;
    #[inline(always)]
    fn deref(&self) -> &Machine<'h> {
        self.host.machine()
    }
}

impl<'h, H: Host<'h>> DerefMut for Conv<'_, 'h, H> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Machine<'h> {
        self.host.machine_mut()
    }
}

/// What a no means.
#[derive(Clone, Copy, PartialEq, Default)]
enum Wait {
    #[default]
    Not,
    /// the pair holds when what was parked beneath it holds
    Parts,
    /// the pair is to be parked in the place of that
    Whole,
}

/// What becomes of a goal, whatever is under way above it.
#[derive(Clone, Copy, PartialEq)]
enum Cut {
    Holds,
    /// its type may come to have one element
    Stands(BlankId),
    Eta,
    /// its attempt is given up
    GivesUp,
    /// the comparison is given up
    All,
    /// it is put off, since it costs much and something in it is open
    Dear,
    /// it is long, and nothing in it is open
    Long,
}

/// Does conversion tell the elements of a type apart, now and under every solution?
#[derive(Clone, Copy, PartialEq)]
pub enum Reads {
    Yes,
    /// it has one element
    One,
    /// it has one at most, and η gives none: an empty type stands in it
    AtMostOne,
    Open(BlankId),
    /// that shows only under η
    Other,
}

/// A judgment that holds if the one in hand does, and what to do if that one fails.
#[derive(Clone, Copy)]
struct Goal {
    /// an attempt on its sides has failed
    failed: bool,
    it: Judgment,
    then: Then,
    work: u64,
    judged: u64,
    from: Marks,
}

/// How long `met` and `parked` were, and the counts of `owed` and `passed`.
#[derive(Clone, Copy)]
struct Marks {
    met: u32,
    parked: u32,
    owed: u32,
    passed: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct Mark(
    [usize; 6],
    Marks,
    (usize, u64),
    ([Val; 2], u64),
    (bool, u64, usize),
    Option<(usize, Cut)>,
);

/// How many formers a look for a type's one element goes through.
const FORMERS: u32 = 256;
const UNTYPED: Val = Val(1);
/// A mark on a yes that is kept: nothing was solved for it, and it passed over a blank at a type with one element, so a comparison
/// that may solve has to be made anew.
const PASSED: u64 = 4;
/// The same: it may rest on an empty type.
const EMPTY: u64 = 8;
/// The work that a look at a type may take where it may turn out not to be needed.
const GLANCE: u64 = 1 << 12;
/// The work after which an attempt is given up, if it has been so often before.
fn patience(given_up: u32) -> u64 {
    GLANCE << (2 * given_up).min(40)
}

/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: soon if the sides are
/// closed, later if not, since these may meet above what the head forms would open.
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
/// The work that a comparison in which something is open may take at first while the text is read. Two fields get as much
/// to be found equal as functions, and two sides that took as much are kept in the tables.
const SHARE: u64 = 1 << 16;
/// The work after which a comparison with nothing open is asked of the kernel.
const LONG: u64 = 1 << 19;
/// The same of how deep one of its steps nests.
const DEEP: u32 = 100_000;
/// Of a long comparison, this many first goals are remembered.
const FRONT: usize = 64;
/// The work that a first trial of head forms may take.
const TRIAL: u64 = 1 << 14;

#[derive(Default)]
pub struct State<'h> {
    /// the attempt of the goal on top has been given up
    gave_up: bool,
    /// fields of calls that were met applied: the application, or ⊥ once they have been tried as functions
    applied: Pairs,
    /// what `principal_of` found under many frames
    pub(crate) heads: Pairs,
    /// after a trial that was cut short: the work before which none begins, and the least that the next may take
    trials: (u64, u64),
    /// the outermost attempt's goal, and the work at which it is given up
    attempt: (usize, u64),
    /// for words: the blanks without which the comparisons under way have gone on
    pub(crate) lacking: Vec<crate::blank::Lacked>,
    /// the types of neutrals that wait
    pub types: Pairs,
    /// what `greatest_atom` found
    pub atoms: Pairs,
    /// what `ground` found
    pub grounds: Pairs,
    /// `ground` computes what it meets; the work from which it may again, and how much it may take
    pub grounding: bool,
    pub trees: (u64, u64),
    /// what `clauses` found
    pub clauses: Pairs,
    /// of record types, whether they were seen to have one element
    units: Pairs,
    /// what `descend` came to
    landed: Pairs,
    /// equal values; 1 if the comparison read the type, and then `typed` has the second with that type
    yes: Pairs,
    typed: Pairs,
    /// values that were found different; 1 if an attempt found that
    no: Pairs,
    /// stuck values that congruence does not make equal; 1 if an attempt found that
    apart: Pairs,
    types_to_make: Vec<(How<'h>, Val)>,
    goals: Vec<Goal>,
    /// the goals below this place are not at a type that is seen to have one element
    looked: usize,
    /// the goals below this place imply the congruences under way
    read: usize,
    cut: Option<(usize, Cut)>,
    judged: u64,
    /// of types, what `reads` found
    reading: Pairs,
    /// the comparison in hand, and the work at which it is put off; what each may take the next time
    walk: ([Val; 2], u64),
    /// nothing of it is put off any more; the work at which it is long; the place of its first goal
    long: (bool, u64, usize),
    /// pairs that are equal if the long comparison holds
    follows: Vec<[Val; 3]>,
    shares: Pairs,
    /// pairs that waited, until the next solution
    waited: Pairs,
    /// what `forced_of` found
    pub(crate) forced: Pairs,
    /// the open blanks and levels on which the answer in hand rests
    met: Vec<On>,
    /// each with its part of `met`
    parked: Vec<(Pair, u32, u32)>,
    /// where `met_once` last ran, ascending, with the size that it left
    once: Vec<(u32, usize)>,
    wait: Wait,
    why: u8,
    /// the places of the layer that waited last which have not held; and that layer's pair, with the right side as it is parked
    unheld: Vec<usize>,
    rest: [Val; 3],
    /// how many level equations were handed to the host
    owed: u32,
    /// how often a comparison that solves nothing has passed over a blank at a type with one element
    passed: u32,
    /// an empty type has been met, here or perhaps by the kernel, so a yes or a no may rest on how its elements were compared
    passed_empty: bool,
    /// For messages: a stop is noted only if at most this many allowances are running.
    listens: u32,
    /// the work spent at the last stop that was noted, and the two calls that were being compared then
    unfinished: (u64, Option<Unfinished>),
    /// the goals that are on their other road, each with its place among the others
    roads: Vec<(usize, Goal)>,
}

/// Two calls of one definition whose arguments were not found equal.
#[derive(Clone, Copy)]
pub struct Unfinished {
    pub depth: u32,
    pub calls: [Val; 2],
}

impl State<'_> {
    pub fn reset(&mut self) {
        for table in [
            &mut self.types,
            &mut self.atoms,
            &mut self.forced,
            &mut self.grounds,
            &mut self.clauses,
            &mut self.landed,
            &mut self.heads,
            &mut self.applied,
            &mut self.units,
            &mut self.yes,
            &mut self.typed,
            &mut self.no,
            &mut self.apart,
            &mut self.reading,
            &mut self.waited,
            &mut self.shares,
        ] {
            table.0.clear();
        }
        (self.grounding, self.trees, self.passed_empty) = (false, (0, 0), false);
        self.types_to_make.clear();
        self.types_to_make.shrink_to(FEW);
        self.lacking.clear();
        self.goals.clear();
        self.goals.shrink_to(FEW);
        self.met.clear();
        self.met.shrink_to(FEW);
        self.parked.clear();
        self.parked.shrink_to(FEW);
        self.once.clear();
        self.once.shrink_to(FEW);
        (self.looked, self.read, self.cut, self.wait) = (0, 0, None, Wait::Not);
        (self.gave_up, self.trials) = (false, (0, 0));
        self.walk = ([Val::NONE; 2], u64::MAX);
        (self.listens, self.unfinished) = Default::default();
        self.roads.clear();
    }

    pub(crate) fn words(&self) -> usize {
        let some = [
            &self.types,
            &self.yes,
            &self.no,
            &self.apart,
            &self.typed,
            &self.waited,
        ];
        // (a list that grows holds up to three times its length)
        let lists = size_of_val(&self.goals[..]) + size_of_val(&self.types_to_make[..]);
        some.iter().map(|it| it.0.words()).sum::<usize>() + 3 * lists / 8
    }

    fn back_to(&mut self, from: Marks) {
        self.met.truncate(from.met as usize);
        self.parked.truncate(from.parked as usize);
        while self.once.pop_if(|it| it.0 >= from.met).is_some() {}
        (self.wait, self.rest) = (Wait::Not, Default::default());
    }

    pub(crate) fn mark(&self) -> Mark {
        let places = [
            self.types_to_make.len(),
            self.goals.len(),
            self.looked,
            self.read,
            self.roads.len(),
            self.lacking.len(),
        ];
        let (attempt, walk, long) = (self.attempt, self.walk, self.long);
        Mark(places, self.marks(), attempt, walk, long, self.cut)
    }

    /// After a comparison that was cut short.
    pub(crate) fn cut_to(&mut self, Mark(places, marks, attempt, walk, long, cut): Mark) {
        let [types, goals, looked, read, roads, lacking] = places;
        self.roads.truncate(roads);
        self.lacking.truncate(lacking);
        (self.attempt, self.walk, self.long) = (attempt, walk, long);
        self.types_to_make.truncate(types);
        self.goals.truncate(goals);
        (self.looked, self.read, self.cut) = (looked, read, cut);
        self.back_to(marks);
    }

    /// Each once.
    fn met_since(&self, from: Marks) -> Vec<Val> {
        let mut all = Vec::from_iter(self.met[from.met as usize..].iter().map(|on| on.word()));
        all.sort_unstable_by_key(|it| it.0);
        all.dedup();
        all
    }

    /// Drops repeats from a long list of what was met since `from`. Each parked pair keeps the first of each entry in its own range.
    fn met_once(&mut self, from: Marks) {
        if self.met.len() <= from.met as usize + RUN {
            return;
        }
        // (again only when it has doubled, so that nothing is written more than a few times)
        let size = |it: &Self| it.met.len() + it.parked.len() - (from.met + from.parked) as usize;
        let mut done = 0;
        while let Some(it) = self.once.pop_if(|it| it.0 >= from.met) {
            done = done.max(it.1);
        }
        if size(self) < 2 * done {
            return self.once.push((from.met, done.min(size(self))));
        }
        let all = self.met.split_off(from.met as usize);
        let part = |a: u32, b: u32| all[(a - from.met) as usize..(b - from.met) as usize].iter();
        let (mut seen, mut at) = (Set::default(), from.met);
        for (_, first, end) in &mut self.parked[from.parked as usize..] {
            assert!(at <= *first && *first <= *end);
            (self.met).extend(part(at, *first).filter(|on| seen.insert(on.word())));
            let (its, mut own) = (part(*first, *end), Set::default());
            (at, *first) = (*end, self.met.len() as u32);
            seen.extend(its.clone().map(|on| on.word()));
            self.met.extend(its.filter(|on| own.insert(on.word())));
            *end = self.met.len() as u32;
        }
        let rest = part(at, from.met + all.len() as u32);
        self.met.extend(rest.filter(|on| seen.insert(on.word())));
        self.once.push((from.met, size(self)));
    }

    fn fewer_goals(&mut self) {
        self.looked = self.looked.min(self.goals.len());
        self.read = self.read.min(self.goals.len());
    }

    fn marks(&self) -> Marks {
        Marks {
            met: narrow(self.met.len()),
            parked: self.parked.len() as u32,
            owed: self.owed,
            passed: self.passed,
        }
    }
}

#[inline(always)]
fn same(a: Val, b: Val) -> bool {
    a == b
}

fn is_frame(kind: Kind) -> bool {
    kind.tag() == Tag::Flex
}

impl<'h> Machine<'h> {
    /// `a ≡ b : ty` as they stand, where every variable in hand has a level below `depth`.
    pub fn conv(&mut self, depth: usize, ty: Val, a: Val, b: Val) -> bool {
        same(a, b) || Conv::new(self).ask(depth as u32, [ty, a, b]).is_ok()
    }

    /// For a comparison of these as they stand.
    pub fn outermost(&self, depth: u32, all: [Val; 3]) -> Cx {
        Cx {
            depth,
            used: all.iter().fold(0, |used, v| used | v.flags()) as u32,
            since: self.moves(),
            tries: TRIES,
            flex: false,
            dry: true,
            stops: false,
            late: false,
            stage: 0,
            opens: 0,
            ahead: false,
            leave: false,
        }
    }

    /// The same; none, if it is long.
    pub fn conv_unless_long(&mut self, depth: usize, [ty, a, b]: [Val; 3]) -> Option<bool> {
        let most = self.meter.nests_no_more_than(DEEP);
        let lowered = (self.meter.mark().1 / 3).saturating_add(DEEP) < most;
        let found = self.catch(|m| m.within(LONG, |m| m.conv(depth, ty, a, b)));
        self.meter.nests_at_most(most);
        match found {
            Err(Stopped::Limit(Limit::Nesting)) if lowered => None,
            found => found.unwrap_or_else(|stopped| stopped.go_on()),
        }
    }

    /// As types, pretypes or binder sorts.
    pub fn conv_ty(&mut self, depth: usize, a: Val, b: Val) -> bool {
        self.conv(depth, Val::NONE, a, b)
    }

    /// `env` is on top of the stack; the caller puts `sp` back.
    pub fn conv_tele(
        &mut self,
        depth: usize,
        mut env: Env,
        tele: &[Tm],
        a: Run<'h>,
        b: Run<'h>,
    ) -> bool {
        tele.iter()
            .zip(a.iter().zip(b.iter()))
            .all(|(&ty, (x, y))| {
                let ok = same(x, y) || {
                    let ty = self.later(env, ty);
                    self.conv(depth, ty, x, y)
                };
                env = self.bind(env, x);
                ok
            })
    }

    pub fn will_make(&mut self, how: How<'h>) -> Ty {
        self.conv.types_to_make.push((how, Val::NONE));
        Ty(self.conv.types_to_make.len() as u32 - 1)
    }

    /// The head form of the type.
    pub fn made(&mut self, ty: Ty) -> Val {
        // (terms may be asked of at no type)
        let Some(&(how, known)) = self.conv.types_to_make.get(ty.0 as usize) else {
            return Val::NONE;
        };
        if known != Val::NONE {
            return self.force(known);
        }
        let v = self.folded(how);
        let v = self.force(v);
        self.conv.types_to_make[ty.0 as usize].1 = v;
        v
    }

    /// The same if a few unfoldings give it; else a type that waits.
    pub fn glance(&mut self, ty: Ty) -> Val {
        let (how, known) = self.conv.types_to_make[ty.0 as usize];
        if known != Val::NONE {
            return self.peek(known);
        }
        let v = self.folded(how);
        let v = self.cheaply(v);
        if !v.waits() {
            self.conv.types_to_make[ty.0 as usize].1 = v;
        }
        v
    }

    /// The head form of a type, if it is cheap.
    fn cheaply(&mut self, ty: Val) -> Val {
        let ty = self.peek(ty);
        if !ty.waits() || self.cell(ty) == Val::NONE && self.conv.units.get(ty, ty).is_some() {
            return ty;
        }
        self.trial(GLANCE, |m| m.force(ty)).unwrap_or_else(|| {
            self.conv.units.put(ty, ty, Val::BOT);
            ty
        })
    }

    pub fn a_few_steps(&mut self, mut v: Val) -> Val {
        for _ in 0..16 {
            v = match self.head_call(v) {
                (Some(_), _) => self.step(v),
                _ => break,
            };
            v = self.open(v);
        }
        v
    }

    fn folded(&mut self, how: How<'h>) -> Val {
        self.meter.probe();
        let v = match how {
            How::Given(v) => v,
            How::Arg(f, k) => {
                let (ty, args) = self.function(f);
                self.along(ty, args.to(k as usize), true)
            }
            How::Entry(of, which, k, entries) => {
                let of = self.made(of);
                let of = self.force(of);
                if of == Val::NONE || of.neutral() {
                    return of;
                }
                self.entry_type(of, which, k as usize, |_, j| entries.get(j))
            }
            How::Place(a, b, level) => {
                let [x, y] = [a, b].map(|v| self.at_level(self.place_of(v), level));
                match [x, y]
                    .map(|v| self.open(v))
                    .into_iter()
                    .find(|v| v.neutral())
                {
                    Some(neutral) => self.type_of(neutral),
                    None => self.type_of_place(a, level),
                }
            }
            How::Cod(pi, xs) => {
                let pi = self.made(pi);
                self.along(pi, xs, false)
            }
        };
        self.open(v)
    }

    fn next(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> Step {
        let ty = self.will_make(how);
        judge(cx, ty, a, b)
    }

    fn wait(&mut self, it: Judgment, then: Then) {
        if self.conv.goals.len().max(self.conv.types_to_make.len()) >= MOST {
            limit(Limit::Rows)
        }
        if self.conv.goals.len() % (1 << 16) == (1 << 16) - 1 {
            self.weigh();
        }
        let (work, judged, from) = (self.meter.spent(), self.conv.judged, self.conv.marks());
        self.conv.goals.push(Goal {
            failed: false,
            it,
            then,
            work,
            judged,
            from,
        });
    }

    fn waits(&mut self, how: Wait) -> Step {
        self.conv.wait = how;
        Done(false)
    }

    /// The pair waits for what was met since, in the place of what was parked since.
    fn park(&mut self, j: Judgment, from: Marks) {
        let ty = match j.ty {
            SORT => Val::NONE,
            _ => match self.conv.types_to_make[j.ty.0 as usize] {
                (how, Val::NONE) => self.folded(how),
                (_, known) => known,
            },
        };
        // (where a blank hides the type, what stands around it is parked)
        if ty == Val::NONE && j.ty != SORT {
            return self.conv.wait = Wait::Whole;
        }
        let conv = &mut self.conv;
        let (depth, why, rest) = (j.cx.depth, conv.why, std::mem::take(&mut conv.rest));
        let pair = Pair {
            depth,
            ty,
            a: j.a,
            b: if rest[..2] == [j.a, j.b] {
                rest[2]
            } else {
                j.b
            },
            why,
        };
        conv.parked.truncate(from.parked as usize);
        conv.parked.push((pair, from.met, conv.met.len() as u32));
        conv.wait = Wait::Parts;
    }

    fn must_wait(&mut self, j: Judgment, from: Marks, why: u8) -> Step {
        if !self.implied() {
            return Done(false);
        }
        (self.conv.why, self.conv.wait) = (why, Wait::Whole);
        if !j.cx.stops {
            self.park(j, from);
        }
        Done(false)
    }

    /// Names all on which it turns whether a pair waits.
    fn now(&mut self, cx: Cx) -> Val {
        let [blanks, levels] = self.frozen_below();
        self.mk_tuple([self.moves(), blanks, levels, cx.stage].map(|n| Val::nat(n.into())))
    }

    /// Work with a bound of its own, which is not taken from the share of the comparison in hand.
    pub fn within_its_own<T>(
        &mut self,
        units: u64,
        work: impl FnOnce(&mut Self) -> T,
    ) -> Option<T> {
        let (until, before) = (
            std::mem::replace(&mut self.conv.walk.1, u64::MAX),
            self.meter.spent(),
        );
        let it = self.within(units, work);
        self.conv.walk.1 = until.saturating_add(self.meter.spent() - before);
        it
    }

    /// The parts of two types, through records and function types, that name no earlier part and are stuck on both sides.
    pub fn stuck_parts(&mut self, whole: Judgment, found: &mut Vec<Judgment>) {
        let mut todo = vec![whole];
        while let Some(j) = todo.pop() {
            if self.open_in(j.a).max(self.open_in(j.b)) != Open::Terms {
                continue;
            }
            let (mut cx, [a, b], from) = (j.cx, j.met.map(|v| self.force(v)), todo.len());
            let mut part = |cx, a, b| todo.push(judgment(cx, SORT, a, b));
            match [a, b].map(|v| self.kind_of(v)) {
                [Some(Kind::RecTy), Some(Kind::RecTy)] if self.labels(a) == self.labels(b) => {
                    let (mut earlier, mut places) = (Vec::new(), Vec::new());
                    for (k, &field) in self.tele(b, FIELDS).iter().enumerate() {
                        let p = self.entry_type(a, FIELDS, k, |_, j| earlier[j]);
                        if !self.names_one(field, (0, k), &places) {
                            part(cx, p, self.entry_type(b, FIELDS, k, |_, j| earlier[j]));
                        }
                        earlier.push(self.bound(&mut cx, p));
                        places.push(k);
                    }
                }
                [Some(Kind::Pi), Some(Kind::Pi)] => {
                    let [Some(_), Some((_, cod))] = [a, b].map(|v| self.plain_pi(self.text_in(v)))
                    else {
                        continue;
                    };
                    let dom = self.pi_dom(a);
                    part(cx, dom, self.pi_dom(b));
                    if !self.names_one(cod, (0, 1), &[0]) {
                        let x = self.bound(&mut cx, dom);
                        part(cx, self.pi_cod(a, x), self.pi_cod(b, x));
                    }
                }
                _ if a.stuck() && b.stuck() => found.push(Judgment { a, b, ..j }),
                _ => {}
            }
            todo[from..].reverse();
        }
    }

    /// The answer in hand rests on this.
    pub fn note(&mut self, on: On) {
        self.conv.met.push(on);
    }

    /// The head form of the type at which the sides are compared; none if they are types.
    pub fn type_of_pair(&mut self, j: Judgment) -> Option<Val> {
        (j.ty != SORT).then(|| self.made(j.ty))
    }

    pub fn is_open(&self, on: On) -> bool {
        match on {
            On::Blank(b) => self.is_wanted(b),
            On::Level(p) => self.level_is_open(p),
        }
    }

    /// Before a blank is solved or waited for: does each congruence under way follow from its pair?
    fn implied(&mut self) -> bool {
        self.implied_but(None, false).is_some()
    }

    /// The same for a pair that may be solved. If its type has one element at most, any solution serves, so goals at such types
    /// are passed over; so they are for `any` pair. Gives the first of them.
    fn implied_but(&mut self, pair: Option<Judgment>, any: bool) -> Option<Option<usize>> {
        self.conv.cut.is_none().then_some(())?;
        let (mut k, mut passed) = (self.conv.read, None);
        while let Some(&Goal { it, then, .. }) = self.conv.goals.get(k) {
            if then == Then::Eta && it.ty != SORT {
                let ty = self.made(it.ty);
                let free = |m: &mut Self| {
                    let own = pair.and_then(|j| Some((j.cx, m.type_of_pair(j)?)));
                    own.is_some_and(|(cx, ty)| m.reads(cx, ty) == Reads::AtMostOne)
                };
                let cut = match self.reads(it.cx, ty) {
                    Reads::Yes => None,
                    Reads::AtMostOne if any || passed.is_some() || free(self) => {
                        passed = passed.or(Some(k));
                        None
                    }
                    Reads::One | Reads::AtMostOne => Some(Cut::Holds),
                    Reads::Open(on) => Some(Cut::Stands(on)),
                    Reads::Other => Some(Cut::Eta),
                };
                if let Some(cut) = cut {
                    self.conv.cut = Some(passed.map_or((k, cut), |first| (first, Cut::Holds)));
                    return None;
                }
            }
            k += 1;
            self.conv.read = passed.unwrap_or(k);
        }
        Some(passed)
    }

    /// Of a type whose variables have levels below `depth`.
    pub fn is_read(&mut self, depth: u32, ty: Val) -> Reads {
        self.reads(self.outermost(depth, [ty; 3]), ty)
    }

    fn reads(&mut self, mut cx: Cx, ty: Val) -> Reads {
        self.meter.probe();
        let ty = self.force(ty);
        self.deeper();
        match self.kind_of(ty) {
            None if matches!(ty.as_imm(), Some((Imm::Type, _))) => Reads::Yes,
            Some(Kind::Data) if self.has_equal_elements(ty) => Reads::AtMostOne,
            Some(Kind::Data) => Reads::Yes,
            _ if ty.stuck() => match self.blocker(ty) {
                Some(b) => Reads::Open(b),
                None => Reads::Yes,
            },
            Some(Kind::Sub) if self.part(ty, 1) == Val::TOP => Reads::One,
            Some(Kind::Sub) => self.reads(cx, self.part(ty, 0)),
            Some(Kind::RecTy | Kind::Record) => {
                let way = self.way_at(ty);
                if let Some(known) = self.conv.reading.recall(ty, way) {
                    return match known {
                        Val::TOP => Reads::Yes,
                        Val::BOT => Reads::One,
                        _ => Reads::AtMostOne,
                    };
                }
                let now = u64::from(self.moves()) << 1 | u64::from(way != ty);
                let now = Val::nat(now);
                if let Some(known) = self.conv.reading.recall(ty, now) {
                    let on = (known.0 >> 1).checked_sub(1);
                    return on.map_or(Reads::Other, |b| Reads::Open(BlankId(b as u32)));
                }
                let (mut earlier, mut all) = (Vec::new(), Reads::One);
                for k in 0..self.tele(ty, FIELDS).len() {
                    let field = self.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                    earlier.push(self.bound(&mut cx, field));
                    match self.reads(cx, field) {
                        Reads::One => {}
                        Reads::AtMostOne if all != Reads::One => {}
                        Reads::Other if matches!(all, Reads::Open(_)) => {}
                        it => all = it,
                    }
                    if all == Reads::Yes {
                        break;
                    }
                }
                match all {
                    Reads::Yes => self.conv.reading.put(ty, way, Val::TOP),
                    Reads::One => self.conv.reading.put(ty, way, Val::BOT),
                    Reads::AtMostOne => self.conv.reading.put(ty, way, Val::STAR),
                    Reads::Other => self.conv.reading.put(ty, now, Val::nat(0)),
                    Reads::Open(b) => self.conv.reading.put(ty, now, Val::nat(u64::from(b.0) + 1)),
                }
                all
            }
            Some(Kind::Ext) => {
                let dims = self.bound_dims(&mut cx, ty);
                let faces = self.boundary(ty, dims);
                if Self::live(faces).is_some() {
                    return Reads::One;
                }
                let family = self.family(ty, dims);
                self.reads(cx, family)
            }
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                    let mut clauses = self.clauses(self.part(dom, 0));
                    let each = |all, s| {
                        let there = self.subst(ty, s);
                        let cod = self.pi_cod(there, Val::STAR);
                        match self.reads(cx, cod) {
                            Reads::One => Some(all),
                            it => (it == Reads::AtMostOne).then_some(it),
                        }
                    };
                    return clauses.try_fold(Reads::One, each).unwrap_or(Reads::Other);
                }
                let x = self.bound(&mut cx, dom);
                let cod = self.pi_cod(ty, x);
                self.reads(cx, cod)
            }
            _ => Reads::Other,
        }
    }

    /// A no, for good or until the next solution.
    fn refuted(&mut self, j: Judgment, from: Marks) -> Option<Val> {
        let spelled = self.reads_empty_types && self.conv.passed_empty;
        let flex = Val::nat(u64::from(j.cx.flex) | u64::from(spelled) << 1);
        let met = from.met as usize;
        if self.conv.met.len() == met {
            return Some(flex);
        }
        let front = [flex, Val::nat(self.moves().into())];
        let on = self.conv.met_since(from);
        j.cx.dry.then(|| self.mk_tuple(front.into_iter().chain(on)))
    }

    fn still_refuted(&mut self, cx: Cx, known: Option<Val>) -> bool {
        // (bit 0: by an attempt; bit 1: by spelling)
        let way = u64::from(cx.flex) | u64::from(self.reads_empty_types) << 1;
        let holds = |it: Val| it.as_nat().is_some_and(|it| it & !way == 0);
        let Some(open) = known.filter(|it| it.tag() != Tag::Nat) else {
            return known.is_some_and(holds);
        };
        let open = self.parts(open);
        let still = cx.dry && holds(open.get(0)) && open.get(1) == Val::nat(self.moves().into());
        if still {
            self.conv.met.extend(open.from(2).iter().map(On::of));
        }
        still
    }

    /// The type that the entry at this level has where a blank's value stands.
    pub fn type_of_place(&mut self, blank: Val, level: u32) -> Val {
        let (own, at) = (self.row(BlankId(self.aux(blank))).cx, self.place_of(blank));
        let (outer, ty) = (self.outer(own, level), self.type_at(own, level));
        let ty = self.folded_reading(&Ren::bare(outer), ty, Val::NONE);
        let list = self.cut(at.list, level);
        self.eval_in(Scope { list, ..at }, ty)
    }

    /// One solution at two places, or one function that keeps its type at two lists of arguments, which are soon seen to be equal.
    fn one_instance(&mut self, depth: u32, [a, b]: [Val; 2]) -> bool {
        let equal = |m: &mut Self, ty: &dyn Fn(&mut Self) -> Val, x, y| {
            x == y || {
                let ty = ty(m);
                m.conv(depth as usize, ty, x, y)
            }
        };
        if let (Some((f, xs)), Some((g, ys))) = (self.as_applied(a), self.as_applied(b)) {
            let each = |m: &mut Self, k| {
                let dom = |m: &mut Self| m.along(m.part(f, 1), xs.to(k), true);
                equal(m, &dom, xs.get(k), ys.get(k))
            };
            return (f, xs.len()) == (g, ys.len())
                && self.within(GLANCE, |m| (0..xs.len()).all(|k| each(m, k))) == Some(true);
        }
        let (Some((id, x)), Some((other, y))) = (self.away(a), self.away(b)) else {
            return false;
        };
        (id, x.lv) == (other, y.lv) && {
            let (named, own) = (self.may_name(id), self.row(id).cx);
            let from = self.count(self.common(x.list, y.list));
            let [xs, ys] = [x, y].map(|it| self.placed(id, it.list, from));
            let mut passed = Vec::new();
            let mut each = |m: &mut Self, ((l, x), (_, y)): ((u32, Val), (u32, Val))| {
                if x == y || !named(l) {
                    passed.extend((x != y).then_some(l as usize));
                    return true;
                }
                let rests = |m: &mut Self| {
                    let (outer, ty) = (m.outer(own, l), m.type_at(own, l));
                    let ty = m.folded_reading(&crate::read::Ren::bare(outer), ty, Val::NONE);
                    m.names_one(ty, (0, l as usize), &passed)
                };
                m.entry_at(own, l) == Entry::Var
                    && (passed.is_empty() || !rests(m))
                    && equal(m, &|m| m.type_of_place(a, l), x, y)
            };
            self.within(GLANCE, |m| xs.into_iter().zip(ys).all(|it| each(m, it))) == Some(true)
        }
    }

    /// Equal as they stand, or an open blank stands in them.
    pub(crate) fn levels_may_meet(&mut self, x: Levels, y: Levels) -> bool {
        let both = self.terms.levels(x).iter().zip(self.terms.levels(y));
        x == y
            || both.into_iter().all(|(&l, &m)| {
                let (l, m) = (self.solved_level(l), self.solved_level(m));
                l == m || self.terms.level_scope(l).max(self.terms.level_scope(m)) > FIRST_BLANK
            })
    }

    /// Whether a text under the places from `base` to `at` names one of `places`, which ascend: those that have not held. A place
    /// whose type names one is not compared, and so has not held either.
    fn names_one(&mut self, t: Tm, (base, at): (usize, usize), places: &[usize]) -> bool {
        if places.is_empty() {
            return false;
        }
        let is = |x: u32| {
            (x as usize) < at - base && places.binary_search(&(at - 1 - x as usize)).is_ok()
        };
        if self.terms.hole(t) {
            let depth = self.terms.loose(t);
            return (self.levels_named(t, depth, true).into_iter()).any(|l| is(depth - 1 - l));
        }
        let mut free = self
            .free(t, false)
            .take_while(|&x| (x as usize) < at - base);
        free.any(|x| is(x) && self.terms.mentions(t, x, x + 1))
    }

    /// The same of the domain at argument k of an application or a constant. `rest`: how far its type's text was read.
    fn domain_names(
        &mut self,
        f: Val,
        k: usize,
        places: &[usize],
        rest: &mut ((usize, usize), Tm),
    ) -> bool {
        loop {
            let ((base, at), t) = *rest;
            match (t != Tm(0)).then(|| self.terms.node(t)) {
                Some(Node::Pi(dom, _)) if at == k => {
                    return self.names_one(dom, (base, at), places);
                }
                Some(Node::Pi(_, cod)) => *rest = ((base, at + 1), cod),
                Some(_) if self.names_one(t, (base, at), places) => return true,
                _ => {
                    let (ty, args) = self.function(f);
                    let ty = self.along(ty, args.to(at), false);
                    let ty = self.force(ty);
                    if ty.tag() != Tag::Pi {
                        return true;
                    }
                    *rest = ((at, at), self.text_in(ty));
                }
            }
        }
    }

    /// Of a reference at arguments.
    #[track_caller]
    pub fn is_operation(&mut self, call: Val) -> bool {
        self.assert_kind(call, |it| matches!(it, Kind::Rigid | Kind::Call | Kind::Op));
        self.def_row(DefId(self.aux(call))).op != 0
    }

    fn held_at_its_type(&mut self, j: Judgment) -> bool {
        let ty = self.made(j.ty);
        let typed = self.mk_tuple([j.b, ty]);
        self.conv.typed.recall(j.a, typed).is_some()
    }

    fn known_equal(&self, a: Val, b: Val) -> Option<Val> {
        let known = self.conv.yes.recall(a, b)?;
        (known.0 & EMPTY == 0 || !self.reads_empty_types).then_some(Val(known.0 & !EMPTY))
    }

    /// The mark of a yes that is found now.
    fn empty(&self) -> u64 {
        u64::from(self.conv.passed_empty && !self.reads_empty_types) * EMPTY
    }

    fn recall(&mut self, j: Judgment) -> Option<bool> {
        let known = (self.known_equal(j.a, j.b)).filter(|it| j.cx.dry || it.0 & PASSED == 0);
        self.conv.passed += u32::from(known.is_some_and(|it| it.0 & PASSED != 0));
        match known.map(|it| Val(it.0 & !PASSED)) {
            Some(UNTYPED) => Some(true),
            Some(_) if j.ty != SORT && self.held_at_its_type(j) => Some(true),
            _ => (self.still_refuted(j.cx, self.conv.no.recall(j.a, j.b))).then_some(false),
        }
    }

    /// The two are equal, at this type if that was read. `long`: they are found again when they are made again.
    fn remember(&mut self, [ty, a, b]: [Val; 3], long: bool, passed: u64) {
        if long {
            [a, b].into_iter().for_each(|v| self.keep_whole(v, &mut 64));
        }
        let typed = ty != Val::NONE && !a.neutral() && !b.neutral();
        if typed {
            let typed = self.mk_tuple([b, ty]);
            self.conv.typed.put(a, typed, Val::NONE);
        }
        self.conv
            .yes
            .put(a, b, Val(Val::nat(typed.into()).0 | passed));
    }

    /// Notes the first goals from this one on, as far as each follows from those before it, with the types that count.
    fn note_what_follows(&mut self, first: usize) {
        for k in first..self.conv.goals.len().min(first + FRONT) {
            let Goal { it, then, .. } = self.conv.goals[k];
            let typed = !it.types() && (then == Then::Eta || !it.a.neutral() && !it.b.neutral());
            let ty = if typed { self.glance(it.ty) } else { Val::NONE };
            if it.cx.dry || typed && (ty == Val::NONE || ty.waits()) {
                return;
            }
            self.conv.follows.push([ty, it.a, it.b]);
            if typed && then == Then::Eta && self.reads(it.cx, ty) != Reads::Yes {
                return;
            }
        }
    }

    /// The kernel has found them equal.
    pub fn was_judged(&mut self, [ty, a, b]: [Val; 3]) {
        self.conv.passed_empty = true;
        let met = |m: &mut Self| [ty.some().map_or(ty, |ty| m.force(ty)), m.open(a), m.open(b)];
        if let Some(met) = self.within(GLANCE, met) {
            self.remember(met, true, EMPTY);
        }
    }

    /// The value is found again when it is made again, as far as so many objects.
    fn keep_whole(&mut self, v: Val, room: &mut u32) {
        self.meter.probe();
        if matches!(
            v.tag(),
            Tag::Con | Tag::Data | Tag::Ne | Tag::Call | Tag::Cell
        ) && *room > 0
        {
            *room -= 1;
            self.keep(v);
            self.parts(v)
                .iter()
                .for_each(|part| self.keep_whole(part, room));
        }
    }

    /// What a frame eliminates.
    pub fn below(&mut self, frame: Val) -> Val {
        self.open(self.part(frame, 0))
    }

    /// One head under the same kinds of frame. The head may be what an eliminator is about to take apart. Beneath eliminators
    /// of empty types any heads do.
    pub fn alike(&mut self, mut a: Val, mut b: Val) -> bool {
        while a != b {
            if !a.neutral() || !b.neutral() {
                return !a.neutral() && !b.neutral();
            }
            let (kind, levels) = (self.kind(a), |m: &Self, v| Lenv::of(m.part(v, 0)).levels());
            match kind {
                Kind::Cap | Kind::StuckHCom | Kind::HCom if kind != self.kind(b) => return false,
                Kind::Cap => {}
                Kind::StuckHCom | Kind::HCom => return true,
                _ if self.header(a) != self.header(b) => return false,
                Kind::Rigid | Kind::Call | Kind::Op => {
                    return self.levels_may_meet(levels(self, a), levels(self, b));
                }
                _ if !is_frame(kind) || self.take_nothing([a, b]) => return true,
                _ => {}
            }
            self.tick();
            (a, b) = (self.below(a), self.below(b));
        }
        true
    }

    /// Of a value that waits: the definition at its head, if it is one, and whether an eliminator or a projection waits.
    pub fn head_call(&mut self, mut v: Val) -> (Option<DefId>, bool) {
        let mut elim = false;
        while v.tag() == Tag::Flex {
            self.tick();
            elim |= matches!(self.kind(v), Kind::Elim | Kind::Proj);
            v = self.below(v);
        }
        ((v.tag() == Tag::Call).then(|| DefId(self.aux(v))), elim)
    }

    /// At a stop, notes the outermost two calls, or fields of calls, that are being compared; a pair inside an attempt only if there is
    /// no other. Two types at the root are the comparison itself, and are passed over.
    pub(crate) fn note_the_unfinished(&mut self) {
        let spent = self.meter.spent();
        if !self.meter.ran_out_under(self.conv.listens) || self.conv.unfinished.0 == spent {
            return;
        }
        let (conv, mut all) = (&self.conv, Vec::new());
        let mut roads = conv.roads.iter().peekable();
        for (k, goal) in conv.goals.iter().enumerate() {
            all.extend(std::iter::from_fn(|| roads.next_if(|it| it.0 <= k)).map(|it| it.1));
            all.push(*goal);
        }
        all.extend(roads.map(|it| it.1));
        let root = all.first().is_some_and(|it| it.it.types());
        let plain = |v| matches!(self.kind_of(v), Some(Kind::Call | Kind::Proj));
        let all = all[usize::from(root)..].iter();
        let all = all.filter(|it| it.failed && plain(it.it.a) && plain(it.it.b));
        let found = all.min_by_key(|it| it.it.cx.flex).map(|it| Unfinished {
            depth: it.it.cx.depth,
            calls: [it.it.a, it.it.b],
        });
        self.conv.unfinished = (spent, found);
    }

    /// Of the last stop at the limit.
    pub fn unfinished(&self) -> Option<Unfinished> {
        let (at, found) = self.conv.unfinished;
        found.filter(|_| at == self.meter.spent())
    }

    /// `within`, with what stood unfinished if the allowance ran out.
    pub fn within_or_unfinished<T>(
        &mut self,
        units: u64,
        work: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, Option<Unfinished>> {
        let outer = std::mem::replace(&mut self.conv.listens, self.meter.allowances() + 1);
        let done = self.within(units, work);
        self.conv.listens = outer;
        done.ok_or_else(|| self.conv.unfinished.1.take())
    }

    /// Two calls in `first` whose comparison does not end in a trial of so many steps. If all end, the two types are compared further.
    /// All this takes two trials at most, and a trial is whole or is not begun.
    pub fn never_finished(
        &mut self,
        first: Unfinished,
        (depth, [a, b]): (u32, [Val; 2]),
        steps: u64,
    ) -> Option<Unfinished> {
        let trial = steps * crate::limit::A_STEP;
        let (mut next, last) = (Some(first), self.meter.spent() + trial);
        let mut seen = crate::hash::Set::default();
        self.within(2 * trial, |m| {
            while m.meter.spent() <= last {
                let among = |it| m.long_among(it, [trial, last], &mut seen);
                if let found @ Some(_) = next.and_then(among) {
                    return found;
                }
                let further = |m: &mut Self| m.conv_ty(depth as usize, a, b);
                next = m.within_or_unfinished(trial / 8, further).err()?;
            }
            None
        })?
    }

    /// Pairs of their arguments come first.
    fn long_among(
        &mut self,
        mut it: Unfinished,
        [trial, last]: [u64; 2],
        seen: &mut crate::hash::Set<[Val; 2]>,
    ) -> Option<Unfinished> {
        self.meter.probe();
        self.tick();
        (self.meter.spent() <= last && seen.insert(it.calls)).then_some(())?;
        while (it.calls.iter()).all(|&v| v.waits() && self.kind(v) == Kind::Proj) {
            it.calls = it.calls.map(|v| self.step(v));
        }
        let [a, b] = it.calls;
        let alike = [a.tag(), b.tag()] == [Tag::Call; 2] && self.header(a) == self.header(b);
        (alike && a != b).then_some(())?;
        let [xs, ys] = it.calls.map(|v| self.parts(v).from(1));
        for (x, y) in xs.iter().zip(ys.iter()) {
            let calls = [x, y].map(|v| self.open(v));
            let it = Unfinished { calls, ..it };
            if let found @ Some(_) = self.long_among(it, [trial, last], seen) {
                return found;
            }
        }
        (self.meter.spent() <= last).then_some(())?;
        let tried = self.within(trial, |m| {
            let ty = m.type_of(a);
            m.conv(it.depth as usize, ty, a, b)
        });
        tried.is_none().then_some(it)
    }

    /// The greater unfolds first.
    pub fn precedence(&mut self, d: DefId, e: DefId) -> Ordering {
        if d == e {
            return Ordering::Equal;
        }
        self.rank(d).cmp(&self.rank(e))
    }

    /// The head form of a type.
    #[inline]
    pub fn former(&mut self, ty: Val) -> Val {
        self.force(ty)
    }

    pub fn rank(&mut self, d: DefId) -> (u128, u32, DefId) {
        (self.rank_of(d), self.outer_id(d.0).1, d)
    }

    /// Of two sides that are alike: the outermost application of a field on the left, and the two fields, if they differ.
    fn applied_fields(&mut self, j: Judgment) -> Option<(Val, Val, Val)> {
        let (mut a, mut b) = (j.a, j.b);
        while a.tag() == Tag::Flex && a != b {
            self.tick();
            let (f, g) = (self.below(a), self.below(b));
            if self.kind(a) == Kind::App && self.kind(f) == Kind::Proj {
                return (f != g).then_some((a, f, g));
            }
            (a, b) = (f, g);
        }
        None
    }

    pub fn is_introduction(&self, v: Val) -> bool {
        matches!(v.tag(), Tag::Lam | Tag::Rec)
            || matches!(
                self.kind_of(v),
                Some(Kind::ExtLam | Kind::InS | Kind::VIn | Kind::Box)
            )
    }

    /// Both sides go to their head forms, if that is due and cheap enough: the longer they have been unfolded side by
    /// side, the more it may cost, and the longer the next trial waits.
    fn try_heads(&mut self, j: &mut Judgment) -> bool {
        let (from, least) = self.conv.trials;
        let worth = TRIAL
            .saturating_mul(u64::from(1 + j.layers).pow(2))
            .max(least)
            .min(self.until(j.cx).saturating_sub(self.meter.spent()));
        let due = j.layers >= j.wait && self.meter.spent() >= from;
        let (a, b, solves) = (j.a, j.b, !j.cx.dry);
        // (a side that comes to a blank takes the other as it stands)
        let heads = |m: &mut Self| {
            let [first, second] = if b.meta() { [b, a] } else { [a, b] };
            let first = m.force(first);
            let second = if solves && m.blocker(first).is_some() {
                second
            } else {
                m.force(second)
            };
            if b.meta() {
                [second, first]
            } else {
                [first, second]
            }
        };
        let deep = self.deep();
        let trial = |m: &mut Self| m.shallow_trial((worth, deep), heads).ok();
        match due.then(|| trial(self)).flatten() {
            Some(forms) => {
                [j.a, j.b] = forms;
                return true;
            }
            None if due => {
                j.wait = 2 * j.layers + 1;
                self.conv.trials = (
                    self.meter.spent().saturating_add(worth),
                    worth.saturating_mul(2),
                );
            }
            None => {}
        }
        !j.a.waits() && !j.b.waits()
    }

    /// An elimination or operation, with an application at most, in which a blank has stood.
    fn goes_on(&mut self, mut v: Val) -> bool {
        if v.stale() && self.kind(v) == Kind::App {
            v = self.part(v, 0);
        }
        v.stale()
            && (self.kind(v) == Kind::Elim || self.kind(v) == Kind::Rigid && self.is_operation(v))
    }

    /// Nothing is open in it; such an elimination is not run to see that.
    fn is_closed(&mut self, v: Val) -> bool {
        let (mut work, mut seen) = (vec![v], crate::hash::Set::default());
        while let Some(v) = work.pop() {
            self.tick();
            match self.goes_on(v) {
                true => work.extend(self.parts(v).iter().filter(|&it| seen.insert(it))),
                false if self.open_in(v) == Open::Nothing => {}
                false => return false,
            }
        }
        true
    }

    /// How deep a step of the comparison in hand may nest before that counts as long.
    fn deep(&self) -> u32 {
        if self.conv.walk.1 == u64::MAX {
            u32::MAX
        } else {
            DEEP
        }
    }

    /// The work at which the attempt in hand is given up, or the comparison put off.
    fn until(&self, cx: Cx) -> u64 {
        let attempt = if cx.flex {
            self.conv.attempt.1
        } else {
            u64::MAX
        };
        attempt.min(self.conv.walk.1)
    }

    /// Steps while the head ranks above `floor`. A frame is made again only when what it eliminates has come to rest.
    pub fn descend(&mut self, start: Val, floor: DefId) -> Val {
        self.meter.probe();
        let key = Val::nat(floor.0.into());
        let (mut v, work) = (start, self.meter.spent());
        while v.waits()
            && !(v.tag() == Tag::Call && self.precedence(DefId(self.aux(v)), floor).is_le())
        {
            self.tick();
            if let Some(known) = self.conv.landed.recall(v, key) {
                v = known;
                break;
            }
            let on = if v.tag() == Tag::Flex {
                self.below(v)
            } else {
                Val::NONE
            };
            if !on.waits() {
                v = self.step(v);
                continue;
            }
            let rested = self.descend(on, floor);
            if rested != on {
                v = self.replay(v, rested);
            }
            if rested.waits() {
                break;
            }
        }
        if self.meter.spent() - work >= WORTH[0] {
            self.conv.landed.put(start, key, v);
        }
        v
    }

    /// Before anything is computed for congruence's sake: does a goal hold by its type alone?
    fn look_back(&mut self) -> bool {
        while let Some(&Goal { it, then, .. }) = self.conv.goals.get(self.conv.looked) {
            if !matches!(then, Then::Nothing | Then::Fold) && !it.looked && it.ty != SORT {
                let ty = self.glance(it.ty);
                let solves = it.cx.flex || !it.cx.dry;
                if self.has_one_element(it.cx, ty, &mut { FORMERS })
                    && !(solves && self.leaves(it, ty))
                {
                    self.conv.cut = Some((self.conv.looked, Cut::Holds));
                    self.by_its_type(it);
                    return true;
                }
            }
            self.conv.looked += 1;
        }
        false
    }

    /// To hold by the type alone would leave a blank with nothing to take, since η gives no element here.
    fn leaves(&mut self, j: Judgment, ty: Val) -> bool {
        self.conv.passed_empty
            && !self.reads_empty_types
            && self.open_in(j.a).max(self.open_in(j.b)) == Open::Terms
            && self.reads(j.cx, ty) == Reads::AtMostOne
    }

    /// `by_its_type`, but that an attempt which would do so is given up.
    fn by_this_type(&mut self, j: Judgment, ty: Val) -> Step {
        if !(j.cx.flex && self.leaves(j, ty)) {
            return self.by_its_type(j);
        }
        let mut open = Vec::new();
        for v in [j.a, j.b] {
            self.every_open(v, &mut Default::default(), &mut open);
        }
        (self.conv.met).extend(open.into_iter().flatten().map(On::Blank));
        Done(false)
    }

    /// It holds by its type alone. A blank that is passed over so is counted.
    fn by_its_type(&mut self, j: Judgment) -> Step {
        let open = j.cx.dry && self.open_in(j.a).max(self.open_in(j.b)) == Open::Terms;
        self.conv.passed += u32::from(open);
        Done(true)
    }

    /// Of a data type in head form, by the rules that are in force.
    fn has_equal_elements(&mut self, ty: Val) -> bool {
        self.is_an_empty_type(ty) && !self.reads_empty_types
    }

    /// The second key of what is kept of a type.
    fn way_at(&self, ty: Val) -> Val {
        if self.reads_empty_types {
            Val::STAR
        } else {
            ty
        }
    }

    /// Does η alone make any two elements of this type equal? No claims nothing.
    fn has_one_element(&mut self, mut cx: Cx, ty: Val, formers: &mut u32) -> bool {
        self.meter.probe();
        *formers = formers.saturating_sub(1);
        match self.kind_of(ty) {
            _ if *formers == 0 => false,
            Some(Kind::Sub) => self.part(ty, 1) == Val::TOP,
            Some(Kind::Data) => self.has_equal_elements(ty),
            Some(Kind::RecTy | Kind::Record) => {
                let way = self.way_at(ty);
                if let Some(known) = self.conv.units.recall(ty, way) {
                    return known == Val::TOP;
                }
                let mut earlier = Vec::new();
                let one = (0..self.tele(ty, FIELDS).len()).all(|k| {
                    let field = self.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                    earlier.push(self.bound(&mut cx, field));
                    let field = self.cheaply(field);
                    self.has_one_element(cx, field, formers)
                });
                // (a solution may leave a field one element)
                if *formers > 0 && !ty.meta() || one {
                    self.conv
                        .units
                        .put(ty, way, if one { Val::TOP } else { Val::BOT });
                }
                one
            }
            Some(Kind::Ext) => {
                let dims = self.bound_dims(&mut cx, ty);
                let faces = self.boundary(ty, dims);
                Self::live(faces).is_some() || {
                    let family = self.family(ty, dims);
                    let family = self.cheaply(family);
                    self.has_one_element(cx, family, formers)
                }
            }
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                    self.clauses(self.part(dom, 0)).len() == 0
                } else {
                    let x = self.bound(&mut cx, dom);
                    let cod = self.pi_cod(ty, x);
                    let cod = self.cheaply(cod);
                    self.has_one_element(cx, cod, formers)
                }
            }
            _ => false,
        }
    }

    /// It has no constructor and no index, so that any two elements are equal.
    pub fn is_empty(&mut self, d: u32) -> bool {
        let data = self.data(DataId(d));
        let is = data.cons.is_empty() && data.derived.get().is_some_and(|it| it.plain);
        self.conv.passed_empty |= is;
        is
    }

    /// The same of a data type in head form.
    pub fn is_an_empty_type(&mut self, ty: Val) -> bool {
        self.is_empty(self.aux(ty))
    }

    pub fn has_met_an_empty_type(&self) -> bool {
        self.conv.passed_empty
    }

    /// What `ask` gives if two elements of an empty type are told apart: for asking whether a term can be written without a variable.
    pub fn by_spelling<T>(&mut self, ask: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.reads_empty_types, true);
        let it = ask(self);
        self.reads_empty_types = outer;
        it
    }

    /// Each frame takes apart an element of an empty type, not always the same one.
    pub fn take_nothing(&mut self, both: [Val; 2]) -> bool {
        let they_do = both.into_iter().all(|v| {
            self.kind_of(v) == Some(Kind::Elim) && {
                let cases = self.part(v, 1);
                let d = match self.kind(cases) {
                    Kind::Cases => match self.terms.node(self.terms.head_of(self.text_in(cases))) {
                        Node::Elim(d, ..) => d.0,
                        _ => unreachable!("cases"),
                    },
                    _ => {
                        self.assert_kind(cases, |it| it == Kind::ElimPart);
                        self.aux(cases)
                    }
                };
                self.is_empty(d)
            }
        });
        they_do && !self.reads_empty_types
    }

    /// The same, beneath frames of one kind.
    pub fn come_to_nothing(&mut self, [mut a, mut b]: [Val; 2]) -> bool {
        while self.is_frame(a) && self.is_frame(b) && self.header(a) == self.header(b) {
            if self.take_nothing([a, b]) {
                return true;
            }
            (a, b) = (self.below(a), self.below(b));
        }
        false
    }

    /// A fresh variable of this type, 𝕀 or 𝔽.
    pub fn bound(&mut self, cx: &mut Cx, ty: Val) -> Val {
        if ty != Val::INTERVAL && ty != Val::COF_SORT {
            cx.depth += 1;
            return self.var_of(cx.depth as usize - 1, ty, cx.opens);
        }
        // (what may be read back goes by levels)
        if u64::from(cx.used) & META != 0 {
            cx.depth += 1;
            let atom = self.opened_at(cx.opens, cx.depth - 1);
            return self.variable(atom, ty).1;
        }
        // (past the few that have a bit, by the depth, so that comparisons side by side meet the same variables)
        let x = match (cx.used >> 6).trailing_ones() {
            free @ ..EXACT => free,
            _ => (1 << 30) + cx.depth,
        };
        cx.depth += 1;
        cx.used |= atom_bit(x) as u32;
        if ty == Val::INTERVAL {
            Val::dim(x)
        } else {
            Val::imm(Imm::CofVar, x)
        }
    }

    pub fn bound_dims(&mut self, cx: &mut Cx, ext: Val) -> Run<'h> {
        let Node::Ext(n, ..) = self.terms.node(self.text_in(ext)) else {
            unreachable!()
        };
        let dims = Vec::from_iter((0..n).map(|_| self.bound(cx, Val::INTERVAL)));
        let dims = self.mk_tuple(dims);
        self.parts(dims)
    }

    /// The number of the binders that a comparison of these opens; 0, if it can keep nothing.
    pub fn a_comparison(&mut self, sides: [Val; 3]) -> u32 {
        match sides.iter().any(|it| it.meta()) {
            true => self.new_binder(),
            false => 0,
        }
    }

    /// Domain and codomain of a Π over no proof.
    fn plain_pi(&self, t: Tm) -> Option<(Tm, Tm)> {
        match self.terms.node(t) {
            Node::Pi(a, b) if !matches!(self.terms.node(a), Node::PrfSort(_)) => Some((a, b)),
            _ => None,
        }
    }

    /// The eliminator of an `Elim` frame at its arguments, with the scrutinee (1) or without (0).
    #[track_caller]
    pub fn elim_whole(&mut self, v: Val, scrutinee: usize) -> Val {
        self.assert_kind(v, |it| it == Kind::Elim);
        let (part, parts) = (
            self.elim_part(self.part(v, 1), Some(self.aux(v))),
            self.parts(v),
        );
        let all = self.parts(part).iter().chain(parts.from(2).iter());
        self.mk(
            Kind::ElimPart,
            self.aux(part),
            all.chain(parts.to(scrutinee).iter()),
        )
    }
}

impl<'a, 'h, H: Host<'h>> Conv<'a, 'h, H> {
    pub fn new(host: &'a mut H) -> Self {
        let heap = PhantomData;
        Conv { host, heap }
    }

    /// `a ≡ b : ty`, or with no type as types. What must wait goes to the host.
    /// `leave`: parts in which no blank stands are left to the kernel.
    /// `stage`: 0 before a horizon; the host's answers turn on it and on the solutions alone.
    /// `opens`: [`Machine::a_comparison`], of this one or of the one of which it is a part.
    pub fn unify(
        &mut self,
        (depth, opens): (u32, u32),
        [ty, a, b]: [Val; 3],
        stage: u32,
        leave: bool,
    ) -> Answer {
        let mut cx = self.outermost(depth, [ty, a, b]);
        (cx.dry, cx.late, cx.stage, cx.leave) = (false, stage > 0, stage, leave);
        cx.opens = opens;
        self.compare(cx, ty, a, b, |_| ()).0
    }

    /// The host's look at two types, of which the pair in hand is a part. It may solve, on a share; it parks and decides nothing.
    pub fn look(&mut self, part: Cx, depth: u32, [a, b]: [Val; 2]) {
        self.meter.probe();
        let used = (a.flags() | b.flags()) as u32;
        let (stops, ahead, late, stage, tries) = (false, true, false, 0, TRIES);
        let cx = Cx {
            depth,
            used,
            stops,
            ahead,
            late,
            stage,
            tries,
            ..part
        };
        // (what it has woken has failed)
        if self.compare(cx, Val::NONE, a, b, |_| ()).0 == Differs {
            self.conv.cut = Some((0, Cut::All));
        }
    }

    /// As they stand. Err: they differ, with something open on which that rests.
    pub fn ask(&mut self, depth: u32, [ty, a, b]: [Val; 3]) -> Result<(), Option<On>> {
        let cx = self.outermost(depth, [ty, a, b]);
        match self.compare(cx, ty, a, b, |met| met.first().copied()) {
            (Holds, _) => Ok(()),
            (_, on) => Err(on),
        }
    }

    /// A comparison of its own, whatever is under way.
    fn compare<T>(
        &mut self,
        cx: Cx,
        ty: Val,
        a: Val,
        b: Val,
        of_met: impl FnOnce(&[On]) -> T,
    ) -> (Answer, T) {
        let conv = &mut self.conv;
        let (outer, from) = ((conv.looked, conv.read), conv.marks());
        (conv.looked, conv.read) = (conv.goals.len(), conv.goals.len());
        let (lacking, attempt, cut) = (conv.lacking.len(), conv.attempt, conv.cut.take());
        conv.attempt = (0, u64::MAX);
        let share = conv.shares.get(a, b).map_or(SHARE, |it| it.0 >> 1);
        let began = self.meter.spent();
        let until = if cx.dry { u64::MAX } else { began + share };
        let walk = std::mem::replace(&mut self.conv.walk, ([a, b], until));
        let long = (cx.late, began + LONG, self.conv.goals.len());
        let long = std::mem::replace(&mut self.conv.long, long);
        let mut answer = match cx.ahead && !cx.dry {
            true => {
                self.conv.walk.1 = began + TRIAL;
                H::types_first(self, judgment(cx, SORT, a, b));
                match self.conv.cut.take() {
                    Some((_, Cut::All)) => Differs,
                    _ => Holds,
                }
            }
            false => self.premise(cx, ty, a, b),
        };
        while self.conv.cut == Some((0, Cut::Long)) {
            self.conv.back_to(from);
            (self.conv.cut, self.conv.walk.1) = (None, u64::MAX);
            let follows = std::mem::take(&mut self.conv.follows);
            let mut share = Some((self.meter.spent() - began).max(LONG));
            let judged = self.host.judges(&mut share);
            // (a question that is long to read takes turns with the comparison)
            if share.is_none() {
                let until = 2 * self.meter.spent() - began;
                (self.conv.walk.1, self.conv.long.1) = (until, until);
            }
            answer = match judged {
                Some(true) => {
                    (follows.into_iter()).for_each(|it| self.remember(it, true, EMPTY));
                    self.was_judged([ty, a, b]);
                    Holds
                }
                Some(false) => Differs,
                None => self.premise(cx, ty, a, b),
            };
        }
        self.conv.long = long;
        if self.conv.cut == Some((0, Cut::Dear)) {
            self.conv.back_to(from);
            self.conv.shares.put(a, b, Val::nat(2 * share));
            let (mut seen, mut open) = (Default::default(), Vec::new());
            [a, b]
                .into_iter()
                .for_each(|v| self.every_open(v, &mut seen, &mut open));
            (self.conv.met).extend(
                open.into_iter()
                    .map(|it| it.map_or_else(On::Level, On::Blank)),
            );
            let (depth, why, end) = (cx.depth, TYPE_NOT_KNOWN, self.conv.met.len() as u32);
            let pair = Pair {
                depth,
                ty,
                a,
                b,
                why,
            };
            self.conv.parked.push((pair, from.met, end));
            answer = Waits;
        }
        (self.conv.trials, self.conv.attempt, self.conv.walk) = ((0, 0), attempt, walk);
        let waits = self.conv.met.len() * usize::from(answer == Waits);
        for k in from.met as usize..waits {
            let on = self.conv.met[k];
            self.lacks(on, began);
        }
        self.lacks_no_more(lacking);
        let met = std::mem::take(&mut self.conv.met);
        for k in from.parked as usize..self.conv.parked.len() {
            let (pair, first, end) = self.conv.parked[k];
            if answer == Waits {
                self.host.park(pair, &met[first as usize..end as usize]);
            }
        }
        let (conv, found) = (&mut self.conv, of_met(&met[from.met as usize..]));
        (conv.met, (conv.looked, conv.read), conv.cut) = (met, outer, cut);
        conv.back_to(from);
        (answer, found)
    }

    /// A comparison that the one in hand implies. If it waits it has been parked.
    pub fn premise(&mut self, cx: Cx, ty: Val, a: Val, b: Val) -> Answer {
        let answer = match ty {
            Val::NONE => self.place(cx, SORT, a, b),
            _ => self.place_by(cx, How::Given(ty), a, b),
        };
        match self.conv.cut.is_none() && std::mem::take(&mut self.conv.wait) != Wait::Not {
            true => Waits,
            false => answer,
        }
    }

    /// What `f` makes of the judgment at another type.
    pub fn at_type<T>(
        &mut self,
        mut j: Judgment,
        ty: Val,
        f: impl FnOnce(&mut Self, Judgment) -> T,
    ) -> T {
        j.ty = self.will_make(How::Given(ty));
        let it = f(self, j);
        self.conv.types_to_make.truncate(j.ty.0 as usize);
        it
    }

    /// Nothing is solved or parked. What a no rests on is noted.
    pub fn as_they_stand(&mut self, mut j: Judgment) -> bool {
        j.cx.dry = true;
        self.decide(Next(j))
    }

    /// The comparison in hand has been cut short, so its answer is thrown away.
    pub fn is_cut(&self) -> bool {
        self.conv.cut.is_some()
    }

    /// How often a comparison that solves nothing has passed a blank at a type with one element.
    pub fn passed(&self) -> u32 {
        self.conv.passed
    }

    /// `as_they_stand` of these sides. Err: they differ, until one of these is solved.
    pub fn stand(&mut self, mut cx: Cx, ty: Val, a: Val, b: Val) -> Result<(), Vec<On>> {
        let met = self.conv.met.len();
        cx.dry = true;
        let holds = self.premise(cx, ty, a, b) == Holds;
        let met = self.conv.met.split_off(met);
        if holds { Ok(()) } else { Err(met) }
    }

    fn place_by(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> Answer {
        if same(a, b) {
            return Holds;
        }
        let ty = self.will_make(how);
        let it = self.place(cx, ty, a, b);
        self.conv.types_to_make.truncate(ty.0 as usize);
        it
    }

    /// One place of a layer that may go on past it. `Differs`: the layer ends here.
    fn place(&mut self, cx: Cx, ty: Ty, a: Val, b: Val) -> Answer {
        if same(a, b) {
            return Holds;
        }
        let (from, j) = (self.conv.marks(), judgment(cx, ty, a, b));
        if self.decide(Next(j)) {
            self.conv.met.truncate(from.met as usize);
            return Holds;
        }
        if self.conv.wait == Wait::Not || cx.stops || self.conv.cut.is_some() {
            return Differs;
        }
        if self.conv.wait == Wait::Whole {
            self.park(j, from);
        }
        if self.conv.wait == Wait::Whole {
            return Differs;
        }
        self.conv.wait = Wait::Not;
        Waits
    }

    /// Enters a place whose type names one that has not held, for the blanks that it solves: its yes does not count yet. `false`: the layer ends here.
    fn place_behind(&mut self, cx: Cx, [head, a, b]: [Val; 3]) -> bool {
        let heads = [head, a].map(|v| self.open(v)).map(|v| self.stuck_head(v));
        // (what an eliminator takes apart is not in hand)
        let cases = self.kind_of(head) == Some(Kind::ElimPart);
        if cases || heads.into_iter().any(|it| self.may_compute(it)) {
            return true;
        }
        let (from, why) = (self.conv.marks(), self.conv.why);
        let mut j = judgment(Cx { ahead: true, ..cx }, SORT, a, b);
        j.behind = true;
        if !self.decide(Next(j)) && (self.conv.wait == Wait::Not || self.conv.cut.is_some()) {
            return false;
        }
        self.conv.back_to(from);
        self.conv.why = why;
        true
    }

    /// Sides that are stuck on one head have types of their own, which are equal if the whole holds: if one is read, the spines are equal.
    fn by_their_spines(&mut self, mut j: Judgment) -> Step {
        let stuck = |m: &mut Self, v: Val| v.stuck() && m.blocker(v).is_none();
        let read =
            |m: &mut Self, v| Some(m.type_of(v)).filter(|&ty| m.reads(j.cx, ty) == Reads::Yes);
        let alike = stuck(self, j.a) && stuck(self, j.b) && self.alike(j.a, j.b);
        let ty = alike.then(|| read(self, j.a).or_else(|| read(self, j.b)));
        let Some(ty) = ty.flatten() else {
            return self.waits(Wait::Whole);
        };
        j.ty = self.will_make(How::Given(ty));
        self.wait(j, Then::Nothing);
        self.spines(j.cx, j.a, j.b)
    }

    /// A native operation, or a definition whose body is still to come.
    fn may_compute(&mut self, head: Val) -> bool {
        let m: &mut Machine = self;
        m.kind_of(head) == Some(Kind::Rigid)
            && (m.is_operation(head) || m.lacks_its_body(DefId(m.aux(head))))
    }

    /// Places in order, the last in the loop. `named`: whether the type of place k names one that has not held.
    fn places(
        &mut self,
        cx: Cx,
        (head, a, b, count): (Val, Run<'h>, Run<'h>, usize),
        how: impl Fn(&Self, usize) -> Result<How<'h>, Ty>,
        mut named: impl FnMut(&mut Self, usize, &[usize]) -> bool,
    ) -> Step {
        self.meter.tick(1 + count as u64 / 8);
        let Some(last) = (0..count).rposition(|k| !same(a.get(k), b.get(k))) else {
            return Done(true);
        };
        let (mut unheld, mut wait) = (Vec::new(), Wait::Parts);
        for k in 0..=last {
            let (x, y) = (a.get(k), b.get(k));
            if !unheld.is_empty() && !same(x, y) && named(self, k, &unheld) {
                if self.host.is_last() && !self.place_behind(cx, [head, x, y]) {
                    self.conv.unheld.clear();
                    return Done(false);
                }
                unheld.push(k);
                wait = Wait::Whole;
                continue;
            }
            match (how(self, k), k == last && unheld.is_empty()) {
                (Ok(how), true) => return self.next(cx, how, x, y),
                (Err(ty), true) => return judge(cx, ty, x, y),
                _ => {}
            }
            let ahead = cx.ahead || k < last;
            let answer = match how(self, k) {
                Ok(how) => self.place_by(Cx { ahead, ..cx }, how, x, y),
                Err(ty) => self.place(Cx { ahead, ..cx }, ty, x, y),
            };
            match answer {
                Holds => {}
                Differs => {
                    self.conv.unheld.clear();
                    return Done(false);
                }
                Waits => unheld.push(k),
            }
        }
        self.conv.unheld = unheld;
        self.waits(wait)
    }

    /// A premise that others follow: if it waits, so does the whole.
    fn holds(&mut self, step: Step) -> bool {
        self.decide(step) || {
            if self.conv.wait == Wait::Parts {
                self.conv.wait = Wait::Whole;
            }
            false
        }
    }

    fn left(&mut self) -> Step {
        self.conv.owed += 1;
        Done(true)
    }

    /// A side is an open blank under frames, or is stuck on one.
    fn at_blank(&mut self, mut j: Judgment) -> Option<Step> {
        let on = [j.a, j.b].map(|v| self.blocker(v));
        if on == [None; 2] {
            return None;
        }
        if j.cx.dry {
            self.wait(j, Then::Nothing);
            self.conv
                .met
                .extend(on.into_iter().flatten().map(On::Blank));
            let alike = j.a.stuck() && j.b.stuck() && self.alike(j.a, j.b);
            if j.cx.flex {
                return (!alike).then_some(Done(false));
            }
            // (a call that does not name the blank does not come to it)
            let (call, mut open) = (if j.a.waits() { j.a } else { j.b }, Vec::new());
            let stuck = on[0].or(on[1]).filter(|_| call.tag() == Tag::Call)?;
            self.every_open(call, &mut Default::default(), &mut open);
            (!open.contains(&Ok(stuck))).then_some(())?;
            let ty = self.type_of_pair(j);
            (ty.is_none_or(|ty| self.is_read(j.cx.depth, ty) == Reads::Yes)).then_some(())?;
            let met = open
                .into_iter()
                .map(|it| it.map_or_else(On::Level, On::Blank));
            self.conv.met.extend(met);
            return Some(Done(false));
        }
        let chosen = on.iter().flatten().all(|&b| self.host.would_be_chosen(b));
        let Some(passed) = self.implied_but(Some(j), chosen) else {
            return Some(Done(false));
        };
        let from = self.conv.marks();
        let cx = Cx {
            ahead: true,
            ..j.cx
        };
        let said = H::blank(self, Judgment { cx, ..j });
        if !matches!(said, Said::Waits(_) | Said::Is(false)) {
            self.conv.back_to(from);
        } else if let (Some(first), None) = (passed, self.conv.cut) {
            self.conv.cut = Some((first, Cut::Holds));
        }
        Some(match said {
            _ if self.conv.cut.is_some() => Done(false),
            Said::Is(it) => Done(it),
            Said::Waits(why) => {
                [j.a, j.b] = [(on[0], j.a, j.met[0]), (on[1], j.b, j.met[1])]
                    .map(|(on, now, met)| if on.is_some() { now } else { met });
                self.must_wait(j, from, why)
            }
            Said::Again(a, b) => judge(j.cx, j.ty, a, b),
            Said::Eta => {
                self.wait(j, Then::Nothing);
                self.eta(j)
            }
            Said::GoesOn => return None,
        })
    }

    /// Two calls of one definition: the places that its body forces, then the others as they stand.
    fn forced_places(&mut self, j: Judgment) -> Option<Step> {
        let Judgment { cx, a, b, .. } = j;
        let calls = a.tag() == Tag::Call && b.tag() == Tag::Call && self.kind(a) == Kind::Call;
        if !calls || self.header(a) != self.header(b) || cx.tries == 0 {
            return None;
        }
        let (d, held) = (DefId(self.aux(a)), Lenv::of(self.part(a, 0)).held());
        let (xs, ys) = (self.parts(a).from(1), self.parts(b).from(1));
        let [ls, ms] = [a, b].map(|v| self.levels_at(v));
        let open = |k: usize| xs.get(k) != ys.get(k) && (xs.get(k).meta() || ys.get(k).meta());
        if ls == ms && !(0..xs.len()).any(open) {
            return None;
        }
        let forced = self.forced_of(d, held, xs.len());
        if ls == ms && !(0..xs.len()).any(|k| forced.places.has(k) && open(k)) {
            return None;
        }
        if j.ty != SORT && !forced.former {
            let ty = self.made(j.ty);
            if self.reads(cx, ty) != Reads::Yes {
                return None;
            }
        }
        if !self.implied() {
            return Some(Done(false));
        }
        if ls != ms {
            let [x, y] = [ls, ms].map(|at| self.inst_levels(forced.levels, at));
            let universes = |c: &mut Self| {
                let [l, m] = [a, b]
                    .map(|v| c.type_of(v))
                    .map(|u| c.force(u).as_universe());
                l.zip(m).is_none_or(|(l, m)| c.level(cx, l, m))
            };
            if !self.levels(cx, x, y) || j.ty == SORT && !universes(self) {
                return Some(Done(false));
            }
        }
        let attempt = self.begin_attempt(j);
        self.conv.goals.last_mut().expect("a goal").then = Then::Unfold;
        // what has not held, and what of that has not been tried, by place; a place is run or tried if it names none such
        let [mut unheld, mut untried, mut waits] = [BitSet::NONE; 3];
        let (mut ty, mut names) = (self.type_text(d), Vec::new());
        let tried = |c: &mut Self, k| c.eq_by(attempt, How::Arg(a, k as u32), xs.get(k), ys.get(k));
        for k in 0..xs.len() {
            let of = ty;
            names.push(match self.terms.node(ty) {
                Node::Pi(dom, cod) => {
                    ty = cod;
                    self.places_in(dom, k)
                }
                _ => BitSet::first(k),
            });
            if same(xs.get(k), ys.get(k)) || self.conv.cut.is_some() {
                continue;
            }
            if forced.places.has(k) {
                for i in names[k].and(&untried).iter() {
                    if !names[i].meets(&unheld) {
                        if tried(self, i) {
                            unheld.remove(i);
                        }
                        untried.remove(i);
                    }
                }
            }
            if !forced.places.has(k) || names[k].meets(&unheld) {
                unheld.add(k);
                untried.add(k);
                continue;
            }
            let cx = Cx { ahead: true, ..cx };
            let sides = [xs.get(k), ys.get(k)].map(|v| forced.applied.has(k).then(|| self.open(v)));
            let blank = |&v: &Val| self.kind_of(v) == Some(Kind::Blank);
            let blank = sides.into_iter().flatten().find(blank);
            match self.place_by(cx, How::Arg(a, k as u32), xs.get(k), ys.get(k)) {
                Holds => {
                    if let (Some(v), Node::Pi(dom, _)) = (blank, self.terms.node(of)) {
                        let id = BlankId(self.aux(v));
                        self.write_applied(id, dom);
                    }
                }
                Differs if self.conv.cut.is_some() => {}
                Differs => {
                    self.conv.goals.last_mut().expect("a goal").then = Then::Nothing;
                    return Some(Done(false));
                }
                Waits => {
                    unheld.add(k);
                    waits.add(k);
                }
            }
        }
        let rest = self.conv.cut.is_none()
            && unheld.less(&untried).less(&waits).is_empty()
            && self.levels(attempt, ls, ms)
            && (untried.iter()).all(|k| !names[k].meets(&waits) && tried(self, k));
        Some(match (!waits.is_empty(), rest) {
            _ if self.conv.cut.is_some() => Done(false),
            (false, true) => Done(true),
            (true, true) => self.waits(Wait::Parts),
            (true, false) if !cx.late => self.waits(Wait::Whole),
            _ => Done(false),
        })
    }

    /// Has something come of the solutions so far for what was met since?
    fn caught_up(&mut self, from: Marks) -> bool {
        let before = self.moves();
        if !self.host.catch_up() {
            self.conv.cut = Some((0, Cut::All));
            return false;
        }
        let met = from.met as usize..self.conv.met.len();
        let some = self.moves() != before
            && met.into_iter().any(|k| {
                let on = self.conv.met[k];
                !self.is_open(on)
            });
        if some {
            self.conv.back_to(from);
        }
        some
    }

    /// Two values of one blank.
    fn environments(&mut self, cx: Cx, a: Val, b: Val) -> bool {
        let (x, y, own) = (
            self.place_of(a),
            self.place_of(b),
            self.row(BlankId(self.aux(a))).cx,
        );
        let from = self.count(self.common(x.list, y.list));
        let [xs, ys] = [x, y].map(|it| self.entries_from(it.list, from));
        x.lv == y.lv
            && (xs.into_iter().zip(ys).zip(from..)).all(|((x, y), level)| {
                x == y
                    || match self.entry_at(own, level) {
                        Entry::Var => self.eq_by(cx, How::Place(a, b, level), x, y),
                        Entry::Dim => false,
                        Entry::Cof => self.equivalent(x, y),
                        _ => true,
                    }
            })
    }

    fn levels(&mut self, cx: Cx, x: Levels, y: Levels) -> bool {
        let both = self.terms.levels(x).iter().zip(self.terms.levels(y));
        x == y || both.into_iter().all(|(&l, &m)| self.level(cx, l, m))
    }

    fn level(&mut self, cx: Cx, l: Level, m: Level) -> bool {
        let (l, m) = (self.solved_level(l), self.solved_level(m));
        let terms = self.terms;
        let blanks =
            (terms.level_pairs(l).chain(terms.level_pairs(m))).filter(|x| x.0 >= FIRST_BLANK);
        let mut open = blanks.map(|x| On::Level(x.0)).peekable();
        if l == m || open.peek().is_none() {
            return l == m;
        }
        if cx.dry {
            self.conv.met.extend(open);
            return false;
        }
        self.implied() && {
            let answer = self.host.levels(l, m);
            self.conv.owed += u32::from(answer == Waits);
            answer != Differs
        }
    }

    fn eq_by(&mut self, cx: Cx, how: How<'h>, a: Val, b: Val) -> bool {
        same(a, b) || {
            let ty = self.will_make(how);
            let it = self.eq(cx, ty, a, b);
            self.conv.types_to_make.truncate(ty.0 as usize);
            it
        }
    }

    fn eq_at(&mut self, cx: Cx, ty: Val, a: Val, b: Val) -> bool {
        self.eq_by(cx, How::Given(ty), a, b)
    }

    #[inline]
    fn eq(&mut self, cx: Cx, ty: Ty, a: Val, b: Val) -> bool {
        same(a, b) || self.holds(judge(Cx { ahead: true, ..cx }, ty, a, b))
    }

    fn decide(&mut self, step: Step) -> bool {
        self.decide_above(self.conv.goals.len(), step)
    }

    /// The same of a step that has left goals from `base` on.
    fn decide_above(&mut self, base: usize, mut step: Step) -> bool {
        self.meter.probe();
        // (so that the count comes before the end of the stack)
        let counts = self.comparisons_nest;
        if counts {
            self.meter.enters();
        }
        let (types, mark) = (self.conv.types_to_make.len(), self.sp);
        let mut first = true;
        let answer = loop {
            step = match step {
                Next(j) => self.take_up(j, std::mem::take(&mut first)),
                Done(_)
                    if self.conv.cut.is_some_and(|it| {
                        it.0 < base || matches!(it.1, Cut::All | Cut::Dear | Cut::Long)
                    }) =>
                {
                    self.conv.goals.truncate(base);
                    break false;
                }
                Done(_) if let Some((at, cut)) = self.conv.cut.take() => self.cut_at(at, cut),
                Done(answer) if self.conv.goals.len() == base => break answer,
                Done(answer) => {
                    let goal = self.conv.goals.pop().expect("a goal");
                    self.conv.fewer_goals();
                    self.settle(goal, answer)
                }
            };
            self.sp = mark;
        };
        self.conv.types_to_make.truncate(types);
        if counts {
            self.meter.leaves();
        }
        answer
    }

    fn cut_at(&mut self, at: usize, cut: Cut) -> Step {
        let conv = &mut self.conv;
        conv.goals.truncate(at + 1);
        conv.fewer_goals();
        if cut == Cut::GivesUp {
            conv.gave_up = true;
            return Done(false);
        }
        conv.goals[at].then = Then::Nothing;
        let Goal { it, from, .. } = conv.goals[at];
        conv.back_to(from);
        match cut {
            Cut::Holds => Done(true),
            Cut::All | Cut::Dear | Cut::Long | Cut::GivesUp => unreachable!(),
            Cut::Eta => self.eta(it),
            Cut::Stands(_) if self.as_they_stand(it) => Done(true),
            Cut::Stands(on) => {
                self.note(On::Blank(on));
                self.must_wait(it, from, TYPE_NOT_KNOWN)
            }
        }
    }

    /// The judgment that the goal waited for is decided.
    fn settle(&mut self, goal: Goal, answer: bool) -> Step {
        let Goal {
            it: mut j,
            then,
            from,
            ..
        } = goal;
        let work = self.meter.spent() - goal.work;
        if answer {
            self.conv.met.truncate(from.met as usize);
            if work >= WORTH[0] && self.conv.owed == from.owed {
                // (of a long chain, the front)
                let long = work >= SHARE && self.conv.goals.len() < FRONT;
                let ty = self.conv.types_to_make.get(j.ty.0 as usize);
                let ty = ty.map_or(Val::NONE, |it| it.1);
                let passed = u64::from(j.cx.dry && self.conv.passed != from.passed) * PASSED;
                let marks = passed | self.empty();
                self.remember([ty, j.a, j.b], long, marks);
            }
            return Done(true);
        }
        if self.conv.wait != Wait::Not {
            if !j.cx.stops && (then == Then::Fold || self.conv.wait == Wait::Whole) {
                self.park(j, from);
            }
            self.conv.met_once(from);
            let still = self.conv.met[from.met as usize..]
                .iter()
                .all(|&on| self.is_open(on));
            if work >= WORTH[1] && !j.cx.stops && still {
                let front = [self.now(j.cx), Val::nat(self.conv.why.into())];
                let on = self.conv.met_since(from);
                let known = self.mk_tuple(front.into_iter().chain(on));
                self.conv.waited.put(j.a, j.b, known);
            }
            return Done(false);
        }
        self.conv.parked.truncate(from.parked as usize);
        self.conv.met_once(from);
        // (or the arguments were compared only because two fields are equal as functions)
        let at_once = self.conv.judged - goal.judged <= AT_ONCE
            || then == Then::Unfold
                && (self.applied_fields(j))
                    .is_some_and(|(_, f, g)| self.known_equal(f, g).is_some());
        let gave_up = std::mem::take(&mut self.conv.gave_up);
        let levels =
            (self.conv.met[from.met as usize..].iter()).any(|on| matches!(on, On::Level(_)));
        match then {
            Then::Eta => {
                if let Some(no) = self.refuted(j, from) {
                    self.conv.apart.put(j.a, j.b, no);
                }
                self.conv.goals.push(Goal {
                    then: Then::Nothing,
                    ..goal
                });
                self.eta(j)
            }
            Then::Unfold if gave_up => self.other_road(goal),
            Then::Layer => {
                self.conv.goals.push(Goal {
                    then: Then::Nothing,
                    ..goal
                });
                self.unfold_pair(j, true)
            }
            Then::Unfold if !j.cx.flex || at_once && j.cx.tries > 0 && !levels => {
                let open = !j.cx.dry && self.conv.met.len() > from.met as usize;
                if open && self.caught_up(from) {
                    return Next(j);
                }
                if self.conv.cut.is_some() {
                    return Done(false);
                }
                let fold = open && !j.cx.late;
                if fold && levels {
                    return self.must_wait(j, from, LEVELS_APART);
                }
                for k in (from.met as usize..self.conv.met.len()).filter(|_| open) {
                    let (on, now) = (self.conv.met[k], self.meter.spent());
                    self.lacks(on, now);
                }
                let then = if fold { Then::Fold } else { Then::Nothing };
                let failed = true;
                (self.conv.goals).push(Goal {
                    then,
                    failed,
                    ..goal
                });
                j.cx.stops |= fold;
                j.cx.tries = j.cx.tries.saturating_sub(1);
                self.unfold_pair(j, true)
            }
            _ => {
                if work >= WORTH[1]
                    && (j.cx.flex || j.a.neutral() || j.b.neutral())
                    && let Some(no) = self.refuted(j, from)
                {
                    self.conv.no.put(j.a, j.b, no);
                }
                Done(false)
            }
        }
    }

    fn take_up(&mut self, mut j: Judgment, first: bool) -> Step {
        self.tick();
        self.conv.judged += 1;
        if j.a.tag() == Tag::Cell && j.b.tag() == Tag::Cell {
            let text = |m: &mut Self, v| {
                if m.kind(v) == Kind::Thunk {
                    m.uncover(v)
                } else {
                    v
                }
            };
            let both = [text(self, j.a), text(self, j.b)];
            if same(both[0], both[1]) || self.one_instance(j.cx.depth, both) {
                return Done(true);
            }
        } else if j.a.stale() && j.b.stale() && self.one_instance(j.cx.depth, [j.a, j.b]) {
            return Done(true);
        }
        // (what was stuck on a blank that is solved computes when it is opened)
        let ([a, b], until) = ([j.a, j.b], self.conv.walk.1);
        if !j.cx.dry && until != u64::MAX && (self.goes_on(a) || self.goes_on(b)) {
            if j.cx.leaves() && self.is_closed(a) && self.is_closed(b) && !H::keeps(self, j) {
                return self.left();
            }
            let left = until.saturating_sub(self.meter.spent());
            if let Err(deep) = self.shallow_trial((left, DEEP), |m| [m.open(a), m.open(b)]) {
                self.conv.long.1 *= u64::from(!deep);
                return if self.is_put_off_now() {
                    Done(false)
                } else {
                    Next(j)
                };
            }
        }
        (j.a, j.b) = (self.open(j.a), self.open(j.b));
        for (met, now) in j.met.iter_mut().zip([j.a, j.b]) {
            if !matches!(met.tag(), Tag::Call | Tag::Flex) {
                let given = self.peek(*met);
                *met = if self.keeps_its_type(given) {
                    given
                } else {
                    now
                };
            }
        }
        let (a, b) = (j.a, j.b);
        if same(a, b) {
            return Done(true);
        }
        if Machine::is_literal(a) && Machine::is_literal(b) {
            return Done(self.same_literal(a, b));
        }
        if let Some(known) = self.recall(j) {
            return Done(known);
        }
        if j.cx.flex && self.meter.spent() > self.conv.attempt.1 {
            return self.give_up();
        }
        if self.meter.spent() > self.conv.walk.1 && self.is_put_off_now() {
            return Done(false);
        }
        let open = (a.meta() || b.meta()) && self.open_blanks() != [0; 2];
        if !open && j.cx.leaves() {
            if !H::keeps(self, j) {
                return self.left();
            }
            j.cx.leave = false;
        }
        if open
            && !j.cx.dry
            && let Some(known) = self.conv.waited.recall(a, b)
            && self.part(known, 0) == self.now(j.cx)
        {
            let (from, known) = (self.conv.marks(), self.parts(known));
            self.conv.met.extend(known.from(2).iter().map(On::of));
            return self.must_wait(j, from, (known.get(1).0 >> 1) as u8);
        }
        if j.behind {
            return self.by_their_spines(j);
        }
        if open && let Some(step) = self.at_blank(j) {
            return step;
        }
        // of a long chain of last premises some are remembered, the same ones each time
        let some = first
            || open && self.conv.goals.len() <= MANY
            || ((a.offset() ^ b.offset()) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 61 == 0;
        if a.waits() || b.waits() {
            let call = |v: Val| self.kind_of(v) == Some(Kind::Call);
            if open && call(a) && call(b) && self.header(a) == self.header(b) {
                let blank = |x: Val| match self.kind_of(x) {
                    Some(Kind::Blank) => {
                        let id = BlankId(self.aux(x));
                        self.is_wanted(id) || self.is_an_alias(id)
                    }
                    _ => x.meta() && x.tag() == Tag::Cell,
                };
                if [a, b]
                    .iter()
                    .any(|&v| self.parts(v).from(1).iter().any(blank))
                {
                    self.host.calls_have_met(j.cx.depth, [a, b]);
                }
            }
            let known = |v: Val| if v.waits() { self.cell(v) } else { v };
            if known(a) != Val::NONE && same(known(a), known(b)) {
                return Done(true);
            }
            // (with the last solution made, nothing rests on a place any more)
            let [p, q] = if j.cx.ahead { self.conv.walk.0 } else { [a, b] };
            let mut all = [a, b, p, q].into_iter();
            if j.cx.leave && !j.cx.dry && all.all(|v| self.open_in(v) == Open::Nothing) {
                if !H::keeps(self, j) {
                    return self.left();
                }
                j.cx.leave = false;
            }
            if !j.cx.flex && j.cx.since != self.moves() {
                (j.cx.since, j.cx.tries) = (self.moves(), TRIES);
            }
            self.wait(j, Then::Nothing);
            if open
                && !j.cx.dry
                && let Some(step) = self.forced_places(j)
            {
                return step;
            }
            let alike = a.waits() && b.waits() && self.alike(a, b);
            if !alike && self.conv.goals.len() > MANY && !some {
                self.conv.goals.pop();
            }
            if alike && (j.cx.flex || j.cx.tries > 0) {
                self.conv.goals.last_mut().expect("a goal").then = Then::Unfold;
                let cx = self.begin_attempt(j);
                return self.spines(cx, a, b);
            }
            return self.unfold_pair(j, alike);
        }
        if a.stuck() && b.stuck() {
            if !self.alike(a, b) {
                return self.eta(j);
            }
            self.wait(j, Then::Eta);
            return self.spines(j.cx, a, b);
        }
        if some {
            self.wait(j, Then::Nothing);
        }
        self.heads(j)
    }

    /// One side at least waits, and congruence has not decided.
    fn unfold_pair(&mut self, mut j: Judgment, alike: bool) -> Step {
        self.meter.probe();
        let (a, b) = (j.a, j.b);
        let (written, other) = if a.waits() { (b, a) } else { (a, b) };
        if self.is_introduction(written) {
            // (field by field, what both sides share would be met along each way to it)
            let solves = |m: &mut Self| m.open_in(a).max(m.open_in(b)) == Open::Terms;
            if written.tag() == Tag::Rec && !solves(self) && self.try_heads(&mut j) {
                return Next(j);
            }
            // (under a `vproj` or a `cap` no blank is solved)
            if matches!(self.kind(written), Kind::VIn | Kind::Box) && !j.cx.dry && solves(self) {
                return self.after(j, false, |m| [m.force(a), m.force(b)]);
            }
            return self.eta(j);
        }
        if !j.looked && j.ty != SORT && a.neutral() && b.neutral() {
            let ty = self.glance(j.ty);
            match self.kind_of(ty) {
                // (a side may come to a blank, which takes the other whole)
                Some(Kind::Pi | Kind::Ext) if self.solves_nothing(j) => return self.eta(j),
                _ if self.has_one_element(j.cx, ty, &mut { FORMERS }) => {
                    // (a blank that is not given the element takes what stands against it)
                    if self.solves_nothing(j) || self.only_element(j.cx.depth, ty).is_some() {
                        return self.by_this_type(j, ty);
                    }
                    j.looked = true;
                    return self.after(j, false, |m| [m.force(a), m.force(b)]);
                }
                _ => j.looked = true,
            }
        }
        if self.look_back() {
            return Done(false);
        }
        if !a.waits() || !b.waits() {
            let closed = other.flags() & (OPEN | META) == 0;
            if j.cx.flex && closed && self.out_of_reach(j.ty, written) {
                return Done(false);
            }
            return self.after(j, false, |m| [m.force(a), m.force(b)]);
        }
        if alike && let Some(step) = self.as_functions(j) {
            return step;
        }
        let ((first, elim), (second, other)) = (self.head_call(a), self.head_call(b));
        j.layers += u32::from(first == second);
        let open = (a.flags() | b.flags()) & OPEN != 0;
        let [attempts, layers] = SIDE_BY_SIDE[usize::from(open)];
        let failed = j.cx.tries <= TRIES - attempts;
        let long = alike && failed || !alike && j.layers > layers.into();
        let closed = first.or(second).is_none() && !alike && !open;
        // (applied fields go down by layers for a while, so that they are met again)
        let soon = open && alike && j.layers <= layers.into() && self.applied_fields(j).is_some();
        let long = long && (elim || other) && !soon;
        if (long || closed) && self.try_heads(&mut j) {
            return Next(j);
        }
        let sides = |m: &mut Machine<'h>| match (first, second) {
            // (what a frame waits for may come to the like of the other side)
            (None, None) if (a.tag(), b.tag()) == (Tag::Flex, Tag::Cell) => [m.step(a), b],
            (None, None) if (a.tag(), b.tag()) == (Tag::Cell, Tag::Flex) => [a, m.step(b)],
            _ if first == second => [m.step(a), m.step(b)],
            (Some(d), e) if e.is_none_or(|e| m.precedence(d, e).is_lt()) => [a, m.descend(b, d)],
            (_, e) => [m.descend(a, e.expect("one side is a call")), b],
        };
        let mixed = first.or(second).is_none() && a.tag() != b.tag();
        self.after(j, first == second && !mixed, |m| match sides(m) {
            both if both == [a, b] => [m.step(a), m.step(b)],
            both => both,
        })
    }

    fn solves_nothing(&mut self, j: Judgment) -> bool {
        j.cx.dry || self.open_in(j.a).max(self.open_in(j.b)) == Open::Nothing
    }

    /// Two fields of calls that are met again under other arguments are compared once, as functions.
    fn as_functions(&mut self, j: Judgment) -> Option<Step> {
        let (applied, f, g) = self.applied_fields(j).filter(|_| !j.asked)?;
        self.solves_nothing(j).then_some(())?;
        let (met, known) = (
            self.conv.applied.get(f, g),
            self.known_equal(f, g).is_some(),
        );
        if met.is_none() {
            self.conv.applied.put(f, g, applied);
        }
        let again = met.is_some_and(|first| first != Val::BOT && first != applied);
        if !if known {
            j.cx.tries == 0
        } else {
            again && self.functions(j.cx, f, g)
        } {
            return self.conv.cut.map(|_| Done(false));
        }
        self.wait(Judgment { asked: true, ..j }, Then::Layer);
        let cx = self.begin_attempt(j);
        Some(self.spines(cx, j.a, j.b))
    }

    /// Whether two neutrals are found to have one type and to be equal at it, within an allowance.
    fn functions(&mut self, cx: Cx, f: Val, g: Val) -> bool {
        self.conv.applied.put(f, g, Val::BOT);
        let (attempt, (flex, tries)) = (self.conv.attempt, (false, TRIES));
        let cx = Cx {
            flex,
            tries,
            dry: true,
            ..cx
        };
        let equal = self.aside(SHARE, |m| {
            let (ty, other) = (m.type_of(f), m.type_of(g));
            let (x, y) = (m.force(f), m.force(g));
            m.eq(cx, SORT, ty, other) && m.eq_at(cx, ty, x, y)
        });
        self.conv.attempt = attempt;
        if equal == Some(true) && !(f.meta() || g.meta()) {
            let marks = self.empty();
            self.conv.yes.put(f, g, Val(UNTYPED.0 | marks));
        }
        equal == Some(true)
    }

    /// A comparison as a trial.
    fn aside(&mut self, work: u64, comparison: impl FnOnce(&mut Self) -> bool) -> Option<bool> {
        let (goals, types) = (self.conv.goals.len(), self.conv.types_to_make.len());
        let answer = crate::view::within(self, |c| c.host.machine_mut(), work, comparison);
        self.conv.goals.truncate(goals);
        self.conv.types_to_make.truncate(types);
        self.conv.fewer_goals();
        self.conv.cut = self
            .conv
            .cut
            .filter(|&(at, cut)| at < goals || matches!(cut, Cut::All | Cut::Dear | Cut::Long));
        self.conv.gave_up = false;
        answer
    }

    /// The goal on top waits for an attempt.
    fn begin_attempt(&mut self, j: Judgment) -> Cx {
        if !j.cx.flex {
            let until = self.meter.spent().saturating_add(patience(j.given_up));
            self.conv.attempt = (self.conv.goals.len() - 1, until);
        }
        j.cx.attempt(if j.cx.flex { j.cx.tries } else { TRIES })
    }

    /// The comparison has spent its share: it waits, or goes on, or is asked of the kernel.
    fn is_put_off_now(&mut self) -> bool {
        let [a, b] = self.conv.walk.0;
        let open = !(self.is_closed(a) && self.is_closed(b));
        let ((late, long, first), now) = (self.conv.long, self.meter.spent());
        match open {
            true if late && long == 0 => self.conv.walk.1 = u64::MAX,
            true if late => self.conv.walk.1 = now + (now + LONG - long).max(LONG),
            true => self.conv.cut = Some((0, Cut::Dear)),
            false if now < long => self.conv.walk.1 = long,
            false if self.host.may_judge() => {
                self.conv.follows.clear();
                self.within(2 * GLANCE, |m| m.note_what_follows(first));
                self.conv.cut = Some((0, Cut::Long));
            }
            false => self.conv.walk.1 = u64::MAX,
        }
        self.conv.cut.is_some()
    }

    fn give_up(&mut self) -> Step {
        self.conv.cut = Some((self.conv.attempt.0, Cut::GivesUp));
        Done(false)
    }

    /// The goal's attempt has spent its share. The unfoldings get theirs, as the sides stand; then the attempt a greater one.
    fn other_road(&mut self, mut goal: Goal) -> Step {
        self.meter.probe();
        let (mut j, goals) = (goal.it, self.conv.goals.len());
        (j.cx.tries, j.cx.dry) = (j.cx.tries.saturating_sub(1), true);
        goal.failed = true;
        self.conv.roads.push((goals, goal));
        let answer = self.aside(2 * patience(j.given_up), |m| {
            let step = m.unfold_pair(j, true);
            m.decide_above(goals, step)
        });
        self.conv.roads.pop();
        if answer == Some(false) && self.conv.cut.is_none() && !self.solves_nothing(goal.it) {
            return self.settle(goal, false);
        }
        goal.it.given_up += 1;
        if answer.is_some() || self.conv.cut.is_some() {
            goal.then = Then::Nothing;
            self.conv.goals.push(goal);
            return Done(answer == Some(true));
        }
        let again = goal.it;
        self.conv.goals.push(goal);
        let cx = self.begin_attempt(again);
        self.spines(cx, j.a, j.b)
    }

    /// The judgment on the sides that a move gives; inside an attempt, if it ends within what the attempt may spend.
    /// `met`: they count as the sides that were met.
    fn after(
        &mut self,
        mut j: Judgment,
        met: bool,
        sides: impl FnOnce(&mut Machine<'h>) -> [Val; 2],
    ) -> Step {
        let until = self.until(j.cx);
        let moved = match until {
            u64::MAX => Ok(sides(self)),
            _ => {
                let room = (until.saturating_sub(self.meter.spent()), self.deep());
                self.shallow_trial(room, sides)
            }
        };
        if moved == Err(true) {
            self.conv.long.1 = 0;
        }
        let Ok(both) = moved else {
            if until == self.conv.walk.1 {
                return if self.is_put_off_now() {
                    Done(false)
                } else {
                    Next(j)
                };
            }
            return self.give_up();
        };
        ([j.a, j.b], j.asked) = (both, false);
        if met {
            j.met = both;
        }
        Next(j)
    }

    /// The value is stuck on a variable, at a type without η: nothing closed is equal to it, but by an axiom of an empty type.
    fn out_of_reach(&mut self, ty: Ty, mut v: Val) -> bool {
        while v.tag() == Tag::Ne && is_frame(self.kind(v)) {
            self.tick();
            v = self.below(v);
        }
        v.tag() == Tag::Var
            && (ty == SORT || {
                let ty = self.glance(ty);
                ty.tag() == Tag::Imm || ty.tag() == Tag::Data && !self.has_equal_elements(ty)
            })
    }

    /// Under each clause of `c`, with the values moved there.
    fn under_each<const N: usize>(
        &mut self,
        c: Val,
        values: [Val; N],
        mut premise: impl FnMut(&mut Self, [Val; N]) -> bool,
    ) -> bool {
        self.clauses(c).all(|s| {
            let values = values.map(|v| self.subst(v, s));
            premise(self, values)
        })
    }

    /// Both sides under one elimination. A call that was opened on the way is still what was met.
    fn beneath(&mut self, j: Judgment, cx: Cx, ty: Ty, f: impl Fn(&mut Self, Val) -> Val) -> Step {
        let mut it = judgment(cx, ty, f(self, j.a), f(self, j.b));
        for (k, (met, now)) in j.met.into_iter().zip([j.a, j.b]).enumerate() {
            if !cx.dry && met.waits() && !met.meta() && !now.neutral() {
                it.met[k] = f(self, met);
            }
        }
        Next(it)
    }

    /// The rules that go by the type.
    fn eta(&mut self, j: Judgment) -> Step {
        let Judgment { mut cx, a, b, .. } = j;
        if j.ty == SORT {
            return Done(false);
        }
        let ty = self.made(j.ty);
        match self.kind_of(ty) {
            Some(Kind::Data) if self.has_one_element(cx, ty, &mut { 2 }) => {
                self.by_this_type(j, ty)
            }
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                if self.kind_of(dom) == Some(Kind::ProofSort) {
                    let face = self.part(dom, 0);
                    return Done(self.under_each(face, [ty, a, b], |m, [ty, a, b]| {
                        let (cod, a, b) = (
                            m.pi_cod(ty, Val::STAR),
                            m.app(a, Val::STAR),
                            m.app(b, Val::STAR),
                        );
                        m.eq_at(cx, cod, a, b)
                    }));
                }
                // as many variables as the type's text binds in a row
                let (mut env, mut t) = self.enter(ty);
                let from = env.top;
                while let Some((dom, cod)) = self.plain_pi(t) {
                    let dom = self.eval(env, dom);
                    let x = self.bound(&mut cx, dom);
                    (env, t) = (self.bind(env, x), cod);
                }
                let xs = self.pushed(from);
                self.meter.walk(xs.len() as u64 / 32);
                let xs = self.mk_tuple(xs.iter());
                let xs = self.parts(xs);
                let ty = self.will_make(How::Cod(j.ty, xs));
                self.beneath(j, cx, ty, |m, v| m.apps(v, xs.iter()))
            }
            Some(Kind::RecTy | Kind::Record) => {
                // (η would go through the same fields, in the same order)
                let labels = self.terms.labels(self.labels(ty));
                let stuck = a.stuck() && b.stuck();
                if labels.is_empty() || stuck && self.has_one_element(cx, ty, &mut { u32::MAX }) {
                    return self.by_this_type(j, ty);
                }
                let folded =
                    |now: Val, met: Val| match cx.dry || met.meta() || now.tag() != Tag::Rec {
                        true => now,
                        false => met,
                    };
                let [a, b] = [folded(a, j.met[0]), folded(b, j.met[1])].map(|v| {
                    let fields = Vec::from_iter(labels.iter().map(|&l| self.proj(v, l)));
                    let fields = self.mk_tuple(fields);
                    self.parts(fields)
                });
                self.entries_equal(cx, j.ty, FIELDS, a, b, |_| false)
            }
            Some(Kind::Ext) => {
                let dims = self.bound_dims(&mut cx, ty);
                let family = self.family(ty, dims);
                let family = self.will_make(How::Given(family));
                self.beneath(j, cx, family, |m, v| m.ext_app(v, dims, ty))
            }
            Some(Kind::Sub) if self.part(ty, 1) == Val::TOP => Done(true),
            Some(Kind::Sub) => {
                let (a, b) = (self.out_s(a), self.out_s(b));
                let base = self.part(ty, 0);
                self.next(cx, How::Given(base), a, b)
            }
            Some(Kind::V) => {
                let parts = self.parts(ty);
                let p = |k| parts.get(k);
                let [x, y] = [a, b].map(|v| self.vproj(p(0), p(1), p(2), p(3), v));
                let face = self.cof_eq(p(0), Val::ZERO);
                Done(
                    self.eq_at(cx, p(2), x, y)
                        && self.under_each(face, [ty, a, b], |m, [ty, a, b]| m.eq_at(cx, ty, a, b)),
                )
            }
            Some(Kind::HComType) => {
                let parts = self.parts(ty);
                let (p, tubes) = (|k| parts.get(k), parts.from(4));
                let [x, y] = [a, b].map(|v| self.cap(p(0), p(1), p(3), tubes, v));
                let [faces, _] = self.phi_n(tubes);
                Done(
                    self.eq_at(cx, p(3), x, y)
                        && self
                            .under_each(faces, [ty, a, b], |m, [ty, a, b]| m.eq_at(cx, ty, a, b)),
                )
            }
            _ if let Some(on) = self.blocker(ty) => {
                let from = self.conv.marks();
                self.note(On::Blank(on));
                match !cx.dry {
                    true => self.must_wait(j, from, TYPE_NOT_KNOWN),
                    false => Done(false),
                }
            }
            None if ty == Val::NONE && !cx.dry => {
                let from = self.conv.marks();
                self.must_wait(j, from, TYPE_NOT_KNOWN)
            }
            // (the no holds until a solution shows the type)
            None if ty == Val::NONE => {
                let mut open = Vec::new();
                for v in [a, b] {
                    self.every_open(v, &mut Default::default(), &mut open);
                }
                let met = open
                    .into_iter()
                    .map(|it| it.map_or_else(On::Level, On::Blank));
                let hide = self.hide_types().into_iter().map(On::Blank);
                self.conv.met.extend(met.chain(hide));
                Done(false)
            }
            _ => Done(false),
        }
    }

    /// Two tuples, entry by entry. `own`: the entry is compared at `ty` itself, of which the parameters alone are read.
    fn entries_equal(
        &mut self,
        cx: Cx,
        ty: Ty,
        which: u32,
        a: Run<'h>,
        b: Run<'h>,
        own: impl Fn(usize) -> bool,
    ) -> Step {
        // (whoever had no type for them gave none)
        let ty = if ty == SORT {
            self.will_make(How::Given(Val::NONE))
        } else {
            ty
        };
        let how = |_: &Self, k| match own(k) {
            true => Err(ty),
            false => Ok(How::Entry(ty, which, k as u32, a)),
        };
        self.places(cx, (Val::NONE, a, b, a.len()), how, |c, k, unheld| {
            let ty = c.made(ty);
            ty == Val::NONE || ty.neutral() || {
                let entry = c.tele(ty, which)[k];
                c.names_one(entry, (0, k), unheld)
            }
        })
    }

    /// The arguments of two applications or constants, which stand from part `front` on; the first `count` of them.
    fn arguments(&mut self, cx: Cx, a: Val, b: Val, front: usize, count: usize) -> Step {
        let (xs, ys) = (self.parts(a).from(front), self.parts(b).from(front));
        let how = |_: &Self, k| Ok(How::Arg(a, k as u32));
        let mut rest = ((0, 0), Tm(0));
        self.conv.unheld.clear();
        let step = self.places(cx, (a, xs, ys, count), how, |c, k, unheld| {
            c.may_compute(a) || c.domain_names(a, k, unheld, &mut rest)
        });
        // (what has held is not compared again)
        if self.conv.wait == Wait::Whole && !self.conv.unheld.is_empty() {
            let (unheld, mark) = (std::mem::take(&mut self.conv.unheld), self.sp);
            let held = |k: usize| {
                k >= front && k - front < count && unheld.binary_search(&(k - front)).is_err()
            };
            for k in 0..self.header(b).len() {
                let part = self.part(if held(k) { a } else { b }, k);
                self.push(part);
            }
            let parts = self.pushed(mark);
            self.conv.rest = [a, b, self.remade(b, parts)];
        }
        step
    }

    /// Two applications of one declared constant, which has `front` parts before its arguments.
    fn constants(&mut self, cx: Cx, a: Val, b: Val, front: usize) -> Step {
        let [x, y] = [a, b].map(|v| Lenv::of(self.part(v, 0)).levels());
        let sort = |v| self.parts(v).to(front).from(1);
        match self.header(a) == self.header(b) && sort(a).same(sort(b)) && self.levels(cx, x, y) {
            true => self.arguments(cx, a, b, front, self.header(a).len() - front),
            false => Done(false),
        }
    }

    /// Congruence, on two neutrals that are `alike`.
    fn spines(&mut self, cx: Cx, a: Val, b: Val) -> Step {
        let (kind, x, y) = (self.kind(a), self.parts(a), self.parts(b));
        if kind == Kind::Elim && (!self.below(a).neutral() || self.take_nothing([a, b])) {
            let [a, b] = [a, b].map(|v| self.elim_whole(v, 1));
            return self.constants(cx, a, b, 2);
        }
        if is_frame(kind) && !self.principals(Cx { ahead: true, ..cx }, a, b) {
            if kind != Kind::Proj && self.conv.wait == Wait::Parts {
                self.conv.wait = Wait::Whole;
            }
            return Done(false);
        }
        match kind {
            Kind::App => self.arguments(cx, a, b, 1, x.len() - 1),
            Kind::Rigid | Kind::Call | Kind::Op => {
                match self.levels(cx, Lenv::of(x.get(0)).levels(), Lenv::of(y.get(0)).levels()) {
                    true => self.arguments(cx, a, b, 1, x.len() - 1),
                    false => Done(false),
                }
            }
            Kind::Blank => Done(self.environments(cx, a, b)),
            Kind::Unmet => Done(x.same(y)),
            Kind::ExtApp => Done(x.from(1).same(y.from(1))),
            Kind::Elim if !x.from(1).same(y.from(1)) => {
                let [a, b] = [a, b].map(|v| self.elim_whole(v, 0));
                self.constants(cx, a, b, 2)
            }
            Kind::VProj => Done(self.v_types(cx, x.from(1), y.from(1))),
            Kind::Cap => {
                let cap =
                    x.from(1).to(2).same(y.from(1).to(2)) && self.eq(cx, SORT, x.get(3), y.get(3));
                Done(cap && self.cover(cx, Val::NONE, x.from(4), y.from(4), true))
            }
            Kind::StuckCoe | Kind::Coe => self.coercions(cx, x, y),
            Kind::StuckHCom | Kind::HCom => Done(self.composites(cx, x, y)),
            Kind::StuckTCoe | Kind::TCoe => {
                let mut inner = cx;
                let z = self.bound(&mut inner, Val::INTERVAL);
                let [p, q, start] = [(x, z), (y, z), (x, x.get(0))].map(|(c, r)| {
                    let sort = self.app(c.get(2), r);
                    let sort = self.force(sort);
                    self.assert_kind(sort, |it| crate::cube::SORTS.contains(&it));
                    sort
                });
                let front = |m: &Self, v| (m.aux(v), m.part(v, 1));
                let [l, m] = [p, q].map(|v| Lenv::of(self.part(v, 0)).levels());
                if !x.to(2).same(y.to(2))
                    || front(self, p) != front(self, q)
                    || !self.levels(cx, l, m)
                {
                    return Done(false);
                }
                let params = self.arguments(inner, p, q, 2, self.params(p).len());
                let ty = self.will_make(How::Given(start));
                if !self.holds(params) {
                    return Done(false);
                }
                let indices =
                    self.entries_equal(cx, ty, crate::cube::INDICES, x.from(4), y.from(4), |_| {
                        false
                    });
                let whole = match start.tag() {
                    Tag::Lam => self.apps(start, x.from(4).iter()),
                    _ => start,
                };
                match self.holds(indices) {
                    true => self.next(cx, How::Given(whole), x.get(3), y.get(3)),
                    false => Done(false),
                }
            }
            // (a constant's name and levels fix its boundary)
            Kind::OutS if self.header(x.get(0)).len() > 1 || self.kind(x.get(0)) == Kind::Var => {
                let [p, q] = [x, y].map(|v| {
                    let ty = self.type_of(v.get(0));
                    self.force(ty)
                });
                if [p, q].map(|ty| self.kind_of(ty)) != [Some(Kind::Sub); 2] {
                    return Done(p == q);
                }
                let [p, q] = [p, q].map(|ty| self.parts(ty));
                Done(self.cover(cx, p.get(0), p.from(1).to(2), q.from(1).to(2), false))
            }
            // (a variable is its level and its type; a reading binds variables that have none)
            Kind::Var if x.get(0) != Val::NONE && y.get(0) != Val::NONE => {
                judge(Cx { dry: true, ..cx }, SORT, x.get(0), y.get(0))
            }
            Kind::Var | Kind::Proj | Kind::OutS | Kind::Elim => Done(true),
            _ => unreachable!("a neutral"),
        }
    }

    /// What two frames eliminate.
    fn principals(&mut self, cx: Cx, a: Val, b: Val) -> bool {
        self.meter.probe();
        let (x, y) = (self.below(a), self.below(b));
        if same(x, y) || self.known_equal(x, y) == Some(UNTYPED) {
            return true;
        }
        let apart = self.conv.apart.recall(x, y);
        if self.still_refuted(cx, apart) {
            return false;
        }
        let (work, from) = (self.meter.spent(), self.conv.marks());
        let step = self.spines(cx, x, y);
        let equal = self.decide(step);
        if equal && self.meter.spent() - work >= WORTH[0] && self.conv.owed == from.owed {
            let passed = u64::from(cx.dry && self.conv.passed != from.passed) * PASSED;
            let marks = passed | self.empty();
            self.conv.yes.put(x, y, Val(UNTYPED.0 | marks));
        }
        equal
    }

    /// Two head forms, not both stuck.
    fn heads(&mut self, j: Judgment) -> Step {
        let Judgment { mut cx, a, b, .. } = j;
        let data = |v: Val| matches!(v.tag(), Tag::Con | Tag::Con0) || Machine::is_literal(v);
        if data(a) && data(b) {
            let ((c, x), (d, y)) = (self.as_con(a).expect("data"), self.as_con(b).expect("data"));
            return if c == d {
                self.fields(cx, j.ty, c, x, y)
            } else {
                Done(false)
            };
        }
        if (a.tag(), b.tag()) == (Tag::Rec, Tag::Rec) {
            if self.header(a).len() != self.header(b).len() {
                return Done(false);
            }
            return self.entries_equal(cx, j.ty, FIELDS, self.parts(a), self.parts(b), |_| false);
        }
        if self.is_introduction(a) || self.is_introduction(b) {
            return self.eta(j);
        }
        if self.is_cof(a) {
            return Done(self.equivalent(a, b));
        }
        let (Some(kind), Some(other)) = (self.kind_of(a), self.kind_of(b)) else {
            return match (a.as_imm(), b.as_imm()) {
                (Some((Imm::Type, l)), Some((Imm::Type, m))) => {
                    Done(self.level(cx, Level(l), Level(m)))
                }
                _ => Done(false),
            };
        };
        if kind != other {
            return Done(false);
        }
        let (x, y) = (self.parts(a), self.parts(b));
        match kind {
            Kind::Data => self.constants(cx, a, b, 2),
            Kind::Record => self.constants(cx, a, b, 1),
            Kind::Pi => {
                if self.plain_pi(self.text_in(a)).is_none()
                    || self.plain_pi(self.text_in(b)).is_none()
                {
                    let (dom, other) = (self.pi_dom(a), self.pi_dom(b));
                    if !self.eq(cx, SORT, dom, other) {
                        return Done(false);
                    }
                    // (one of them may be a blank)
                    let both = [dom, other].map(|it| self.force(it));
                    let sort = |&it: &Val| self.kind_of(it) == Some(Kind::ProofSort);
                    let dom = both.into_iter().find(sort).expect("a proof is bound");
                    let face = self.part(dom, 0);
                    return Done(self.under_each(face, [a, b], |m, both| {
                        let [a, b] = both.map(|pi| m.pi_cod(pi, Val::STAR));
                        m.eq(cx, SORT, a, b)
                    }));
                }
                // two frames, each with room for a run of variables, which is doubled when it is full
                let [(mut env, mut t), (mut other, mut u)] = [a, b].map(|pi| {
                    let entered = self.enter(pi);
                    let end = self.sp + RUN;
                    self.raise_sp(end);
                    entered
                });
                let (mut unheld, mut wait, mut k) = (Vec::new(), Wait::Parts, 0);
                while let (Some((dom, cod)), Some((dom2, cod2))) =
                    (self.plain_pi(t), self.plain_pi(u))
                {
                    if k >= RUN && k.is_power_of_two() {
                        [env, other] = [(env, t), (other, u)].map(|(full, t)| {
                            let it = self.raise(full, t);
                            let end = self.sp + k;
                            self.raise_sp(end);
                            it
                        });
                    }
                    let dom = self.eval(env, dom);
                    if self.names_one(dom2, (0, k), &unheld) {
                        unheld.push(k);
                        wait = Wait::Whole;
                    } else {
                        let dom2 = self.eval(other, dom2);
                        match self.place(Cx { ahead: true, ..cx }, SORT, dom, dom2) {
                            Holds => {}
                            Differs => return Done(false),
                            Waits => unheld.push(k),
                        }
                    }
                    let x = self.bound(&mut cx, dom);
                    self.slot(env.top).set(x.0);
                    self.slot(other.top).set(x.0);
                    (env.top, other.top, t, u, k) = (env.top + 1, other.top + 1, cod, cod2, k + 1);
                }
                if self.names_one(u, (0, k), &unheld) {
                    return self.waits(Wait::Whole);
                }
                let (a, b) = (self.eval(env, t), self.eval(other, u));
                match unheld.is_empty() {
                    true => judge(cx, SORT, a, b),
                    false if self.place(cx, SORT, a, b) == Differs => Done(false),
                    false => self.waits(wait),
                }
            }
            Kind::RecTy if self.labels(a) != self.labels(b) => Done(false),
            Kind::RecTy => {
                let (mut earlier, mut unheld, mut wait) = (Vec::new(), Vec::new(), Wait::Parts);
                for (k, &field) in self.tele(b, FIELDS).iter().enumerate() {
                    let p = self.entry_type(a, FIELDS, k, |_, j| earlier[j]);
                    if self.names_one(field, (0, k), &unheld) {
                        unheld.push(k);
                        wait = Wait::Whole;
                    } else {
                        let q = self.entry_type(b, FIELDS, k, |_, j| earlier[j]);
                        match self.place(Cx { ahead: true, ..cx }, SORT, p, q) {
                            Holds => {}
                            Differs => return Done(false),
                            Waits => unheld.push(k),
                        }
                    }
                    earlier.push(self.bound(&mut cx, p));
                }
                match unheld.is_empty() {
                    true => Done(true),
                    false => self.waits(wait),
                }
            }
            Kind::Ext => {
                let dims = self.bound_dims(&mut cx, a);
                if !matches!(self.terms.node(self.text_in(b)), Node::Ext(n, ..) if n as usize == dims.len())
                {
                    return Done(false);
                }
                let (family, other) = (self.family(a, dims), self.family(b, dims));
                let [p, q] = [a, b].map(|v| self.boundary(v, dims));
                Done(self.eq(cx, SORT, family, other) && self.cover(cx, family, p, q, false))
            }
            Kind::Sub => Done(
                self.eq(cx, SORT, x.get(0), y.get(0))
                    && self.cover(cx, x.get(0), x.from(1).to(2), y.from(1).to(2), false),
            ),
            Kind::ProofSort => Done(self.equivalent(x.get(0), y.get(0))),
            Kind::V => Done(self.v_types(cx, x, y)),
            Kind::HComType | Kind::FHCom => Done(self.composites(cx, x, y)),
            Kind::FCoe => self.coercions(cx, x, y),
            Kind::PathCon => {
                let ((_, x, r), (_, y, s)) = (self.path_parts(a), self.path_parts(b));
                match self.aux(a) == self.aux(b) && r.same(s) {
                    true => self.fields(cx, j.ty, crate::globals::ConId(self.aux(a)), x, y),
                    false => Done(false),
                }
            }
            _ => Done(false),
        }
    }

    fn fields(&mut self, cx: Cx, ty: Ty, c: crate::globals::ConId, x: Run<'h>, y: Run<'h>) -> Step {
        let con = self.con_ref(c);
        let recs = &self.data(con.data).info().cons[con.at as usize].recs;
        self.entries_equal(cx, ty, con.at, x, y, |k| {
            recs[k].as_ref().is_some_and(|r| r.doms == 0)
        })
    }

    /// [i, A, B, e]
    fn v_types(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> bool {
        let face = self.cof_eq(x.get(0), Val::ZERO);
        let parts = [x.get(1), y.get(1), x.get(3), y.get(3), x.get(2)];
        x.get(0) == y.get(0)
            && self.eq(cx, SORT, x.get(2), y.get(2))
            && self.under_each(face, parts, |m, [a, a2, e, e2, b]| {
                let [a, a2, e, e2] = [a, a2, e, e2].map(|v| m.app(v, Val::STAR));
                let equiv = m.equiv_type(a, b);
                m.eq(cx, SORT, a, a2) && m.eq_at(cx, equiv, e, e2)
            })
    }

    /// [r, s, line, argument]
    fn coercions(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> Step {
        let mut inner = cx;
        let z = self.bound(&mut inner, Val::INTERVAL);
        if !x.to(2).same(y.to(2)) {
            return Done(false);
        }
        let (p, q) = (self.app(x.get(2), z), self.app(y.get(2), z));
        if !self.eq(inner, SORT, p, q) {
            return Done(false);
        }
        let start = self.app(x.get(2), x.get(0));
        self.next(cx, How::Given(start), x.get(3), y.get(3))
    }

    /// [r, s, type, cap, tubes…]
    fn composites(&mut self, cx: Cx, x: Run<'h>, y: Run<'h>) -> bool {
        if !x.to(2).same(y.to(2)) || !self.eq(cx, SORT, x.get(2), y.get(2)) {
            return false;
        }
        let cap = self.premise(Cx { ahead: true, ..cx }, x.get(2), x.get(3), y.get(3));
        let tubes = cap != Differs && self.cover(cx, x.get(2), x.from(4), y.from(4), true);
        if tubes && cap == Waits {
            self.conv.wait = Wait::Parts;
        }
        tubes && cap == Holds
    }

    /// Two systems are equal when their faces cover the same and, under each clause, the components that hold there
    /// agree. `lines`: they take a dimension, else the proof. With no type they are types.
    fn cover(&mut self, mut cx: Cx, ty: Val, x: Run<'h>, y: Run<'h>, lines: bool) -> bool {
        if x.same(y) {
            return true;
        }
        let (region, other) = (
            self.cof_any(x.iter().step_by(2)),
            self.cof_any(y.iter().step_by(2)),
        );
        let arg = if lines {
            self.bound(&mut cx, Val::INTERVAL)
        } else {
            Val::STAR
        };
        let mut waits = false;
        let none_differs = self.equivalent(region, other)
            && self.clauses(region).all(|s| {
                let [u, v] = [x, y].map(|system| {
                    let live = system
                        .iter()
                        .step_by(2)
                        .position(|c| self.subst(c, s) == Val::TOP);
                    let body = self.subst(system.get(2 * live.expect("a face holds") + 1), s);
                    self.app(body, arg)
                });
                let ty = self.subst(ty, s);
                let answer = self.premise(cx, ty, u, v);
                waits |= answer == Waits;
                answer != Differs
            });
        if none_differs && waits {
            self.conv.wait = Wait::Parts;
        }
        none_differs && !waits
    }
}

#[cfg(test)]
mod tests {
    use super::{BlankId, On, Pair, State, Val};

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn no_place_passes_32_bits() {
        use crate::limit::{Limit, caught, narrow};
        assert_eq!(caught(|| narrow((1 << 32) - 1)), Ok(u32::MAX));
        assert_eq!(caught(|| narrow(1 << 32)), Err(Limit::Rows));
    }

    #[test]
    fn what_was_met_is_kept_once_for_each_pair_that_waits() {
        let (ty, a, b) = (Val::NONE, Val::TOP, Val::BOT);
        let pair = |why| Pair {
            depth: 0,
            ty,
            a,
            b,
            why,
        };
        let on = |all: &[u32]| Vec::from_iter(all.iter().map(|&k| On::Blank(BlankId(k))));
        let mut it = State::default();
        let note = |it: &mut State, all: &[u32], times| {
            (0..times).for_each(|_| it.met.extend(on(all)));
            it.met.len() as u32
        };
        let waits = |it: &State, k: usize| {
            let (_, first, end) = it.parked[k];
            it.met[first as usize..end as usize].to_vec()
        };
        let end = note(&mut it, &[9, 9], 1);
        it.parked.push((pair(0), 0, end));
        let from = it.marks();
        let first = note(&mut it, &[1, 2], 3);
        let end = note(&mut it, &[3, 1], 40);
        it.parked.push((pair(1), first, end));
        let first = note(&mut it, &[3, 4], 2);
        let end = note(&mut it, &[5, 3, 9], 40);
        it.parked.push((pair(2), first, end));
        note(&mut it, &[2, 6], 40);
        it.met_once(from);
        assert_eq!(it.met, on(&[9, 9, 1, 2, 3, 1, 4, 5, 3, 9, 6]));
        let all = [0, 1, 2].map(|k| waits(&it, k));
        assert_eq!(all, [on(&[9, 9]), on(&[3, 1]), on(&[5, 3, 9])]);
        let end = note(&mut it, &[7, 1], 40);
        it.parked.truncate(from.parked as usize);
        it.parked.push((pair(3), from.met, end));
        it.met_once(from);
        assert_eq!(waits(&it, 1), on(&[1, 2, 3, 4, 5, 9, 6, 7]));
        assert_eq!((it.met.len(), waits(&it, 0)), (10, on(&[9, 9])));
        let many = Vec::from_iter(10..110);
        for (more, left) in [
            (&many[..], 110),
            (&many[1..], 209),
            (&many[..9], 218),
            (&many[..1], 110),
        ] {
            note(&mut it, more, 1);
            it.met_once(from);
            assert_eq!(it.met.len(), left);
        }
    }
}
