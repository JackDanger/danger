// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places of a goal, for `rw` and `simp` (s4 §4.13, "Where it looks"). One walk goes over a value and its type, visits each place,
//! asks a `Seeker` about it, and writes the goal anew along the ways to what has changed.

mod cube;
mod eta;
mod left;
mod parts;
mod round;
mod spine;
mod told;
mod visit;

pub use round::{round, settled};
pub(crate) use told::Step;
pub(crate) use visit::{Is, MAY_HIDE, Order, PASSED_CASES, Place, Seeker, Seen, Walk};

use crate::{Res, Tc};
use antt_values::{Cx, DefId, Kind, Set, Subst, Tag, Tm, Val};

/// The type of a value, as far as it is in hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    /// the value is a type, and is visited as one
    Type,
    Of(Val),
    Unknown,
}

impl Ty {
    /// `Unknown` for `NONE`.
    pub(crate) fn known(ty: Val) -> Ty {
        ty.some().map_or(Ty::Unknown, Ty::Of)
    }

    /// The type in `Of`, else `NONE`.
    pub(crate) fn val(self) -> Val {
        if let Ty::Of(ty) = self { ty } else { Val::NONE }
    }
}

/// Names a place by a hash of the numbers of the parts that lead to it from the goal. Two rounds over one goal under one [`How`] name
/// each place alike, which lets `simp` have a place left alone the second time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Way(u64);

impl Way {
    /// The goal itself.
    pub const ROOT: Way = Way(0);

    /// Part number `part` of this place.
    pub fn further(self, part: u32) -> Way {
        let mixed =
            (self.0.rotate_left(29) ^ (u64::from(part) + 1)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        Way(mixed ^ mixed >> 31)
    }
}

/// A place as a round puts it to [`Rules::at`]. Nothing inside it has been replaced in this round.
#[derive(Clone, Copy)]
pub struct Here {
    /// that of the round, under the binders and faces on the way to the place
    pub cx: Cx,
    /// the value with its calls folded, and its type
    pub v: Val,
    pub ty: Val,
    /// set for a function part, a head with only some of its arguments: `true` if dimensions come next, `false` if a term does
    pub part: Option<bool>,
    /// `v` is a call that waits, under no eliminator; of a function part, its head is a definition or an axiom
    pub stuck_call: bool,
    /// 0 unless the place lies under a face
    pub face: u32,
    /// the substitution that solves the faces around the place
    pub under: Subst,
    pub way: Way,
    /// look-ups are barred here, by [`How::not_inside`]
    pub inside: bool,
}

/// What a note between rounds is filed under ([`Rules::quiet`]): the value; its type, or `Ty::Type` if it tells its own; what the faces
/// around assume of the call's context (`NONE`: nothing); and a few bits for how the place is read.
pub type Quiet = (Val, Ty, Val, u32);

/// The questions that the walk puts to the list of equations while it goes round.
pub trait Rules {
    /// The term to put at the place, if an equation fits: a term of `here.cx` over the round's dimension. [`Round::body`] holds this same
    /// node, by which `simp` finds its answer again: it is never rebuilt or shifted, and serves other places at the same depth alone. Two
    /// rounds with the same answers give one node.
    fn at(&mut self, tc: &mut Tc, here: &Here) -> Res<Option<Tm>>;
    /// Whether function parts with `part == Some(a_path)` are wanted. It is asked at each, since the answer may change during a round.
    fn tries_parts(&self, a_path: bool) -> bool;
    /// Whether to leave this place alone; what lies inside it is still offered.
    fn frozen(&self, way: Way) -> bool;
    /// Two counters that show what a visit turned on. The first goes up when an answer rested on hypotheses, and so holds in its context
    /// alone; the second is what is left of a side condition's allowance.
    fn counts(&self) -> (u64, u32);
    /// The walk reuses what it found for a value earlier in the round, when the first counter went up or not, and the second went down by
    /// `fits`. So the counts do not turn on sharing.
    fn again(&mut self, asked: bool, fits: u32);
    /// A counter that moves whenever an equation comes near to fitting.
    fn stirred(&self) -> u64;
    /// Notes on values in which nothing stirred and nothing was frozen, so that a later round need not look at them again. `Some` files the
    /// byte; `None` asks for one that still holds. Only the walk reads it.
    fn quiet(&mut self, at: Quiet, note: Option<u8>) -> Option<u8>;
}

/// The reading under which a round walks the goal.
#[derive(Clone, Copy)]
pub struct How<'x> {
    /// the definitions, `where` functions too, that the call's list names: their calls are always opened
    pub opened: &'x [DefId],
    /// any other call is opened only if a clause, or its own projection or path application, then goes through
    pub held: bool,
    /// the motives and cases of stuck eliminators are places; never asked together with `held`
    pub cases: bool,
    /// the computed reading: a call stays only while its own match waits, or while it is stuck under an elimination
    pub computed: bool,
    /// From this count of steps on, [`Here::inside`] is set within the `⦃ ⦄` arguments of definitions and records, unless the goal may carry
    /// data. `simp` counts such places in `tc.matcher.lacked`; what was found there is reused only where look-ups are barred too.
    pub not_inside: Option<u64>,
    /// a shared value that gets replaced is offered anew at each of its places
    pub apart: bool,
    /// past this count of steps the round gives up: it has no body, and sets `tc.matcher.cut_short`
    pub breaks_off_at: u64,
}

/// The outcome of a round.
#[derive(Default)]
pub struct Round {
    /// the rebuilt goal, in the round's context and not yet checked; none if nothing was replaced or the round gave up
    pub body: Option<Tm>,
    /// how many places were replaced, counted by the tree: more than [`Rules::at`] gave terms if a shared value was among them
    pub places: u64,
    /// the changed terms on which a projection or an eliminator now waits
    pub waited_on: Set<Tm>,
    /// each place that got its changed term from an earlier one: its context, the term, its type
    pub shared: Vec<(Cx, Tm, Val)>,
    /// the cases of a stuck eliminator were passed, so [`How::cases`] may find more
    pub passed_cases: bool,
    /// a call stayed that [`How::computed`] may open
    pub may_hide: bool,
}

/// The steps, or nodes, that each later and wider look may take (s4 §4.13).
pub const IN_THE_CASES: u64 = 100_000;

/// Whether `w` tells its own type or sort, so that none need be kept beside it. So do neutrals, type formers but for universes, formal
/// compositions and coercions, and declared constants and eliminators that await arguments.
pub fn typed_by_itself(tc: &Tc, w: Val) -> bool {
    use Kind::*;
    w.neutral()
        || w.tag() == Tag::Pi
        || tc.m.kind_of(w).is_some_and(|kind| {
            matches!(kind, Data | Record | RecTy | Ext | Sub | V | HComType)
                || matches!(kind, FHCom | FCoe)
                || matches!(kind, Cases | ElimPart | DataPart | RecordPart | PathConPart)
        })
}
