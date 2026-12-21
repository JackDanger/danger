// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's telescope, and the match of its texts against types in hand: what the match forces is taken before a blank is made.
//!
//! The match refuses nothing. Where it cannot tell, it stops, blanks are made, and the unifier decides.

use crate::levels::UNMADE;
use crate::unify::Pair;
use crate::wait::Role;
use crate::{Cx, El, Out};
use antt_tree::Place;
use antt_tree::finding::{BlankOrigin, Thing};
use antt_tree::syntax::TmId;
use antt_values::level::{FIRST_BLANK, MAX_WRITTEN, MOST_PARAMETERS};
use antt_values::term::LEVEL;
use antt_values::view::Sort;
use antt_values::{
    BitSet, BlankId, ConId, DefId, Lenv, Level, Levels, Name, Node, Open, Scope, Tag, Tm, Val, View,
};

/// After so many failed matches in one call, failures are remembered.
const MISSES: i32 = 64;
/// The table is emptied at this size.
const KEPT_MISSES: usize = 1 << 17;
/// How often the type in hand is unfolded to reach the head that the text has.
const LAYERS: u32 = 16;

/// What stands at a place of the telescope.
#[derive(Clone, Copy)]
pub enum At {
    /// an implicit argument that is left out
    Omitted(Name),
    /// a part of the type that a constructor states
    Stated,
    Instance(Name),
    /// an instance argument for which the match has found what the types say
    Said(Name),
    /// a written `_`
    Blank(TmId),
    Text(TmId),
    /// a term in hand and its type
    Have(Out, Val),
    /// a text that was inferred: its type has still to meet the domain
    Owed(TmId, Out, Val),
    /// at the end of the spine: with the implicit place for whose sake it is put in
    Proof(Option<crate::skeleton::Implicit>),
    /// the match has found its value
    Found,
    Done(Tm),
}

#[derive(Clone, Copy)]
pub struct Slot {
    pub dom: Tm,
    pub is: At,
    /// the application up to the argument that is written here or next
    pub at: Place,
    /// the argument is given by its binder's name
    pub by_name: bool,
    /// it was found applied, or where unfolding would meet it so, and is written so
    pub applied: bool,
    /// of one that was found: the name that is left out, or the `_`
    pub was: Option<Result<Name, TmId>>,
    /// of an instance: a place that its type names, which was not known when it was last asked for
    pub lacks: Option<u32>,
}

/// The level arguments of a constant.
#[derive(Clone, Copy)]
pub struct LevelArgs {
    /// in place of one that is not known stands a level that nothing reads
    pub all: Levels,
    /// how many of the last ones the text leaves out
    pub left_out: u32,
    /// some parameter has a bound
    pub bounded: bool,
    /// they are those of a definition that is derived for the call's head
    pub derived: bool,
}

/// A telescope, as far as the text shows its binders. Its values lie in the run's list from `base` on.
pub struct Call {
    pub base: usize,
    /// where its slots begin in the run's list
    pub first: usize,
    pub len: usize,
    pub cod: Tm,
    /// holds len − 1 − p if the value at place p is not known
    pub unknown: BitSet,
    /// holds len − 1 − p if a later type names place p
    pub named: BitSet,
    /// the places at which an instance may be owed
    pub instances: BitSet,
    /// the places at which what stands may name a binder that a section or a short constructor takes after it
    pub sees: BitSet,
    pub levels: LevelArgs,
    /// the level arguments that are not known yet
    pub open: BitSet,
    /// where the run's list has them, if some are not known
    pub found: std::ops::Range<usize>,
    /// what the texts are read under; `stale`: a level has been found since
    pub scope: Scope,
    pub stale: bool,
    /// the level arguments that the text leaves out, and whether a blank has been made for one
    pub left_out: (BitSet, bool),
    /// how many places and levels have become known
    pub known: u32,
    /// rises when a level, or a place that a type names, gets a value
    pub tells: u32,
    /// what a walk to the goal needs, as in `named`; and the places whose domains have been read for that
    pub walked: Option<(BitSet, BitSet)>,
    /// the places for which a question has needed an unknown, each after those that its type names; and the levels
    pub stand_ins: (Vec<(usize, BlankId)>, BitSet),
    /// failed matches, counted up to `MISSES`; negative while remembering is off
    pub misses: i32,
    pub head: Thing,
    pub head_at: Place,
    /// how many blanks and level blanks there were before it
    pub born: [u32; 2],
    pub con: Option<ConId>,
    /// it is short of fields, and so a function
    pub short: bool,
    /// the kernel finds the result's type from the term, as far as it is compared with a goal
    pub states: bool,
    /// how many places the parameters of the blocks around take
    pub blocks: u32,
}

impl Call {
    /// The index of place p under all places, and the place of an index.
    #[inline]
    pub fn index(&self, p: usize) -> usize {
        self.len - 1 - p
    }

    #[inline]
    pub fn is_known(&self, p: usize) -> bool {
        !self.unknown.has(self.index(p))
    }

    #[inline]
    pub fn is_named(&self, p: usize) -> bool {
        self.named.has(self.index(p))
    }
}

/// Where a text stands: under so many places, and so many binders of its own, which it does not name. The match opens no binder.
#[derive(Clone, Copy)]
struct Under(usize, u32);

impl<'h> El<'_, 'h> {
    pub fn slot(&self, c: &Call, p: usize) -> Slot {
        self.calls.slots[c.first + p]
    }

    pub fn slot_is(&mut self, c: &Call, p: usize, is: At) {
        self.calls.slots[c.first + p].is = is;
    }

    pub fn value_at(&self, c: &Call, p: usize) -> Val {
        self.calls.values[c.base + p]
    }

    pub fn know(&mut self, c: &mut Call, p: usize, v: Val) {
        if v != Val::NONE {
            self.calls.values[c.base + p] = v;
        }
        c.unknown.remove(c.index(p));
        c.known += 1;
        c.tells += u32::from(c.is_named(p));
    }

    /// The level parameters that a text names.
    fn levels_in(&mut self, t: Tm) -> BitSet {
        let terms = self.m.terms;
        if terms.flags(t) & LEVEL == 0 {
            return BitSet::NONE;
        }
        if let Some(known) = self.calls.levels_in.get(&t) {
            return known.clone();
        }
        self.m.meter.probe();
        let all = |ls: &[Level]| {
            let named = ls.iter().flat_map(|&l| terms.level_pairs(l));
            let parameters = named.filter(|it| it.0 < MOST_PARAMETERS);
            BitSet::from_iter(parameters.map(|it| it.0 as usize))
        };
        let found = match terms.node(t) {
            Node::Type(l) => all(&[l]),
            Node::Def(_, ls)
            | Node::Data(_, _, ls)
            | Node::Elim(_, _, ls, ..)
            | Node::PathCon(_, ls)
            | Node::Record(_, ls) => all(terms.levels(ls)),
            Node::Moved(inner, at) => {
                (at.iter()).fold(self.levels_in(inner), |m, &a| m.or(&self.levels_in(a)))
            }
            _ => (terms.kids(t)).fold(BitSet::NONE, |m, k| m.or(&self.levels_in(k.0))),
        };
        self.m.meter.walk(found.words() as u64 - 1);
        self.calls.levels_in.insert(t, found.clone());
        found
    }

    /// The unknown levels that a text of the call names.
    #[inline(always)]
    pub fn open_levels(&mut self, c: &Call, t: Tm) -> BitSet {
        if c.open.is_empty() || self.m.terms.flags(t) & LEVEL == 0 {
            BitSet::NONE
        } else if c.found.len() == 1 {
            c.open.clone()
        } else {
            c.open.and(&self.levels_in(t))
        }
    }

    /// The unknown places that a text under the first `k` places names, as indices there.
    #[inline(always)]
    pub fn unknown_in(&mut self, c: &Call, k: usize, t: Tm) -> BitSet {
        self.m.variables_among_from(t, 0, &c.unknown, c.len - k)
    }

    /// Whether the text names an unknown place.
    #[inline(always)]
    pub fn lacks_a_place(&mut self, c: &Call, k: usize, t: Tm) -> bool {
        self.m.names_among_from(t, 0, &c.unknown, c.len - k)
    }

    /// Adds the places that a text under the first `k` of `len` places names, as indices under all.
    #[inline(always)]
    pub fn note_places(&mut self, [k, len]: [usize; 2], t: Tm, to: &mut BitSet) {
        to.add_up(&self.m.variables_below(t, k), len - k);
    }

    /// Whether a text under the first `k` places names something unknown.
    #[inline]
    pub fn lacks(&mut self, c: &Call, k: usize, t: Tm) -> bool {
        self.lacks_under(c, Under(k, 0), t)
    }

    #[inline(always)]
    fn lacks_under(&mut self, c: &Call, Under(k, d): Under, t: Tm) -> bool {
        self.m.names_among_from(t, d, &c.unknown, c.len - k)
            || !c.open.is_empty()
                && self.m.terms.flags(t) & LEVEL != 0
                && (c.found.len() == 1 || self.names_an_open_level(c, t))
    }

    fn names_an_open_level(&mut self, c: &Call, t: Tm) -> bool {
        match self.calls.levels_in.get(&t) {
            Some(known) => c.open.meets(known),
            None => c.open.meets(&self.levels_in(t)),
        }
    }

    /// The level arguments.
    pub fn instance(&mut self, c: &mut Call) -> Lenv {
        if std::mem::take(&mut c.stale) {
            let levels = self.m.levels(&self.calls.levels[c.found.clone()]);
            c.scope.lv = Lenv::new(levels, c.scope.lv.held());
        }
        c.scope.lv
    }

    fn read_under(&mut self, c: &mut Call, Under(k, d): Under, t: Tm) -> Val {
        self.instance(c);
        // (the call's values are the last of the list, and what stands for its own binders is not read)
        let end = c.base + k + d as usize;
        if self.calls.values.len() < end {
            self.calls.values.resize(end, Val::STAR);
        }
        self.m
            .eval_with(c.scope, &self.calls.values[c.base..end], t)
    }

    /// The value of a text under the first `k` places, which names nothing unknown.
    pub fn read(&mut self, c: &mut Call, k: usize, t: Tm) -> Val {
        self.read_under(c, Under(k, 0), t)
    }

    /// The type `t`, under the first `k` places, against the type `v`. `true`: they are equal.
    pub fn fit(&mut self, cx: Cx, c: &mut Call, k: usize, t: Tm, v: Val) -> bool {
        self.fits(cx, c, Under(k, 0), t, v, false)
    }

    /// A declared type that lacks levels alone, against a type that is not computed: equal types lie in one universe, which may tell them
    /// all.
    fn by_universes(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val) -> bool {
        let (l, ls) = match self.m.terms.node(self.m.terms.head_of(t)) {
            _ if self.m.names_among_from(t, u.1, &c.unknown, c.len - u.0) => return false,
            Node::Data(d, _, ls) => (self.m.data(d).universe, ls),
            Node::Record(r, ls) => (self.m.record(r).universe, ls),
            _ => return false,
        };
        // (for words, a type that is soon computed speaks for itself)
        if self.wording && (self.m.within(4096, |m| m.force(v))).is_some_and(|it| !it.neutral()) {
            return false;
        }
        let l = self.m.level_in(Lenv::new(ls, Default::default()), l);
        match self.m.sort_of(cx.depth(), v) {
            Sort::Kan(theirs) => self.level_fits(c, l, theirs) && !self.lacks_under(c, u, t),
            _ => false,
        }
    }

    /// `typed`: the two are known to have one type. Else they are types.
    fn fits(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val, typed: bool) -> bool {
        self.m.meter.probe();
        if !self.lacks_under(c, u, t) {
            let own = self.read_under(c, u, t);
            return own == v || self.m.open(own) == self.m.open(v);
        }
        if c.misses < MISSES {
            let held = self.fits_anew(cx, c, u, t, v, typed);
            c.misses += i32::from(!held);
            if c.misses == MISSES {
                self.calls.missed.clear();
            }
            return held;
        }
        self.fits_as_before(cx, c, u, t, v, typed)
    }

    #[cold]
    fn fits_as_before(
        &mut self,
        cx: Cx,
        c: &mut Call,
        u: Under,
        t: Tm,
        v: Val,
        typed: bool,
    ) -> bool {
        // (a failure holds until a place, level or blank changes)
        let [places, levels] = [&c.unknown, &c.open].map(|it| it.len() as u32);
        let now = [c.known, self.m.moves(), places, levels];
        let key = ([c.base, u.0], u.1, t, v, typed);
        if self.calls.missed.get(&key) == Some(&now) {
            self.m.deeper();
            self.calls.met_again += 1;
            return false;
        }
        let held = self.fits_anew(cx, c, u, t, v, typed);
        if !held {
            let (all, most) = (&mut self.calls.missed, &mut self.calls.most_missed);
            if all.len() == KEPT_MISSES {
                all.clear();
                // (few hits: remember nothing for a while)
                if std::mem::take(&mut self.calls.met_again) < KEPT_MISSES / 16 {
                    c.misses = -32 * KEPT_MISSES as i32;
                }
            }
            all.insert(key, now);
            if all.len() > *most {
                *most = all.len();
                self.m.holds_beside(3 * size_of_val(&(key, now)));
            }
        }
        held
    }

    fn fits_anew(&mut self, cx: Cx, c: &mut Call, u: Under, t: Tm, v: Val, typed: bool) -> bool {
        self.m.deeper();
        let (terms, v) = (self.m.terms, self.m.open(v));
        let (head, ref args) = terms.applied(t);
        match terms.node(head) {
            Node::Var(x) if args.is_empty() => {
                self.assign(cx, c, u.0 - 1 - (x - u.1) as usize, v, typed)
            }
            Node::Def(d, ls) => self.fits_call(cx, c, u, d, ls, args, v, typed),
            Node::Data(..) | Node::Record(..) if v.waits() && self.by_universes(cx, c, u, t, v) => {
                false
            }
            Node::Data(d, sort, ls) => {
                let v = self.m.former(v);
                match self.m.view(v) {
                    View::Data(e, s, lv, parts) if (e, s, parts.len()) == (d, sort, args.len()) => {
                        let tele = self.m.type_of_reference(head);
                        self.levels_fit(c, ls, lv.levels(), None)
                            && self.places_fit(cx, c, u, tele, args, v, None)
                    }
                    _ => false,
                }
            }
            Node::Record(r, ls) => {
                let v = self.m.former(v);
                match self.m.view(v) {
                    View::Record(e, lv, parts) if (e, parts.len()) == (r, args.len()) => {
                        let tele = self.m.type_of_reference(head);
                        self.levels_fit(c, ls, lv.levels(), None)
                            && self.places_fit(cx, c, u, tele, args, v, None)
                    }
                    _ => false,
                }
            }
            _ if !args.is_empty() => self.fits_spine(cx, c, u, head, args, v, typed),
            Node::Type(l) => {
                let v = self.m.former(v);
                matches!(self.m.view(v), View::Type(theirs) if self.level_fits(c, l, theirs))
            }
            Node::Pi(a, b) => {
                let v = self.m.former(v);
                let faceless = |t| !matches!(terms.node(t), Node::PrfSort(_) | Node::CofSort);
                match self.m.view(v) {
                    View::Pi(x, y) if faceless(a) && faceless(x) => {
                        self.telescope_fits(cx, c, u, &[a, b], v, &[x, y])
                    }
                    _ => false,
                }
            }
            Node::RecTy(labels, fields) => {
                let v = self.m.former(v);
                match self.m.view(v) {
                    View::RecTy(own, theirs) if own == labels => {
                        self.telescope_fits(cx, c, u, fields, v, theirs)
                    }
                    _ => false,
                }
            }
            Node::Ext(n, family, faces) => {
                let v = self.m.former(v);
                matches!(self.m.view(v), View::Ext(m, _, theirs) if (m, theirs.len()) == (n, faces.len()))
                    && self.cube_fits(cx, c, u, (family, faces), v)
            }
            Node::Con(con, fields) => {
                let v = self.m.force(v);
                match self.m.as_con(v) {
                    // a field's type may name those before it
                    Some((other, parts)) if other == con => (fields.iter().zip(parts.iter()))
                        .all(|(&t, v)| self.fits(cx, c, u, t, v, true)),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// The text `t` against the text `other` of a closure, both under `n` more binders, if neither names one.
    fn fits_under(
        &mut self,
        cx: Cx,
        c: &mut Call,
        (u, n): (Under, u32),
        [t, other]: [Tm; 2],
        closure: Val,
        typed: bool,
    ) -> bool {
        if self.m.names_inner(t, n as usize) || self.m.names_inner(other, n as usize) {
            return false;
        }
        let (scope, end) = (self.m.scope_of(closure), self.calls.values.len());
        self.calls.values.resize(end + n as usize, Val::ZERO);
        let v = self.m.eval_with(scope, &self.calls.values[end..], other);
        self.calls.values.truncate(end);
        self.fits(cx, c, Under(u.0, u.1 + n), t, v, typed)
    }

    /// Types, each under those before it, against the like parts of a closure.
    fn telescope_fits(
        &mut self,
        cx: Cx,
        c: &mut Call,
        u: Under,
        own: &[Tm],
        closure: Val,
        theirs: &[Tm],
    ) -> bool {
        (own.iter().zip(theirs).zip(0..)).fold(true, |held, ((&t, &other), k)| {
            held & self.fits_under(cx, c, (u, k), [t, other], closure, false)
        })
    }

    /// The families, and then the ends.
    fn cube_fits(
        &mut self,
        cx: Cx,
        c: &mut Call,
        u: Under,
        own: (Tm, &[[Tm; 2]]),
        cube: Val,
    ) -> bool {
        let View::Ext(n, family, faces) = self.m.view(cube) else {
            unreachable!()
        };
        self.fits_under(cx, c, (u, n), [own.0, family], cube, false)
            && (own.1.iter().zip(faces)).fold(true, |held, (&[phi, t], &[psi, other])| {
                held & (phi == psi && self.fits_under(cx, c, (u, n), [t, other], cube, true))
            })
    }

    fn found(&mut self, cx: Cx, c: &mut Call, p: usize, v: Val) -> bool {
        let v = self.with_helpers_written_out(cx, v);
        let v = self.m.kept_for(cx.k, v, Val::NONE, None);
        let is = match self.slot(c, p).is {
            At::Instance(name) => At::Said(name),
            _ => {
                self.types_give(v);
                At::Found
            }
        };
        self.calls.slots[c.first + p].was = match self.slot(c, p).is {
            At::Omitted(name) => Some(Ok(name)),
            At::Blank(e) => Some(Err(e)),
            _ => None,
        };
        self.slot_is(c, p, is);
        self.know(c, p, v);
        true
    }

    /// The value at place `p` is forced to be `v`.
    fn assign(&mut self, cx: Cx, c: &mut Call, p: usize, v: Val, typed: bool) -> bool {
        let (slot, v) = (self.slot(c, p), self.m.to_call(v));
        let hole = |el: &mut Self| el.m.blocker(v).is_some_and(|b| el.role(b) == Role::Hole);
        if !may_be_found(slot.is) || hole(self) {
            return false;
        }
        if !typed || self.lacks(c, p, slot.dom) {
            let fits = match self.m.node(slot.dom) {
                Node::Type(l) => self.lies_in(c, l, cx.depth(), v),
                _ if typed && v.neutral() => {
                    let ty = self.m.type_of(v);
                    self.fit(cx, c, p, slot.dom, ty);
                    true
                }
                _ => false,
            };
            if !fits || self.lacks(c, p, slot.dom) {
                return false;
            }
        }
        let v = self.as_a_solution(v);
        self.tell_as_the_place(cx, c, p, v);
        self.found(cx, c, p, v)
    }

    /// For words: a blank of the call's arguments that is found for an omitted place is told as that place, and one that a constructor has
    /// stated as a part of it. A written `_` is told as solved.
    fn tell_as_the_place(&mut self, cx: Cx, c: &mut Call, p: usize, v: Val) {
        use BlankOrigin::{Refined, StatedByCon};
        let (slot, born, v) = (self.slot(c, p), c.born[0], self.m.open(v));
        let by = self.told.matched.map(|it| it.0).or(self.told.met);
        if let (At::Blank(e), Some(by), true) = (slot.is, by, self.wording) {
            let (dom, at) = (self.read(c, p, slot.dom), self.tree.at(e));
            let it = self.blank(cx, dom, at, BlankOrigin::Written, Role::Free).0;
            self.m.solve(it, v, None);
            self.told.solved_at.insert(it.0, by);
        }
        let At::Omitted(name) = slot.is else {
            return;
        };
        let young = |el: &Self, x: Val| match el.m.view(x) {
            View::Blank(b, _) if b.0 >= born && el.role(b) == Role::Free && el.is_open(b) => {
                Some(b)
            }
            _ => None,
        };
        let what = self.of_an_omitted(c, name);
        if let (Some((by, call)), None) = (self.told.matched, c.con)
            && self.wording
            && !self.lacks(c, p, slot.dom)
            && self.m.open_in(v) == Open::Nothing
        {
            let (at, is) = (slot.at, [self.read(c, p, slot.dom), v]);
            (self.told.found).push(crate::told::FoundByAMatch {
                cx,
                call,
                at,
                what,
                is,
                by,
            });
        }
        if let Some(b) = young(self, v) {
            return self.tell_as(b, slot.at, what);
        }
        let (View::Data(..), mut whole) = (self.m.view(v), None) else {
            return;
        };
        for x in self.m.parts(v).from(2).iter() {
            let x = self.m.open(x);
            let Some(b) = young(self, x) else { continue };
            match self.origin(b).what {
                Refined { from, .. } if from.0 >= born => {
                    self.tell_as(BlankId(from.0), slot.at, what)
                }
                StatedByCon { part, .. } => {
                    let from = *whole.get_or_insert_with(|| {
                        let dom = self.read(c, p, slot.dom);
                        let it = self.blank(cx, dom, slot.at, what, Role::Free).0;
                        self.m.solve(it, v, None);
                        crate::told::blank(it)
                    });
                    self.tell_as(b, self.origin(b).at, Refined { from, part });
                }
                _ => {}
            }
        }
    }

    /// The type lies in the universe that is written `l`.
    fn lies_in(&mut self, c: &mut Call, l: Level, depth: u32, ty: Val) -> bool {
        matches!(self.m.sort_of(depth, ty), Sort::Kan(theirs) if self.level_fits(c, l, theirs))
    }

    fn level_fits(&mut self, c: &mut Call, l: Level, theirs: Level) -> bool {
        let (terms, theirs) = (self.m.terms, self.m.solved_level(theirs));
        let open = |x: (u32, u64)| c.open.has(x.0 as usize);
        if !terms.level_pairs(l).any(open) {
            let lv = self.instance(c);
            let own = self.m.level_in(lv, l);
            return self.m.solved_level(own) == theirs;
        }
        let mut unknown = terms.level_pairs(l).filter(|&x| open(x));
        let (Some((p, _)), None) = (unknown.next(), unknown.next()) else {
            return false;
        };
        let plain = !c.levels.bounded && terms.atom(l) == Some((p, 0)) && !terms.has_blank(theirs);
        let found = if plain {
            Some(theirs)
        } else {
            self.level_by_the_rules(c, l, p, theirs)
        };
        let Some(found) = found.filter(|&l| terms.level_constant(l) <= MAX_WRITTEN) else {
            return false;
        };
        // (a constructor states a level of its blocks that is open by a blank of its own)
        if terms.has_blank(found) && p < self.of_its_blocks(c.head).0 {
            return false;
        }
        if let Some((theirs, 0)) = terms.atom(found)
            && theirs >= FIRST_BLANK + c.born[1]
            && c.con.is_none()
            && !self.is_stated_at_a_blocks_level(theirs - FIRST_BLANK)
        {
            let what = self.of_a_level_left_out(c.head, p as usize);
            self.tell_level_as(theirs, c.head_at, what);
            c.left_out.1 = true;
        }
        self.left_out_as(found);
        self.calls.levels[c.found.start + p as usize] = found;
        c.open.remove(p as usize);
        (c.stale, c.known, c.tells) = (true, c.known + 1, c.tells + 1);
        true
    }

    fn level_by_the_rules(&mut self, c: &Call, l: Level, p: u32, theirs: Level) -> Option<Level> {
        let mut all = self.calls.levels[c.found.clone()].to_vec();
        let bound = match c.head {
            _ if c.levels.bounded
                && (c.open.iter().next() < Some(p as usize) || self.m.terms.has_blank(theirs)) =>
            {
                return None;
            }
            Thing::Item(g) if c.levels.bounded => self.bound_at(g, &all[..p as usize]),
            _ => None,
        };
        let new = self.m.level_param(UNMADE);
        let new = bound.map_or(new, |l| self.m.level_max(l, new));
        let mut at = |el: &mut Self, it| {
            all[p as usize] = it;
            let all = el.m.levels(&all);
            let own = el.m.inst_level(l, all);
            el.m.solved_level(own)
        };
        let own = at(self, new);
        let found = self.forced_level(own, bound, theirs)?;
        (at(self, found) == theirs).then_some(found)
    }

    /// `forced`: the places at which equal levels are implied. None: at all of them.
    fn levels_fit(
        &mut self,
        c: &mut Call,
        own: Levels,
        theirs: Levels,
        forced: Option<&BitSet>,
    ) -> bool {
        let terms = self.m.terms;
        if own == Levels::NONE {
            return true;
        }
        let (own, theirs) = (terms.levels(own), terms.levels(theirs));
        let mut held = true;
        for (k, (&l, &m)) in own.iter().zip(theirs).enumerate() {
            let open = |x: (u32, u64)| c.open.has(x.0 as usize);
            let may = forced.is_none_or(|it| it.has(k)) || !terms.level_pairs(l).any(open);
            held &= may && self.level_fits(c, l, m);
        }
        held
    }

    /// The arguments of one head. No place is run while one that its type names has not held. `tele`: the head's type as it is written.
    /// `some`: the forced places, and those that the head holds applied. None: all are forced, none applied.
    fn places_fit(
        &mut self,
        cx: Cx,
        c: &mut Call,
        u: Under,
        tele: Option<Tm>,
        args: &[Tm],
        other: Val,
        some: Option<[&BitSet; 2]>,
    ) -> bool {
        let theirs = self.m.parts(other);
        let theirs = theirs.from(theirs.len() - args.len());
        let (mut waits, mut later, mut rests) = (BitSet::NONE, BitSet::NONE, Vec::new());
        for (k, (&t, v)) in args.iter().zip(theirs.iter()).enumerate() {
            let (lacks, forced) = (
                self.lacks_under(c, u, t),
                some.is_none_or(|it| it[0].has(k)),
            );
            if lacks && !forced {
                waits.add(k);
                later.add(k);
                continue;
            }
            let rests = |tele| {
                (self.m).places_named(tele, args.len() * usize::from(rests.is_empty()), &mut rests);
                rests[k].meets(&waits)
            };
            if lacks && !waits.is_empty() && tele.is_none_or(rests) {
                waits.add(k);
                continue;
            }
            let held = match self.m.node(t) {
                Node::Var(x) if lacks && !self.m.open(v).neutral() => {
                    let p = u.0 - 1 - (x - u.1) as usize;
                    let dom = self.slot(c, p).dom;
                    if self.lacks(c, p, dom) {
                        let ty = self.m.function(other).0;
                        let ty = self.m.along(ty, theirs.to(k), true);
                        self.fit(cx, c, p, dom, ty);
                    }
                    self.fits(cx, c, u, t, v, true)
                }
                _ => self.fits(cx, c, u, t, v, true),
            };
            if !held {
                let first = waits.is_empty();
                waits.add(k);
                // (a refusal shows nothing that was read off behind the place that differs)
                if self.wording && forced && !self.lacks_under(c, u, t) {
                    let (own, ty) = (self.read_under(c, u, t), self.m.function(other).0);
                    let ty = self.m.along(ty, theirs.to(k), true);
                    let pair = Pair::at(cx, ty.some(), own, v);
                    if first && self.differ_for_words(pair) {
                        return false;
                    }
                }
            } else if lacks
                && some.is_some_and(|it| it[1].has(k))
                && let Some(x) = self.m.terms.var(t)
            {
                self.calls.slots[c.first + u.0 - 1 - (x - u.1) as usize].applied = true;
            }
        }
        for k in later.iter() {
            if !self.lacks_under(c, u, args[k]) && self.fits(cx, c, u, args[k], theirs.get(k), true)
            {
                waits.remove(k);
            }
        }
        waits.is_empty()
    }

    /// Whether conversion looks into the value `v`, which is stuck or a call.
    fn is_read(&mut self, cx: Cx, v: Val) -> bool {
        let ty = self.m.type_of(v);
        self.m.is_read(cx.depth(), ty) == antt_values::conv::Reads::Yes
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "bindings are in the key of the session"
    )]
    fn fits_call(
        &mut self,
        cx: Cx,
        c: &mut Call,
        u: Under,
        d: DefId,
        ls: Levels,
        args: &[Tm],
        mut v: Val,
        typed: bool,
    ) -> bool {
        for _ in 0..LAYERS {
            if v.tag() != Tag::Call || self.m.precedence(DefId(self.m.aux(v)), d).is_le() {
                break;
            }
            let next = self.m.step(v);
            v = self.m.open(next);
        }
        let (View::Call(e, lv, parts) | View::Rigid(e, lv, parts)) = self.m.view(v) else {
            return false;
        };
        if (e, parts.len()) != (d, args.len()) || self.m.is_op(d) {
            return false;
        }
        let tele = self.m.type_text(d);
        let forced = (!v.stuck() || self.m.lacks_its_body(d)).then(|| {
            let forced = self.m.forced_of(d, lv.held(), args.len());
            let levels = self.m.lone_parameters(forced.levels);
            [forced.places, forced.applied, levels]
        });
        let places = forced.as_ref().map(|it| [&it[0], &it[1]]);
        let levels = forced.as_ref().map(|it| &it[2]);
        if typed && !self.m.shows_read(tele) && !self.is_read(cx, v) {
            return false;
        }
        // (at levels that are known and differ the arguments have other types)
        let held = self.levels_fit(c, ls, lv.levels(), levels);
        let head = self.m.reference(Node::Def(d, ls));
        (held || !self.open_levels(c, head).is_empty())
            && self.places_fit(cx, c, u, Some(tele), args, v, places) & held
    }

    /// A variable, or a field of one, at arguments.
    fn fits_spine(
        &mut self,
        cx: Cx,
        c: &mut Call,
        u: Under,
        head: Tm,
        args: &[Tm],
        v: Val,
        typed: bool,
    ) -> bool {
        if self.lacks_under(c, u, head) {
            return false;
        }
        let f = self.read_under(c, u, head);
        let f = self.m.open(f);
        if !f.stuck() || self.m.blocker(f).is_some() {
            return false;
        }
        let v = self.m.force(v);
        let View::App(g, parts) = self.m.view(v) else {
            return false;
        };
        parts.len() == args.len()
            && self.m.open(g) == f
            && (!typed || self.is_read(cx, v))
            && self.places_fit(cx, c, u, None, args, v, None)
    }
}

fn may_be_found(is: At) -> bool {
    matches!(
        is,
        At::Omitted(_) | At::Stated | At::Blank(_) | At::Instance(_)
    )
}
