// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The visit of one place: what is asked of the seeker, in which order, and what is remembered of a value that stands at several places.

use super::told::Step;
use super::{Ty, Way, typed_by_itself};
use crate::calls::{Reading, Shown};
use crate::matcher::Ends;
use crate::no::Part;
use crate::written::{How, Written};
use crate::{Res, Tc};
use antt_values::limit::{Limit, limit};
use antt_values::{Cx, DefId, Held, Map, Name, Node, Ren, Set, Subst, Tag, Tm, Val};
use std::rc::Rc;

/// How deep places may nest; past this the walk ends at `Limit::Nesting`.
const NESTING: u32 = 305_000;

/// In which order a value and its parts are met. Proofs turn on it: the first place that fits decides a lemma's arguments.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Order {
    /// from the outside in: `f a b`, `f a`, `f`, `a`, `b`
    Pattern,
    /// from the outside in: `f a b`, `b`, `f a`, `a`, `f`
    Term,
    /// from the inside out: `b`, `a`, `f`, `f a`, and `f a b` if none of these has changed
    Round,
}

/// What the surroundings make of a place.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Role {
    Plain,
    /// what an eliminator, a projection or a stuck form of the cube waits on: η shows no field of it
    Waited,
    /// a V type's equivalence, which is visited without its type; it carries the left type for `Map`
    Equivalence(Val),
    /// the first field of an equivalence, a function: the left type is the type of its variable
    Map(Val),
}

/// A value in a goal, with what surrounds it.
#[derive(Clone, Copy)]
pub(crate) struct Place {
    pub cx: Cx,
    /// as it was given: perhaps not yet computed
    pub v: Val,
    pub ty: Ty,
    pub way: Way,
    pub role: Role,
}

impl Place {
    /// Part number `k`, in the same context.
    pub fn part(&self, k: usize, v: Val, ty: Ty) -> Place {
        let (cx, way, role) = (self.cx, self.way.further(k as u32), Role::Plain);
        Place {
            cx,
            v,
            ty,
            way,
            role,
        }
    }

    /// Part number `k` of a type, itself a type, in the context `cx`.
    pub fn former(&self, k: usize, cx: Cx, v: Val) -> Place {
        self.part(k, v, Ty::Type).within(cx)
    }

    pub fn within(self, cx: Cx) -> Place {
        Place { cx, ..self }
    }
}

/// As what a place is put to the seeker.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Is {
    Whole,
    /// a head with some of its frames, by what comes next: an argument, dimensions, a projection or an eliminator
    Applied,
    AtDimensions,
    Projected,
    Eliminated,
    /// a field of a stuck record, which η shows
    Field,
}

/// The faces around the place in hand.
#[derive(Clone, Copy)]
pub(crate) struct Face {
    /// a new number each time a face is entered; 0 under no face
    pub id: u32,
    /// The `id` of the innermost face that can change what comes from the walk's first context, as the term that is sought does:
    /// it fixes a dimension of that context, or takes a cofibration or a symbol to hold. 0 if there is none.
    pub outer: u32,
    /// what all of them together put for dimensions
    pub under: Subst,
}

/// A mark of what a reading has left out: the cases of a stuck eliminator.
pub(crate) const PASSED_CASES: u8 = 1;
/// The same: what a call that stayed folded computes to.
pub(crate) const MAY_HIDE: u8 = 2;

/// What the visit of a value came to.
#[derive(Clone)]
pub(crate) struct Seen<K> {
    pub new: Option<Tm>,
    /// what it added to the walk's `count` and `marks`
    pub count: u64,
    pub marks: u8,
    /// what the seeker keeps
    pub own: K,
}

/// Under what a visit is remembered: the value, and its type, the faces and the role as far as the visit turns on them.
type Key = (Val, Ty, u32, Role);

/// What is remembered of a value.
enum Met<K> {
    /// nothing in it changes, wherever it stands
    Unchanged(Seen<K>),
    /// see `Walk::changed`: a new term holds at its depth alone, and some visits in their context alone
    Changed,
}

/// As `Tc::fold`, but by `Tc::way`, whose steps are paid once for each value.
pub(super) fn folded(tc: &mut Tc, v: Val) -> Val {
    let v = tc.m.open(v);
    if !v.waits() {
        return v;
    }
    let way = tc.way(v, 0);
    match way.end {
        Some(end) if way.calls.is_empty() => end,
        _ => tc.whole_at(&way, 0),
    }
}

/// What a walk is made for: it says what is passed by, what replaces a place, and when an earlier visit serves again.
pub(crate) trait Seeker: Sized {
    const ORDER: Order;
    /// a whole place of unknown type is put to `at` too
    const TRIES_UNTYPED: bool = false;
    /// an introduction that comes to be eliminated is projected or annotated
    const ANNOTATES: bool = true;
    /// its state before a value is visited, and what it keeps of the visit
    type Gauge: Copy;
    type Kept: Clone;

    /// The value need not be looked at. It is asked before anything is computed.
    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val) -> bool;
    /// The same, once its type is in hand.
    fn passes_by_at(_: &mut Walk<Self>, _: &mut Tc, _: &Place) -> bool {
        false
    }
    /// As `passes_by`, of a head with some of its frames and of a field that η shows.
    fn passes_a_front_by(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val) -> bool {
        Self::passes_by(w, tc, cx, v)
    }
    /// What replaces the place, whose value is `v`. `w.count` is the seeker's to raise.
    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>>;
    /// Whether a head with some of its frames is to be put to `at`. It is asked before the value and its type are made.
    fn tries(w: &mut Walk<Self>, tc: &mut Tc, is: Is) -> bool;
    fn gauge(w: &mut Walk<Self>, tc: &mut Tc) -> Self::Gauge;
    /// What to remember of the visit that began at `before`; `None` if it holds of this place alone. It is not asked once the walk has stopped.
    fn keeps(
        w: &mut Walk<Self>,
        tc: &mut Tc,
        p: &Place,
        before: Self::Gauge,
        new: Option<Tm>,
    ) -> Option<Self::Kept>;
    /// Whether an earlier visit of the value serves here. If so, the seeker repeats what that visit did to its state; the walk sees to its own counts.
    fn again(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, seen: &Seen<Self::Kept>) -> bool;
    /// The visit holds in the context of its place alone.
    fn holds_there_alone(_: &Self::Kept) -> bool {
        false
    }
    /// An earlier walk has shown that nothing changes in the value.
    fn is_quiet(_: &mut Walk<Self>, _: &mut Tc, _: &Place, _: Val) -> bool {
        false
    }
    /// A function is met again at a type that converts, as other values are. As a rule it is not: two such types can read its body differently.
    fn reads_functions_alike(_: &Walk<Self>) -> bool {
        false
    }
    /// The visit of a value that is new to the walk.
    fn anew(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        w.anew(tc, p, v)
    }
    /// The form whose parts are visited.
    fn shown(w: &mut Walk<Self>, tc: &mut Tc, v: Val) -> Res<Shown> {
        Ok(tc.shown(v, w.reading))
    }
    /// `work`, under the face that `s` solves; `w.face` has it already.
    fn under<'x, T>(
        w: &mut Walk<'x, Self>,
        tc: &mut Tc,
        _s: Subst,
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
    ) -> T {
        work(w, tc)
    }
    /// In which fields of stuck records to look; `None`: in none.
    fn ends(_: &mut Walk<Self>, _: &mut Tc) -> Option<Rc<Ends>> {
        None
    }
    /// A visit that left the value unchanged has taken so many steps.
    fn took(_: &mut Walk<Self>, _: Val, _steps: u64) {}
    /// The value of a place is left alone, and written as this term.
    fn leaves(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val, _: Tm) {}
    /// The cases of an eliminator have changed to this.
    fn writes_cases(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Tm) -> Res {
        Ok(())
    }
    /// A number for the faces around, as far as they bear on a visit: visits under different numbers are remembered apart.
    fn face(w: &Walk<Self>) -> u32 {
        match Self::ORDER {
            Order::Round => w.face.id,
            _ => w.face.outer,
        }
    }
    /// A changed term has come to stand under a projection or an eliminator.
    fn is_waited_on(_: &mut Walk<Self>, _: Tm) {}
    /// Whether `inside` is set within argument `k` of this head, one of the first 64.
    fn goes_inside(_: &mut Walk<Self>, _: &mut Tc, _head: Val, _k: usize) -> bool {
        false
    }
}

/// One walk over one goal.
pub(crate) struct Walk<'x, S: Seeker> {
    pub s: S,
    pub reading: Reading<'x>,
    /// the motives and cases of stuck eliminators are places
    pub cases: bool,
    /// [`crate::motive::Target::plain`]
    pub plain: bool,
    /// the context in which the walk began
    pub start: Cx,
    pub face: Face,
    /// the place lies within an argument in `⦃ ⦄`, for a seeker that cares (`goes_inside`)
    pub inside: bool,
    /// the computed reading has opened a call on the way to the place in hand
    pub opened: bool,
    /// nothing more is visited
    pub stop: bool,
    /// how many places were replaced; a shared value counts at each of its places
    pub count: u64,
    /// the places of unknown type; a value that is met again adds its own place, not those inside it
    pub untyped: u32,
    /// `PASSED_CASES` and `MAY_HIDE`
    pub marks: u8,
    /// the way to the place in hand, the definitions that were opened on it, and the names of the variables that it binds
    pub trail: Vec<Step>,
    /// (of each list so many)
    pub through: Vec<(Rc<[DefId]>, usize)>,
    pub names: Vec<Name>,
    /// the stuck calls in whose arguments the place lies, the innermost last
    pub around: Vec<DefId>,
    /// for a search, as in [`crate::motive::Found`]
    pub exposed: Vec<DefId>,
    pub kept: Vec<DefId>,
    pub skipped: Vec<Part>,
    pub written: Written,
    /// variables that have a type but give none to a spine that they head: its arguments are of unknown type
    pub blind: Set<Val>,
    /// a place of unknown type was entered, so a value may lack the type that it needs to be written
    guesses: bool,
    /// one did lack it
    unwritten: bool,
    /// the steps when the last place was entered
    began: u64,
    nested: u32,
    faces: u32,
    /// the memo of `is_too_large`
    pub(super) nodes: Map<(Tm, u32), u64>,
    /// the types at which a value was met in a context, no two of which convert
    types: Map<(Val, Val), Vec<Val>>,
    met: Map<Key, Met<S::Kept>>,
    changed: Map<(Key, u64), Seen<S::Kept>>,
}

impl<'x, S: Seeker> Walk<'x, S> {
    pub fn new(s: S, start: Cx, reading: Reading<'x>, (cases, plain): (bool, bool)) -> Self {
        Walk {
            s,
            reading,
            cases,
            plain,
            start,
            face: Face {
                id: 0,
                outer: 0,
                under: Subst::ID,
            },
            inside: false,
            opened: false,
            stop: false,
            count: 0,
            untyped: 0,
            marks: 0,
            trail: Vec::new(),
            through: Vec::new(),
            names: Vec::new(),
            around: Vec::new(),
            exposed: Vec::new(),
            kept: Vec::new(),
            skipped: Vec::new(),
            written: Written::default(),
            blind: Set::default(),
            guesses: false,
            unwritten: false,
            began: 0,
            nested: 0,
            faces: 0,
            nodes: Map::default(),
            types: Map::default(),
            met: Map::default(),
            changed: Map::default(),
        }
    }

    /// The goal, rebuilt; none if nothing in it has changed. Refused if a part that stays has no term for want of its type.
    pub fn over(&mut self, tc: &mut Tc, goal: Val) -> Res<Option<Tm>> {
        tc.ways.anew();
        let (cx, ty, way, role) = (self.start, Ty::Type, Way::ROOT, Role::Plain);
        let root = Place {
            cx,
            v: goal,
            ty,
            way,
            role,
        };
        let body = self.visit(tc, &root)?;
        match self.unwritten {
            true => Err(super::cube::lacks_its_type(tc)),
            false => Ok(body),
        }
    }

    pub fn visit(&mut self, tc: &mut Tc, p: &Place) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        if self.passes_by(tc, p.cx, p.v) {
            return Ok(None);
        }
        self.enter(tc, p)
    }

    /// The visit of a part, which lies one step further.
    pub fn part(&mut self, tc: &mut Tc, step: Step, p: &Place) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        self.trail.push(step);
        let new = self.visit(tc, p)?;
        self.trail.pop();
        Ok(new)
    }

    /// Whether the place needs no look. It is charged as any visit is, look or none, since callers stop at counts of steps.
    pub fn passes_by(&mut self, tc: &mut Tc, cx: Cx, v: Val) -> bool {
        self.began = tc.steps();
        if !self.stop {
            tc.spend(1);
            tc.m.deeper();
        }
        let passes = S::passes_by(self, tc, cx, v);
        if passes {
            S::took(self, v, tc.steps() - self.began);
        }
        passes
    }

    /// The visit of a place that is not passed by.
    pub fn enter(&mut self, tc: &mut Tc, p: &Place) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let began = self.began;
        if self.stop || S::passes_by_at(self, tc, p) {
            S::took(self, p.v, tc.steps() - began);
            return Ok(None);
        }
        self.guesses |= p.ty == Ty::Unknown;
        let v = folded(tc, p.v);
        if S::is_quiet(self, tc, p, v) {
            return Ok(None);
        }
        let key = self.key(tc, p, v);
        if let Some(new) = self.recalled(tc, p, key) {
            return Ok(new);
        }
        self.nested += 1;
        if self.nested > NESTING {
            limit(Limit::Nesting)
        }
        let before = (self.count, std::mem::take(&mut self.marks));
        let gauge = S::gauge(self, tc);
        let new = S::anew(self, tc, p, v)?;
        self.remember(tc, p, key, (before, gauge), new);
        if new.is_none() {
            S::took(self, p.v, tc.steps() - began);
        }
        self.nested -= 1;
        Ok(new)
    }

    fn key(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Key {
        let ty = match p.ty {
            Ty::Of(_) if typed_by_itself(tc, v) => match S::ORDER {
                // (a round offers a type that is an argument, and not one at `Ty::Type`)
                Order::Round => Ty::Of(Val::NONE),
                _ => Ty::Type,
            },
            Ty::Of(_) if v.tag() == Tag::Lam && !S::reads_functions_alike(self) => p.ty,
            Ty::Of(ty) => Ty::Of(self.type_met(tc, p.cx, (v, ty))),
            ty => ty,
        };
        let role = match p.role {
            Role::Waited if S::ORDER == Order::Round => Role::Plain,
            role => role,
        };
        (v, ty, S::face(self), role)
    }

    /// The first type at which the value was met in this context that converts with `ty`.
    fn type_met(&mut self, tc: &mut Tc, cx: Cx, (v, ty): (Val, Val)) -> Val {
        if v.tag() <= Tag::Con0 {
            return ty;
        }
        let met = self.types.entry((v, cx.env.list)).or_default();
        let known = (met.iter().find(|&&it| it == ty))
            .or_else(|| (met.iter()).find(|&&it| tc.m.conv_ty(cx.depth as usize, it, ty)));
        known.copied().unwrap_or_else(|| {
            tc.m.holds_beside(size_of::<((Val, Val), Vec<Val>, Val)>());
            met.push(ty);
            ty
        })
    }

    #[inline(never)]
    fn recalled(&mut self, tc: &mut Tc, p: &Place, key: Key) -> Option<Option<Tm>> {
        let seen = match self.met.get(&key)? {
            Met::Unchanged(seen) => seen.clone(),
            Met::Changed => (self.changed.get(&(key, p.cx.env.list.0)))
                .or_else(|| self.changed.get(&(key, p.cx.depth.into())))?
                .clone(),
        };
        tc.m.tick();
        S::again(self, tc, p, &seen).then_some(())?;
        self.count = self.count.saturating_add(seen.count);
        self.untyped += u32::from(p.ty == Ty::Unknown);
        self.marks |= seen.marks;
        Some(seen.new)
    }

    #[inline(never)]
    fn remember(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        key: Key,
        (before, gauge): ((u64, u8), S::Gauge),
        new: Option<Tm>,
    ) {
        let marks = self.marks;
        self.marks |= before.1;
        let kept = (!self.stop).then(|| S::keeps(self, tc, p, gauge, new));
        let Some(own) = kept.flatten() else { return };
        let count = self.count - before.0;
        let seen = Seen {
            new,
            count,
            marks,
            own,
        };
        tc.m.holds_beside(size_of::<(Key, Met<S::Kept>)>() * 2);
        // (a context's word and a depth cannot be mistaken: the word is 0 at depth 0, and else far above any depth)
        let at = match S::holds_there_alone(&seen.own) {
            true => Some(p.cx.env.list.0),
            false if matches!(self.met.get(&key), Some(Met::Changed)) => Some(p.cx.depth.into()),
            false => new.map(|_| p.cx.depth.into()),
        };
        if let Some(at) = at {
            self.met.insert(key, Met::Changed);
            self.changed.insert((key, at), seen);
        } else {
            self.met.insert(key, Met::Unchanged(seen));
        }
    }

    /// The place is put to the seeker and its parts are visited, in the seeker's order. Once one has given a term, the other is left out.
    pub fn anew(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        if S::ORDER != Order::Round
            && let Some(new) = self.asks(tc, p, v, Is::Whole)?
        {
            return Ok(Some(new));
        }
        let new = self.inside_of(tc, p, v)?;
        match new {
            None if S::ORDER == Order::Round => self.asks(tc, p, v, Is::Whole),
            new => Ok(new),
        }
    }

    /// Puts the place to the seeker. One of unknown type is counted, and put only under `TRIES_UNTYPED`.
    #[inline(never)]
    pub fn asks(&mut self, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
        if self.stop {
            return Ok(None);
        }
        if p.ty == Ty::Unknown {
            self.untyped += 1;
            if !(S::TRIES_UNTYPED && is == Is::Whole) {
                return Ok(None);
            }
        }
        S::at(self, tc, p, v, is)
    }

    /// Visits the parts of the form that is shown. At a type that η leaves one element, only a call has parts to visit.
    pub fn inside_of(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let shown = S::shown(self, tc, v)?;
        let has_one_element = |tc: &mut Tc, ty| tc.m.only_element(p.cx.depth, ty).is_some();
        if shown.call.is_none() && matches!(p.ty, Ty::Of(ty) if has_one_element(tc, ty)) {
            return Ok(None);
        }
        tc.m.deeper();
        self.notes(&shown);
        if self.stop {
            return Ok(None);
        }
        let opened = !shown.through.is_empty();
        self.through
            .extend(opened.then(|| (shown.through.clone(), shown.through.len())));
        let outer = self.opened;
        self.opened |= shown.opened && self.reading.computed;
        let new = self.parts(tc, p, &shown)?;
        self.opened = outer;
        if opened {
            self.through.pop();
        }
        Ok(new)
    }

    /// What the caller is told of a form that was shown.
    fn notes(&mut self, shown: &Shown) {
        self.marks |= MAY_HIDE * u8::from(shown.may_hide);
        if S::ORDER == Order::Round {
            return;
        }
        let once = |all: &mut Vec<DefId>, d: DefId| {
            if !all.contains(&d) {
                all.push(d);
            }
        };
        (shown.through.iter()).for_each(|&d| once(&mut self.exposed, d));
        (shown.kept.into_iter()).for_each(|d| once(&mut self.kept, d));
    }

    /// The term of a value that is left alone.
    pub fn keep(&mut self, tc: &mut Tc, cx: Cx, v: Val, ty: Ty) -> Tm {
        // (a few forms of the cube have no term without their types)
        if self.guesses && tc.m.read_at(&Ren::own(cx), v, ty.val(), cx.depth).is_err() {
            self.unwritten = true;
            return tc.mk(Node::Star);
        }
        match self.plain {
            true => self.written.of(tc, cx, (v, ty.val()), How::Folded),
            false => tc.m.quote_at(cx, v, ty.val()),
        }
    }

    /// The same of the value of a place; the seeker is told.
    pub fn keep_place(&mut self, tc: &mut Tc, cx: Cx, mut v: Val, ty: Ty) -> Tm {
        // (an elimination of what was put off, a coercion for one, is written as it computes)
        if v.tag() == Tag::Flex && tc.m.principal_of(v).tag() == Tag::Cell {
            v = tc.fold(v);
        }
        let t = self.keep(tc, cx, v, ty);
        S::leaves(self, tc, cx, v, t);
        t
    }

    /// The term of a place: what it has become, or else what it was.
    pub fn term(&mut self, tc: &mut Tc, p: &Place, new: Option<Tm>) -> Tm {
        new.unwrap_or_else(|| self.keep_place(tc, p.cx, p.v, p.ty))
    }

    /// One more variable, by this name, which replaces the names left from earlier places at this depth and beyond.
    pub fn bind(&mut self, tc: &mut Tc, cx: Cx, name: Name, ty: Val) -> (Cx, Val) {
        self.names.truncate((cx.depth - self.start.depth) as usize);
        self.names.push(name);
        let ty = tc.m.open(ty);
        tc.m.assume(cx, ty)
    }

    /// `work` in the context under the face that `s` solves.
    pub fn under<T>(
        &mut self,
        tc: &mut Tc,
        (cx, s): (Cx, Subst),
        work: impl FnOnce(&mut Self, &mut Tc, Cx) -> T,
    ) -> T {
        if s == Subst::ID {
            return work(self, tc, cx);
        }
        self.faces += 1;
        let (outer, id, root) = (self.face, self.faces, self.start.depth);
        let bears = tc.m.held_by(s) != Held::NONE
            || (tc.m.entries(s)).any(|(x, to)| x < root || to == Val::TOP);
        let under = tc.m.compose(outer.under, s);
        self.face = Face {
            id,
            outer: if bears { id } else { outer.outer },
            under,
        };
        let cx = tc.m.under(cx, s);
        let done = S::under(self, tc, s, |w, tc| work(w, tc, cx));
        self.face = outer;
        done
    }
}
