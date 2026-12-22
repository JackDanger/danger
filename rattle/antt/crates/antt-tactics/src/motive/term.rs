// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The occurrences of a term: the outermost places that have its type and convert with it become the motive's variable.

use super::needs::Needs;
use super::turns::{self, Turns};
use super::{Counted, Found, Search, Turn};
use crate::calls::{Reading, Shown};
use crate::matcher::{Ends, Frame};
use crate::walk::{
    IN_THE_CASES, Is, Order, PASSED_CASES, Place, Seeker, Seen, Step, Ty, Walk, typed_by_itself,
};
use crate::{Class, Kind as Refusal, No, Part, Res, Tc};
use antt_values::{Cx, Entry, Kind, Map, Reach, Set, Subst, Tm, Val, View};
use std::cell::RefCell;
use std::rc::Rc;

/// How many occurrences are reported with their places.
const TOLD: usize = 16;
/// From so many steps on, what a visit has computed is worth keeping for the next search.
const DEAR: u64 = 256;

pub(crate) struct Term {
    /// the term and its type, under the faces around the place in hand
    pub(super) a: Val,
    ty: Val,
    /// the level of the motive's variable
    level: u32,
    /// each occurrence has a variable of its own, from the next level on
    apart: bool,
    needs: Rc<RefCell<Needs>>,
    /// `needs` may be used under the faces around the place in hand
    passes: bool,
    /// fields of stuck records are places
    by_eta: bool,
    /// in which fields the term may lie, for each value that faces have made of it
    ends: Map<(Val, Val), Rc<Ends>>,
    /// the fewest stuck calls around an occurrence that η has shown in the value in hand; `usize::MAX` if there is none
    calls_around: usize,
    /// whether a place's type converts with the term's, as faces have made that
    types: Map<(Val, Val), bool>,
    /// values whose visit was dear and changed nothing
    dear: Set<Val>,
    /// unchanged parts that [`Tc::left`] need not evaluate again: the term at its depth, and the value
    left: Vec<((Tm, u32), Val)>,
    reach: Reach,
    out: Counted,
    pub(super) turns: Turns,
}

impl Term {
    /// The types are compared first, since conversion at a type may be asked only of values that have it.
    fn occurs(&mut self, tc: &mut Tc, p: &Place, v: Val) -> bool {
        let (depth, own) = (p.cx.depth as usize, self.ty);
        let Ty::Of(ty) = p.ty else {
            return tc.m.force(own).as_universe().is_some() && tc.m.conv_ty(depth, v, self.a);
        };
        let types = self.types.entry((ty, own));
        *types.or_insert_with(|| tc.m.conv_ty(depth, ty, own)) && tc.m.conv(depth, own, v, self.a)
    }

    /// In which fields of a stuck record the term may lie. It is applied and projected down to a type without η: there a field of a stuck
    /// value equals only what is stuck and ends in the same projections.
    fn ends(tc: &mut Tc, mut depth: u32, (mut a, mut ty): (Val, Val)) -> Ends {
        let mut taken = Vec::new();
        loop {
            ty = tc.m.force(ty);
            match tc.m.view(ty) {
                View::Pi(..) => {
                    let dom = tc.m.pi_dom(ty);
                    let dom = tc.m.force(dom);
                    let (class, x) = tc.m.variable(depth, dom);
                    if class == Entry::Proof {
                        return Ends::Anything;
                    }
                    taken.push(Frame::App(x));
                    (a, ty, depth) = (tc.m.app(a, x), tc.m.pi_cod(ty, x), depth + 1);
                }
                View::RecTy(..) | View::Record(..) => {
                    let labels = tc.m.terms.labels(tc.m.labels(ty));
                    let tells = |(k, &label)| {
                        let of = tc.m.field_type(ty, a, k);
                        (tc.m.only_element(depth, of).is_none()).then_some((label, of))
                    };
                    let Some((label, of)) = labels.iter().enumerate().find_map(tells) else {
                        return Ends::Anything;
                    };
                    taken.push(Frame::Proj(label));
                    (a, ty) = (tc.m.proj(a, label), of);
                }
                View::Data(..) | View::Type(_) => break,
                _ if ty.stuck() => break,
                _ => return Ends::Anything,
            }
        }
        let a = tc.m.force(a);
        let spine = a.stuck().then(|| tc.spine(a)).flatten();
        if (spine.as_ref()).is_some_and(|it| tc.m.kind(it.head) == Kind::Blank) {
            return Ends::Anything;
        }
        // (an argument may be the variable up to conversion)
        let alike =
            |it: (&Frame, &Frame)| matches!(it, (Frame::App(_), Frame::App(_))) || it.0 == it.1;
        let front = (spine.as_ref()).and_then(|it| {
            let (front, rest) = it
                .frames
                .split_at(it.frames.len().checked_sub(taken.len())?);
            rest.iter().zip(&taken).all(alike).then_some(front)
        });
        Ends::Fields {
            fields: front.map_or(Vec::new(), Ends::last_fields),
            frames: front.map(|it| it.len() as u32),
        }
    }

    /// η has shown an occurrence here.
    fn is_in_a_record(w: &mut Walk<Self>) {
        let (around, all) = (w.around.last(), &mut w.s.out.kept_around_a_record);
        all.extend(around.filter(|d| !all.contains(d)));
        w.s.calls_around = w.s.calls_around.min(w.around.len());
    }

    fn tells(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx) {
        if w.s.out.occurrences.len() < TOLD {
            let here = w.told(tc, cx);
            w.s.out.occurrences.push(here);
        }
    }
}

impl Seeker for Term {
    const ORDER: Order = Order::Term;
    type Gauge = usize;
    /// the value itself is an occurrence; η has shown one outside all stuck calls in the value; the type of the place
    type Kept = (bool, bool, Ty);

    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, _: Cx, v: Val) -> bool {
        w.s.passes && !w.s.needs.borrow_mut().may_hold(tc, v, Ty::Unknown)
            || w.s.turns.passes_by(tc, v)
    }

    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place) -> bool {
        w.s.passes && !w.s.needs.borrow_mut().may_hold(tc, p.v, p.ty)
    }

    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
        tc.spend(1);
        let (a, as_written) = (w.s.a, w.s.turns.reads_as_written());
        if as_written && !turns::are_written_alike(w, tc, p.cx, v, a) || !w.s.occurs(tc, p, v) {
            return Ok(None);
        }
        w.count = w.count.saturating_add(1);
        Term::tells(w, tc, p.cx);
        if is == Is::Field {
            if w.s.out.in_a_whole_record.is_none() {
                w.s.out.in_a_whole_record = Some(w.told(tc, p.cx));
            }
            Term::is_in_a_record(w);
        }
        // (with `apart` occurrence k has variable k, and those past the last share it; else `last` is 0)
        let last = w.start.depth - 1 - w.s.level;
        Ok(Some(
            tc.var(p.cx, w.s.level + w.count.min(last.into()) as u32),
        ))
    }

    /// The term's type has to admit the frame that comes next.
    fn tries(w: &mut Walk<Self>, tc: &mut Tc, is: Is) -> bool {
        let ty = tc.m.force(w.s.ty);
        tc.undetermined(ty)
            || matches!(
                (is, tc.m.view(ty)),
                (Is::Applied, View::Pi(..))
                    | (Is::AtDimensions, View::Ext(..))
                    | (Is::Projected, View::RecTy(..) | View::Record(..))
                    | (Is::Eliminated, View::Data(..))
            )
    }

    fn gauge(w: &mut Walk<Self>, _: &mut Tc) -> usize {
        std::mem::replace(&mut w.s.calls_around, usize::MAX)
    }

    fn keeps(
        w: &mut Walk<Self>,
        tc: &mut Tc,
        p: &Place,
        before: usize,
        new: Option<Tm>,
    ) -> Option<Self::Kept> {
        let itself = new.is_some_and(|t| t == tc.var(p.cx, w.s.level));
        let by_eta = w.s.calls_around == w.around.len();
        w.s.calls_around = w.s.calls_around.min(before);
        // (with `apart` another place of a changed value gets other variables)
        (!w.s.apart || new.is_none()).then_some((itself, by_eta, p.ty))
    }

    fn again(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, seen: &Seen<Self::Kept>) -> bool {
        // (as written, another writing of its type may show the term)
        if w.s.turns.reads_as_written() && seen.new.is_none() && seen.own.2 != p.ty {
            let v = tc.fold(p.v);
            if !typed_by_itself(tc, v) {
                return false;
            }
        }
        if seen.own.1 {
            Term::is_in_a_record(w);
        }
        if seen.own.0 {
            Term::tells(w, tc, p.cx);
        } else if seen.count > 0 {
            w.trail.push(Step::Again(seen.count));
            Term::tells(w, tc, p.cx);
            w.trail.pop();
        }
        true
    }

    fn under<'x, T>(
        w: &mut Walk<'x, Self>,
        tc: &mut Tc,
        s: Subst,
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
    ) -> T {
        let outer = (w.s.a, w.s.ty, w.s.passes);
        (w.s.a, w.s.ty) = (tc.m.subst(outer.0, s), tc.m.subst(outer.1, s));
        if (w.s.a, w.s.ty) != (outer.0, outer.1) {
            w.s.passes &= (w.s.needs.borrow_mut()).stand_under(tc, (w.s.a, w.s.ty));
        }
        let done = work(w, tc);
        (w.s.a, w.s.ty, w.s.passes) = outer;
        done
    }

    fn reads_functions_alike(w: &Walk<Self>) -> bool {
        w.s.turns.reads_as_written()
    }

    fn anew(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        turns::anew(w, tc, p, v)
    }

    fn shown(w: &mut Walk<Self>, tc: &mut Tc, v: Val) -> Res<Shown> {
        Ok(match w.s.turns.reads_as_written() {
            true => tc.as_written(v),
            false => tc.shown(v, w.reading),
        })
    }

    fn took(w: &mut Walk<Self>, v: Val, steps: u64) {
        if steps >= DEAR {
            w.s.dear.insert(v);
        }
    }

    fn leaves(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, v: Val, t: Tm) {
        let worth = v.meta() || w.s.dear.contains(&v);
        // (a value that was computed under a face is wrong outside it)
        let here = w.face.outer == 0 && !(w.plain || w.s.apart);
        if worth && here && tc.holds_in_the_call(cx, (t, v), &mut w.s.reach) {
            tc.m.holds_beside(2 * size_of::<((Tm, u32), Val)>());
            w.s.left.push(((t, cx.depth), v));
        }
    }

    fn face(w: &Walk<Self>) -> u32 {
        w.face.outer << 2 | u32::from(w.opened) << 1 | u32::from(w.s.turns.mark())
    }

    fn ends(w: &mut Walk<Self>, tc: &mut Tc) -> Option<Rc<Ends>> {
        (w.s.by_eta && !w.s.turns.reads_as_written()).then_some(())?;
        let it = (w.s.a, w.s.ty);
        let find = || Rc::new(Term::ends(tc, w.start.depth, it));
        Some(w.s.ends.entry(it).or_insert_with(find).clone())
    }

    fn writes_cases(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, t: Tm) -> Res {
        if w.is_too_large(tc, (t, cx.depth), w.s.level) {
            tc.matcher.cut_short.set(true);
            let code = "rw-cases-are-too-large";
            let no = No::new(Refusal::TacticRefused, Class::BoundMet, code, tc.at);
            return Err(no.with("nodes", Part::Number(IN_THE_CASES.into())));
        }
        Ok(())
    }
}

/// The readings of a goal, in the order in which they are made.
#[derive(Clone, Copy, PartialEq)]
enum How {
    Computed,
    Plain,
    PlainWithCases,
}

impl Search<'_> {
    /// Only the last reading has a bound. If it is cut or refused, the plain one's account stands and says so.
    pub(super) fn for_a_term(self, tc: &mut Tc) -> Res<Found> {
        if self.target.held {
            return Ok(self.read(tc, How::Plain)?.0);
        }
        let first = self.read(tc, How::Computed)?.0;
        if first.body.is_some() || self.target.only.is_some() {
            return Ok(first);
        }
        let (mut plain, passed) = self.read(tc, How::Plain)?;
        if plain.body.is_some() || !passed {
            return Ok(plain);
        }
        match tc.within(IN_THE_CASES, |tc| self.read(tc, How::PlainWithCases)) {
            Some(Ok((last, _))) if last.body.is_some() => Ok(last),
            last => {
                plain.cut = !matches!(last, Some(Ok(_)));
                Ok(plain)
            }
        }
    }

    pub(super) fn plainly(self, tc: &mut Tc) -> Option<Found> {
        Some(
            tc.a_look(IN_THE_CASES, |tc| self.read(tc, How::Plain))?
                .ok()?
                .0,
        )
    }

    /// What the reading finds, and whether it left the cases of an eliminator unvisited.
    fn read(self, tc: &mut Tc, how: How) -> Res<(Found, bool)> {
        let (target, x) = (self.target, tc.m.value_at(self.start, self.root.depth));
        let term = Term {
            a: target.a,
            ty: target.ty,
            level: self.root.depth,
            apart: self.start.depth > self.root.depth + 1,
            needs: Needs::of(tc, &self),
            passes: true,
            by_eta: target.only != Some(Turn::Whole),
            ends: Map::default(),
            calls_around: usize::MAX,
            types: Map::default(),
            dear: Set::default(),
            left: Vec::new(),
            reach: Reach::default(),
            out: Counted::default(),
            turns: Turns::new(tc, target.only, x),
        };
        let reading = Reading {
            opened: self.opened,
            held: target.held,
            computed: how == How::Computed,
            by_clauses: true,
            round: false,
        };
        let mut w = Walk::new(term, self.start, reading, (how != How::Plain, target.plain));
        let body = super::telling_what_is_open(tc, &mut w, self.goal)?;
        for (t, v) in w.s.left.drain(..).filter(|_| body.is_some()) {
            tc.unchanged.insert(t, v);
        }
        let out = Counted {
            count: w.count,
            exposed: w.exposed,
            kept: w.kept,
            ..w.s.out
        };
        let found = Found {
            body,
            out,
            skipped: w.skipped,
            untyped: w.untyped,
            by_arguments: w.s.turns.by_arguments,
            ..Found::default()
        };
        Ok((found, w.marks & PASSED_CASES != 0))
    }
}
