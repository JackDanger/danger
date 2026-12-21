// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The instances of a pattern. At a place the matcher proposes a value for each variable, its note. Here the notes are carried to the root
//! and checked at their types, and the pattern with the notes put in is compared with the place.

use super::needs::Needs;
use super::{Counted, Found, Pattern, Search};
use crate::calls::Reading;
use crate::matcher::{Binds, Ends, Key, LooksUp, Var, Vars};
use crate::walk::{IN_THE_CASES, Is, MAY_HIDE, Order, PASSED_CASES};
use crate::walk::{Place, Seeker, Seen, Ty, Walk};
use crate::{Res, Tc};
use antt_values::value::ATOMS;
use antt_values::{Cx, Held, Map, Reach, Subst, Tm, Val, View};
use std::cell::RefCell;
use std::rc::Rc;

/// A search ends at so many instances that are not late, not misread and have no note waiting for its type.
const CONFIRMED: usize = 8;
/// It ends at so many that are not late, confirmed or not.
const NOTED: usize = 64;
/// No more late instances than this are kept.
const LATE: usize = 8;

/// The pattern, its type and its variables, restricted to the faces around the place in hand.
#[derive(Clone)]
struct Side {
    a: Val,
    ty: Val,
    over: Rc<Pattern>,
    ends: Rc<Ends>,
    /// 0, or a number of its own for each entry into a face that may change values of the root
    face: u32,
}

pub(crate) struct Instances<'x> {
    root: Cx,
    pattern: &'x Pattern,
    side: Side,
    needs: Rc<RefCell<Needs>>,
    /// the keys that an instance must have for the search to end at it; none in a reading with cases
    first: Option<&'x [Key]>,
    /// no further place is entered
    enough: bool,
    /// a late instance has all these keys, so only a fit that is not late can still come before it, and nothing is looked up
    plainly: bool,
    /// for each value whose visit is under way, the innermost last: the instance at the value itself
    own: Vec<Option<Rc<Binds>>>,
    found: Vec<Binds>,
    passed_over: Option<(Key, Val)>,
    /// by face, the values that have been checked, with their types
    held: Map<u32, Map<Val, Val>>,
    /// the last number that was given to a face
    faces: u32,
    reach: Reach,
}

/// A place as the matcher meets it.
#[derive(Clone, Copy)]
struct At {
    cx: Cx,
    /// the root's context under the faces around the place
    outer: Cx,
    v: Val,
    ty: Ty,
}

/// A proposal whose notes have passed.
struct Stood {
    b: Binds,
    /// its notes as values of the root
    outside: Vec<(Key, Val)>,
    /// those that were checked at their types, as values of the place
    held: Vec<(Key, Val)>,
    /// nothing was left open, and the pattern converts with the place
    compared: bool,
}

impl Stood {
    /// The notes at the root, with the marks that the caller reads and no others.
    fn at_the_root(self) -> Binds {
        let (mut it, b) = (Binds::default(), self.b);
        (it.terms, it.levels, it.waiting) = (self.outside, b.levels, b.waiting);
        (it.late, it.doubtful, it.misread, it.idle) = (b.late, b.doubtful, b.misread, b.idle);
        it
    }
}

impl Instances<'_> {
    /// The instance at a place whose value was `given` before it computed. If the matcher let binders through unread and the pattern is still open,
    /// it may read under them with the checked notes put in. If that misfits, or its notes do not pass, the first reading stays and is marked `misread`.
    fn instance(&mut self, tc: &mut Tc, at: At, given: Val) -> Option<Binds> {
        let Side {
            a, ty, ref over, ..
        } = self.side.clone();
        let vars = Vars::new(&over.terms, &over.levels, true);
        let in_brackets = if self.plainly {
            &[][..]
        } else {
            &over.in_brackets
        };
        let looks = LooksUp {
            in_brackets,
            ..LooksUp::default()
        };
        let (place, applied) = ((at.v, at.ty.val().some()), &mut (!self.plainly, false));
        let mut b = looks.late_candidate(tc, at.cx, vars, (a, ty), place, applied)?;
        b.idle =
            over.first_alone.is_some() && (b.terms.iter()).any(|it| it.1 == at.v || it.1 == given);
        let mut first = self.stands(tc, at, b.clone())?;
        if first.compared || !b.unread || !over.under_binders {
            return Some(first.at_the_root());
        }
        let side = tc.noted_in(at.outer, a, over, &first.held, &first.b.levels);
        b.noted_in = true;
        let more = tc.read_a_place_on(at.cx, vars, (side, at.v), &mut b);
        b.noted_in = false;
        let second = (more == Some(true))
            .then(|| self.stands(tc, at, b))
            .flatten();
        first.b.misread = more != Some(false);
        Some(second.unwrap_or(first).at_the_root())
    }

    /// The notes are checked in the order of the variables. If a variable's type is still open, the note's own type may give more notes, and the check
    /// begins anew; else the variable waits. If nothing is left open, the pattern has to convert with the place.
    fn stands(&mut self, tc: &mut Tc, at: At, mut b: Binds) -> Option<Stood> {
        let Side {
            a,
            ty,
            ref over,
            face,
            ..
        } = self.side.clone();
        let vars = Vars::new(&over.terms, &over.levels, true);
        let mut asked = Vec::new();
        let (outside, held) = 'anew: loop {
            let outside = self.at_the_root(tc, at, &b)?;
            let (mut held, mut held_outside) = (Vec::new(), Vec::new());
            b.waiting.clear();
            for (var, own) in over.terms.iter().zip(&self.pattern.terms) {
                let Some(k) = b.terms.iter().position(|it| it.0 == var.key) else {
                    continue;
                };
                let (x, there) = (b.terms[k].1, outside[k].1);
                let of = tc.noted_in(at.outer, var.ty, over, &held, &b.levels);
                if tc.is_open(at.outer, of) {
                    if !asked.contains(&var.key)
                        && let Some(its) = tc.type_in(at.cx, x)
                    {
                        asked.push(var.key);
                        b.in_a_type = true;
                        let more = tc.read_on(at.cx, vars, (var.ty, its), &mut b);
                        b.in_a_type = false;
                        if more == Some(true) {
                            continue 'anew;
                        }
                        b.doubtful |= more.is_none();
                    }
                    // (an unchecked note that names a dimension or a face may have its type under the face alone)
                    let rests = there.flags() & ATOMS != 0;
                    if face != 0 && rests && !self.infers(tc, there) {
                        return None;
                    }
                    b.waiting.push(var.key);
                    continue;
                }
                let known = self.held.entry(face).or_default();
                if !(tc.is_a_sort(at.outer, of, over)
                    && tc.held_in_turn(at.cx, (x, of), known, true))
                {
                    return self.passes_over(tc, (var.key, there));
                }
                if face != 0 {
                    self.holds_outside(tc, (own, there), &held_outside, &b)?;
                }
                held.push((var.key, x));
                held_outside.push((var.key, there));
            }
            break (outside, held);
        };
        let [a, ty] = [a, ty].map(|it| tc.noted_in(at.outer, it, over, &held, &b.levels));
        let compared =
            b.waiting.is_empty() && !tc.is_open(at.outer, a) && !tc.is_open(at.outer, ty);
        if compared {
            let depth = at.cx.depth as usize;
            let same = match at.ty {
                Ty::Unknown => false,
                Ty::Type => tc.m.force(ty).as_universe().is_some() && tc.m.conv_ty(depth, a, at.v),
                Ty::Of(of) => tc.m.conv_ty(depth, ty, of) && tc.m.conv(depth, of, a, at.v),
            };
            same.then_some(())?;
        }
        Some(Stood {
            b,
            outside,
            held,
            compared,
        })
    }

    /// The notes as values of the root; none if one names what is bound below it. A note from under a face, or whose value reaches below the root,
    /// is read as a term and evaluated at the root.
    fn at_the_root(&mut self, tc: &mut Tc, at: At, b: &Binds) -> Option<Vec<(Key, Val)>> {
        let (depth, moved) = (self.root.depth, self.side.face != 0);
        let outer =
            |tc: &Tc, i| matches!(tc.m.view(i), View::Dim(l) | View::CofVar(l) if l < depth);
        let carried = |&(key, x): &(Key, Val)| {
            let stands = at.cx.depth == depth
                || tc.m.reach(x, &mut self.reach) <= depth
                    && tc.m.atoms_in(x).into_iter().all(|i| outer(tc, i));
            if stands && !moved {
                return Some((key, x));
            }
            let t = tc.reading(at.outer, x)?;
            Some((key, tc.m.later_in(self.root.env, t)))
        };
        b.terms.iter().map(carried).collect()
    }

    /// Whether it has a type at the root.
    fn infers(&self, tc: &mut Tc, v: Val) -> bool {
        let t = tc.m.quote(self.root, v);
        tc.infer(self.root, t).is_ok()
    }

    /// A note from under a face has to have its variable's type at the root too.
    fn holds_outside(
        &mut self,
        tc: &mut Tc,
        (var, x): (&Var, Val),
        held: &[(Key, Val)],
        b: &Binds,
    ) -> Option<()> {
        let of = tc.noted_in(self.root, var.ty, self.pattern, held, &b.levels);
        let t = tc.m.quote(self.root, x);
        match tc.check(self.root, t, of) {
            Ok(()) => Some(()),
            Err(_) => self.passes_over(tc, (var.key, x)),
        }
    }

    /// Drops the place, since the note has another type than its variable. The first such note is kept for the refusal; one from under a face only if it
    /// has a type at the root.
    fn passes_over<T>(&mut self, tc: &mut Tc, note: (Key, Val)) -> Option<T> {
        if self.passed_over.is_none() && (self.side.face == 0 || self.infers(tc, note.1)) {
            self.passed_over = Some(note);
        }
        None
    }

    /// Keeps the instance, and tells whether the search can end.
    fn notes(&mut self, b: Binds) -> bool {
        let firm = |b: &Binds| !b.misread && b.waiting.is_empty();
        let whole = |keys: &[Key]| firm(&b) && keys.iter().all(|&k| b.of(k).is_some());
        let (late, whole) = (b.late, self.first.is_some_and(whole));
        self.plainly |= late && whole;
        let plain = |all: &[Binds]| all.iter().filter(|it| !it.late).count();
        if late && self.found.len() - plain(&self.found) >= LATE {
            return false;
        }
        self.found.push(b);
        let confirmed = self.found.iter().filter(|it| !it.late && firm(it));
        !late && (whole || confirmed.count() >= CONFIRMED || plain(&self.found) >= NOTED)
    }
}

impl Seeker for Instances<'_> {
    const ORDER: Order = Order::Pattern;
    const TRIES_UNTYPED: bool = true;
    type Gauge = ();
    type Kept = Option<Rc<Binds>>;

    fn passes_by(w: &mut Walk<Self>, tc: &mut Tc, _: Cx, v: Val) -> bool {
        w.stop = w.s.enough;
        w.stop || !w.s.needs.borrow_mut().may_hold(tc, v, Ty::Unknown)
    }

    fn passes_a_front_by(w: &mut Walk<Self>, tc: &mut Tc, _: Cx, v: Val) -> bool {
        !w.s.needs.borrow_mut().may_begin(tc, v)
    }

    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place) -> bool {
        !w.s.needs.borrow_mut().may_hold(tc, p.v, p.ty)
    }

    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
        tc.spend(1);
        let at = At {
            cx: p.cx,
            outer: tc.m.outer(p.cx, w.s.root.depth),
            v: tc.fold(v),
            ty: p.ty,
        };
        if let Some(b) = w.s.instance(tc, at, p.v) {
            if let (Is::Whole, Some(own)) = (is, w.s.own.last_mut()) {
                *own = Some(Rc::new(b.clone()));
            }
            w.s.enough |= w.s.notes(b);
        }
        Ok(None)
    }

    fn tries(_: &mut Walk<Self>, _: &mut Tc, _: Is) -> bool {
        true
    }

    fn gauge(w: &mut Walk<Self>, _: &mut Tc) {
        w.s.own.push(None);
    }

    fn keeps(
        w: &mut Walk<Self>,
        _: &mut Tc,
        _: &Place,
        _: (),
        _: Option<Tm>,
    ) -> Option<Self::Kept> {
        w.s.own.pop()
    }

    fn again(w: &mut Walk<Self>, _: &mut Tc, _: &Place, seen: &Seen<Self::Kept>) -> bool {
        if let Some(b) = &seen.own {
            w.s.enough |= w.s.notes(Binds::clone(b));
        }
        true
    }

    fn under<'x, T>(
        w: &mut Walk<'x, Self>,
        tc: &mut Tc,
        s: Subst,
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
    ) -> T {
        let (outer, depth) = (w.s.side.clone(), w.s.root.depth);
        let assumes = tc.m.held_by(s) != Held::NONE
            || tc.m.entries(s).any(|it| it.0 < depth || it.1 == Val::TOP);
        if assumes {
            let mut over = Pattern::clone(&outer.over);
            (over.terms.iter_mut()).for_each(|it| it.ty = tc.m.subst(it.ty, s));
            let [a, ty] = [outer.a, outer.ty].map(|it| tc.m.subst(it, s));
            w.s.faces += 1;
            let ends = Rc::new(tc.ends_of_an_instance(&over.terms, a));
            let (over, face) = (Rc::new(over), w.s.faces);
            w.s.side = Side {
                a,
                ty,
                over,
                ends,
                face,
            };
        }
        let done = work(w, tc);
        w.s.side = outer;
        done
    }

    fn face(w: &Walk<Self>) -> u32 {
        w.s.side.face
    }

    fn ends(w: &mut Walk<Self>, _: &mut Tc) -> Option<Rc<Ends>> {
        Some(w.s.side.ends.clone())
    }
}

impl Search<'_> {
    /// The plain reading comes first. If it finds nothing: the one with cases, if some were passed by; then the computed one, if the target asks for it and it
    /// may show more. Each of these has `IN_THE_CASES` steps, counts for nothing if it is cut, and marks its instances late. Last, for a caller that takes one
    /// instance, if nothing was cut: the plain reading with the matcher's other roads, which stay on just if it finds an instance and cuts nothing.
    pub(super) fn for_a_pattern(self, tc: &mut Tc, pattern: &Pattern) -> Res<Found> {
        let ends = Rc::new(tc.ends_of_an_instance(&pattern.terms, self.target.a));
        let needs = Needs::of(tc, &self);
        let read = |tc: &mut Tc, how| self.instances(tc, (pattern, &ends, &needs), how);
        let (mut plain, marks) = read(tc, (false, false))?;
        if !plain.instances.is_empty() || self.target.held {
            return Ok(plain);
        }
        let due = [
            marks & PASSED_CASES != 0,
            marks & (PASSED_CASES | MAY_HIDE) != 0 && self.target.late,
        ];
        for computed in [false, true].into_iter().filter(|&it| due[usize::from(it)]) {
            let Some(later) = tc.within(IN_THE_CASES, |tc| read(tc, (computed, true))) else {
                plain.cut = true;
                continue;
            };
            let mut later = later?.0;
            if !later.instances.is_empty() {
                later.instances.iter_mut().for_each(|it| it.late = true);
                return Ok(later);
            }
        }
        let cut = |tc: &Tc| tc.matcher.cut_short.get();
        let wanted = |tc: &Tc| tc.matcher.other_roads.wanted.take();
        if pattern.first_alone.is_none()
            || plain.cut
            || cut(tc)
            || !wanted(tc)
            || !tc.may_try_again()
        {
            return Ok(plain);
        }
        tc.matcher.other_roads.on = true;
        let last = tc.a_look(IN_THE_CASES, |tc| read(tc, (false, false)));
        tc.matcher.cut_short.update(|was| was || last.is_none());
        let last = last
            .transpose()?
            .filter(|it| !it.0.instances.is_empty() && !cut(tc));
        tc.matcher.other_roads.on = last.is_some();
        Ok(last.map_or(plain, |it| it.0))
    }

    /// One reading of the goal, and the marks of what it left out.
    fn instances(
        self,
        tc: &mut Tc,
        (pattern, ends, needs): (&Pattern, &Rc<Ends>, &Rc<RefCell<Needs>>),
        (computed, cases): (bool, bool),
    ) -> Res<(Found, u8)> {
        let side = Side {
            a: self.target.a,
            ty: self.target.ty,
            over: Rc::new(pattern.clone()),
            ends: ends.clone(),
            face: 0,
        };
        let seeker = Instances {
            root: self.root,
            pattern,
            side,
            needs: needs.clone(),
            first: pattern.first_alone.as_deref().filter(|_| !cases),
            enough: false,
            plainly: false,
            own: Vec::new(),
            found: Vec::new(),
            passed_over: None,
            held: Map::default(),
            faces: 0,
            reach: Reach::default(),
        };
        let reading = Reading {
            opened: self.opened,
            held: self.target.held,
            computed,
            by_clauses: false,
            round: false,
        };
        let mut w = Walk::new(seeker, self.start, reading, (cases, false));
        super::telling_what_is_open(tc, &mut w, self.goal)?;
        let out = Counted {
            exposed: w.exposed,
            kept: w.kept,
            ..Counted::default()
        };
        let found = Found {
            out,
            instances: w.s.found,
            passed_over: w.s.passed_over,
            skipped: w.skipped,
            untyped: w.untyped,
            ..Found::default()
        };
        Ok((found, w.marks))
    }
}
