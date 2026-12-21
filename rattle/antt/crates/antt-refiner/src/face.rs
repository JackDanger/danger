// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Text and comparisons under faces; the forms that no text writes (s4 §4.1, §4.8).

use crate::rules::of_a_term;
use crate::unify::through_face;
use crate::wait::{Ends, Late, On, Role, Site, Speaks, Until};
use crate::{Called, Cx, El, Goal, Out, Res, text, told};
use antt_tree::finding::parts::{ForTheKernel, Former};
use antt_tree::finding::{
    BlankOrigin, BoundaryMismatch, CannotInfer, KernelRejected, Meets, Shown, Thing, TypeMismatch,
    Unsupported, Why,
};
use antt_tree::made::{Dead, NoteKind};
use antt_tree::syntax::{Face, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::hash::Map;
use antt_values::{
    Binder, BlankId, FIRST_BLANK, Kind, Machine, Name, Node, Ren, Subst, Tag, Tm, Val, View,
};
use std::rc::Rc;

#[derive(Default)]
pub struct State {
    assumed: Vec<Assumed>,
    carried: Vec<(u32, Carried)>,
    /// texts under faces; with the face and the place of the note, if the visit passed the text over
    visited: Vec<(TmId, Option<(Shown, Place, Dead)>)>,
}

impl State {
    pub fn mark(&self) -> usize {
        self.visited.len()
    }

    pub fn back_to(&mut self, mark: usize) {
        self.visited.truncate(mark);
    }
}

/// A clause that is assumed: number `branch` of `of`.
#[derive(Clone, Copy)]
pub struct Assumed {
    pub outer: u32,
    pub clause: Subst,
    pub branch: u32,
    pub of: u32,
    /// the number under which the first branch was assumed
    first: u32,
}

/// A step of what a hole reports of its boundary.
#[derive(Clone, Copy)]
pub enum Carried {
    /// on this face it is this partial element
    Face(Val, Val),
    /// `Face` in a function's clause, with the function at the clause's arguments
    OfACase(Val, Val, Val),
    /// what is carried so far, at an argument
    At(Val),
    /// what is carried so far, out of its subtype
    Out,
    /// what is carried so far, at the dimensions of this tuple, and the faces of this extension type there
    Cube(Val, Val),
    Under(Subst),
}

/// A term under a face: both as terms, the face, and the partial element.
#[derive(Clone, Copy)]
pub struct Piece {
    pub row: [Tm; 2],
    pub face: Val,
    pub partial: Val,
    /// how many in a row, up to this one, have its term
    alike: usize,
}

/// What two values are that must agree on a face.
#[derive(Clone, Copy)]
pub enum Meeting {
    /// with the level from which on no text writes the binders
    Boundary(Meets, u32),
    Subtype,
    /// with the earlier part's face
    Parts(Former, Val),
    /// with the dimension at which the tube starts
    Cap(Former, Val),
    Alternatives(Val),
    Vin,
    CapOfAPair,
    SidesOfAPair(Val),
    Equivalence,
    /// with the first reading, and the first that is another
    Types([Tm; 2]),
}

/// A type, as it reads in a branch.
pub type TypeAt<'a> = &'a dyn Fn(&mut El<'_, '_>, Subst) -> Val;
/// What a rule goes on to read, at the goal that is left.
pub type Read<'a> = &'a mut dyn FnMut(&mut El<'_, '_>, Cx, Goal) -> Res<Out>;

impl Meeting {
    fn refusal(
        self,
        el: &mut El,
        (cx, at): (Cx, Place),
        [face, of, got, want]: [Val; 4],
        reason: Why,
        waited: bool,
    ) -> Finding {
        use BoundaryMismatch::*;
        let branch = |m: &mut Machine, phi| {
            let all = Vec::from_iter(m.clauses(phi).map(|s| m.clause(s)));
            let here = all.iter().find(|&&it| m.entails(face, it));
            *here.filter(|_| all.len() > 1).unwrap_or(&phi)
        };
        let earlier = match self {
            Meeting::Parts(_, phi) => branch(el.m, phi),
            _ => Val::TOP,
        };
        let [face, ty] = [face, of].map(|v| el.show(cx, v));
        let [got, want] = [got, want].map(|v| el.show_at(cx, v, of));
        match self {
            Meeting::Boundary(what, from) => DiffersFromTheBoundaryOfItsExtensionType {
                unwritten: cx.depth().saturating_sub(from),
                face,
                what,
                ty,
                got,
                want,
                reason,
                waited,
            },
            Meeting::Subtype => DiffersFromTheFacesOfItsSubtype {
                face,
                ty,
                got,
                want,
                reason,
                waited,
            },
            Meeting::Parts(former, _) => PartsDisagree {
                former,
                face,
                earlier: el.show(cx, earlier),
                ty: of.some().map(|_| ty),
                got,
                want,
                reason,
                waited,
            },
            Meeting::Cap(former, start) => {
                let start = el.show(cx, start);
                TubeDoesNotStartAtTheCap {
                    former,
                    face,
                    start,
                    ty,
                    got,
                    want,
                    reason,
                    waited,
                }
            }
            Meeting::Alternatives(earlier) => {
                let earlier = el.show(cx, earlier);
                TextDiffersBetweenAlternatives {
                    face,
                    earlier,
                    ty,
                    got,
                    want,
                    reason,
                    waited,
                }
            }
            Meeting::Vin => SecondComponentOfAVin {
                face,
                ty,
                want,
                got,
                reason,
            },
            Meeting::CapOfAPair => CapOfAPairAtACompositeType {
                face,
                ty,
                want,
                got,
                reason,
            },
            Meeting::SidesOfAPair(earlier) => {
                let earlier = el.show(cx, earlier);
                SidesOfAPairAtACompositeTypeDisagree {
                    face,
                    earlier,
                    ty,
                    got,
                    want,
                    reason,
                }
            }
            Meeting::Equivalence => {
                let (given, of_the_type) = (got, want);
                let it = TypeMismatch::EquivalenceOfAVprojIsAnother {
                    ty,
                    given,
                    of_the_type,
                    reason,
                };
                return it.at(at);
            }
            Meeting::Types(readings) => {
                let [one, other] = readings.map(|t| el.show_tm(cx, t));
                return Unsupported::TypeDiffersUnderTheFaces { one, other }.at(at);
            }
        }
        .at(at)
    }
}

impl El<'_, '_> {
    /// The clauses of φ that can hold here.
    #[expect(clippy::disallowed_methods, reason = "the set was made by held_of")]
    pub fn branches(&mut self, phi: Val) -> Vec<Subst> {
        match phi {
            Val::TOP => vec![Subst::ID],
            Val::BOT => Vec::new(),
            _ => {
                let mut all = Vec::from_iter(self.m.clauses(phi));
                // (one that lies within another, and so says more, is no branch of its own)
                let says = |m: &Machine, s| m.entries(s).count() + m.greatest(m.held_by(s)).count();
                let mut less = Vec::from_iter(all.iter().map(|&s| (says(self.m, s), s)));
                less.sort_by_key(|it| it.0);
                all.retain(|&s| {
                    let own = says(self.m, s);
                    let mut others = less.iter().take_while(|it| it.0 < own);
                    !others.any(|it| self.m.lies_within(s, it.1))
                });
                #[cfg(antt_second_reading)]
                antt_matches::flip::turn(antt_matches::flip::Flip::Faces, &mut all);
                all
            }
        }
    }

    /// The context in branch number `branch` of `of`.
    /// `first`: what `next_assumed` gave before the first branch.
    pub fn assume(&mut self, cx: Cx, clause: Subst, [branch, of, first]: [usize; 3]) -> Cx {
        if clause == Subst::ID {
            return cx;
        }
        let outer = self.ambient(cx).assumed;
        self.faces.assumed.push(Assumed {
            outer,
            clause,
            branch: branch as u32,
            of: of as u32,
            first: first as u32,
        });
        let (cx, at) = (self.face(cx, clause), self.faces.assumed.len() as u32);
        self.with_ambient(cx, |it| it.assumed = at)
    }

    /// The text beneath is read `of` times, under faces that are yet to be assumed.
    pub fn one_reading(&mut self, cx: Cx, which: [usize; 3]) -> Cx {
        let (outer, clause) = (self.ambient(cx).assumed, Subst::ID);
        let [branch, of, first] = which.map(|it| it as u32);
        self.faces.assumed.push(Assumed {
            outer,
            clause,
            branch,
            of,
            first,
        });
        let at = self.faces.assumed.len() as u32;
        self.with_ambient(cx, |it| it.assumed = at)
    }

    pub fn next_assumed(&self) -> usize {
        self.faces.assumed.len() + 1
    }

    /// What is assumed here, the innermost first.
    pub fn assumed(&self, cx: Cx) -> impl Iterator<Item = Assumed> {
        let row = |at: u32| Some(self.faces.assumed[at.checked_sub(1)? as usize]);
        std::iter::successors(row(self.ambient(cx).assumed), move |it| row(it.outer))
    }

    /// Of the outermost face around that splits: the number under which its first branch was assumed.
    pub fn first_branch(&self, cx: Cx) -> Option<u32> {
        Some(self.assumed(cx).filter(|it| it.of > 1).last()?.first)
    }

    /// A partial element in a branch of its face.
    pub fn on(&mut self, partial: Val, s: Subst) -> Val {
        let it = self.m.subst(partial, s);
        self.m.app(it, Val::STAR)
    }

    /// A line in a branch, at a dimension that is read there too.
    pub fn on_at(&mut self, line: Val, r: Val, s: Subst) -> Val {
        let (line, r) = (self.m.subst(line, s), self.m.subst(r, s));
        self.m.app(line, r)
    }

    /// Compares two values in each branch of φ. `sides` gives their type (`NONE` for two types), the value found and the value wanted.
    pub fn agree(
        &mut self,
        (cx, at): (Cx, Place),
        phi: Val,
        what: Meeting,
        repeated: bool,
        sides: &mut dyn FnMut(&mut Self, Subst) -> [Val; 3],
    ) -> Res {
        // The kernel makes this comparison, so the sides are not built.
        let left = repeated && self.may_leave() && self.is_all_put(cx);
        if left && !self.wording && self.nothing_open() && !cfg!(antt_audit_comparisons) {
            return Ok(());
        }
        for s in self.branches(phi) {
            let [ty, got, want] = sides(self, s);
            if got == want {
                continue;
            }
            let all = [self.m.clause(s), ty, got, want];
            let say = move |el: &mut El, why| what.refusal(el, (cx, at), all, why, true);
            let late = match what {
                Meeting::Vin | Meeting::CapOfAPair | Meeting::SidesOfAPair(_) => Late::Boundary,
                Meeting::Equivalence => Late::Types,
                _ => Late::Says(Rc::new(say)),
            };
            let face = all[0];
            let found = self.same(
                Site { cx, at, late, face },
                ty.some(),
                [got, want],
                repeated,
                |el, why| what.refusal(el, (cx, at), all, why, false),
            );
            found?;
        }
        Ok(())
    }

    /// The new piece agrees with each earlier one, where ψ and their faces hold.
    pub fn meets_earlier(
        &mut self,
        (cx, at, psi): (Cx, Place, Val),
        pieces: &mut Vec<Piece>,
        [face, tm]: [Out; 2],
        (what, repeated): (&dyn Fn(Val) -> Meeting, bool),
        ty: TypeAt,
    ) -> Res {
        let (here, new) = (
            self.m.cof_and(psi, face.val),
            self.m.delay_in(cx.k.env, tm.tm),
        );
        let alike = pieces
            .last()
            .filter(|it| it.row[1] == tm.tm)
            .map_or(0, |it| it.alike);
        let hole = |el: &Self, t| match el.m.node(t) {
            Node::Blank(b) if el.role(b) == Role::Hole => el.origin(b).text,
            _ => None,
        };
        let mut held_up = false;
        for it in pieces[..pieces.len() - alike]
            .iter()
            .filter(|it| it.row[1] != tm.tm)
        {
            // (of two readings of one hole nothing comes but that they wait, which is told once)
            let holes = hole(self, tm.tm).is_some_and(|e| hole(self, it.row[1]) == Some(e));
            if holes && held_up {
                continue;
            }
            let both = self.m.cof_and(here, it.face);
            held_up |= holes && self.m.clauses(both).next().is_some();
            self.agree((cx, at), both, what(it.face), repeated, &mut |el, s| {
                [ty(el, s), el.on(new, s), el.on(it.partial, s)]
            })?;
        }
        pieces.push(Piece {
            row: [face.tm, tm.tm],
            face: face.val,
            partial: new,
            alike: alike + 1,
        });
        Ok(())
    }

    /// Runs `read` in each branch of φ and tells it how many there are. With none, the text `e` is passed over.
    fn in_branches(
        &mut self,
        cx: Cx,
        phi: Val,
        (e, how): (TmId, Dead),
        mut read: impl FnMut(&mut Self, Cx, Subst, usize) -> Res<Tm>,
    ) -> Res<(Vec<Subst>, Vec<Tm>)> {
        let all = self.branches(phi);
        if all.is_empty() {
            self.passed_over(cx, phi, e, how);
        }
        let mut terms = Vec::with_capacity(all.len());
        let (before, first) = ((self.faces.mark(), self.holes_met()), self.next_assumed());
        for (k, &s) in all.iter().enumerate() {
            let (inner, mark) = (self.assume(cx, s, [k, all.len(), first]), self.faces.mark());
            let term = match all.len() {
                1 => read(self, inner, s, 1),
                of => self.until_it_ends(|el| read(el, inner, s, of)),
            };
            if term.is_err() {
                self.may_be_reached_later(before);
            }
            terms.push(term?);
            // a further hypothesis may have passed over the same text
            if !matches!(self.faces.visited.get(mark), Some(&(it, Some(_))) if it == e) {
                self.faces.visited.push((e, None));
            }
        }
        Ok((all, terms))
    }

    /// What is not read of the branches may come to what has been passed over.
    #[cold]
    fn may_be_reached_later(&mut self, (visits, holes): (usize, usize)) {
        let since = self.faces.visited.iter_mut().skip(visits);
        since.for_each(|it| it.1 = None);
        self.only_goals_since(holes);
    }

    /// If φ cannot hold, binders in `whole` are passed over with the text `e`.
    pub fn binders_passed_over(
        &mut self,
        cx: Cx,
        phi: Val,
        [e, whole]: [TmId; 2],
        how: Dead,
        parts: impl Iterator<Item = TmId>,
    ) {
        if self.branches(phi).is_empty() {
            parts.for_each(|it| self.pass_over(it, crate::text::Rule::DeadFace));
            self.visits(e, Some((cx, phi, self.tree.at(e), how)));
            self.holes_out_of_reach(cx, phi, whole);
        }
    }

    pub fn passed_over(&mut self, cx: Cx, phi: Val, e: TmId, how: Dead) {
        if !matches!(self.tree[e], Text::Sys(faces) if faces.is_empty()) {
            self.visits(e, Some((cx, phi, self.tree.at(e), how)));
        }
        self.holes_out_of_reach(cx, phi, e);
    }

    /// The text is read, or passed over for this face, to be noted at this place.
    pub fn visits(&mut self, e: TmId, dead: Option<(Cx, Val, Place, Dead)>) {
        let dead = dead.map(|(cx, phi, at, how)| (self.show(cx, phi), at, how));
        self.faces.visited.push((e, dead));
    }

    /// The text has been passed over for its face, and never read.
    pub fn never_holds(&self, e: TmId) -> bool {
        let dead = |it: &(TmId, Option<_>)| it.0 == e && it.1.is_some();
        self.is_only_passed_over(e) && self.faces.visited.iter().any(dead)
    }

    /// Notes the texts that every visit has passed over.
    pub fn note_dead_text(&mut self) {
        self.one_word_of_each_hole();
        let mut all = std::mem::take(&mut self.faces.visited);
        if all.iter().all(|it| it.1.is_none()) {
            return;
        }
        all.sort_by_key(|it| (self.tree.at(it.0), it.0, it.1.is_some()));
        all.dedup_by_key(|it| it.0);
        for (e, (face, at, how)) in all.into_iter().filter_map(|it| Some((it.0, it.1?))) {
            self.note(at, NoteKind::NeverHolds(face, e, how), Vec::new());
        }
    }

    /// One term for both, if they differ only in what one of them has passed over.
    fn merged(&mut self, a: Tm, b: Tm, known: &mut Map<(Tm, Tm), Option<Tm>>) -> Option<Tm> {
        let all = self.m.terms;
        match [a, b].map(|t| matches!(all.node(t), Node::Sys([]))) {
            [true, _] => return Some(b),
            [_, dead] if dead || a == b => return Some(a),
            _ => {}
        }
        if let Some(&it) = known.get(&(a, b)) {
            return it;
        }
        self.m.deeper();
        let (kids, its) = (all.children(a), all.children(b));
        let alike = all.tag(a) == all.tag(b) && kids.len() == its.len() && !kids.is_empty();
        let it = (alike && self.m.out().remake(a, its) == b).then(|| {
            let each = kids
                .iter()
                .zip(its)
                .map(|(&x, &y)| self.merged(x, y, known));
            let kids = each.collect::<Option<Vec<_>>>()?;
            Some(self.m.out().remake(a, &kids))
        });
        known.insert((a, b), it.flatten());
        it.flatten()
    }

    fn split(&mut self, clauses: &[Tm], terms: &[Tm]) -> Tm {
        let faces = Vec::from_iter(clauses.iter().zip(terms).map(|(&c, &t)| [c, t]));
        self.mk(Node::Sys(&faces))
    }

    /// Compares the parts of a split where their clauses meet. Returns the clauses as terms.
    fn parts_agree(
        &mut self,
        (cx, at): (Cx, Place),
        (all, terms): (&[Subst], &[Tm]),
        what: &dyn Fn(Val) -> Meeting,
        ty: TypeAt,
    ) -> Res<Vec<Tm>> {
        let mut pieces = Vec::new();
        for (&s, &t) in all.iter().zip(terms) {
            let val = self.m.clause(s);
            let row = [
                Out {
                    tm: self.quote(cx, val),
                    val,
                },
                Out::term(t),
            ];
            self.meets_earlier((cx, at, Val::TOP), &mut pieces, row, (what, true), ty)?;
        }
        Ok(pieces.iter().map(|it| it.row[0]).collect())
    }

    /// Reads the text `e` in each branch of φ, at the type that `ty` gives there, and joins the terms (s4 §4.1).
    /// Of `goal`, all but the type counts.
    pub fn under(
        &mut self,
        cx: Cx,
        phi: Val,
        e: TmId,
        how: Dead,
        ty: TypeAt,
        goal: Goal,
        read: Read,
    ) -> Res<Tm> {
        let at = self.tree.at(e);
        let what = match how {
            Dead::Term | Dead::InAV => |earlier| Meeting::Parts(Former::System, earlier),
            _ => Meeting::Alternatives,
        };
        let (all, terms) = self.in_branches(cx, phi, (e, how), |el, cx, s, of| {
            let faces = el.carry(goal.faces, Carried::Under(s));
            let here = Goal {
                ty: ty(el, s),
                want: false,
                faces,
                ..goal
            };
            Ok(match goal.want || of > 1 {
                true => {
                    el.guarded_part(cx, here.ty, at, |el| read(el, cx, here))?
                        .tm
                }
                false => read(el, cx, here)?.tm,
            })
        })?;
        if let &[only] = &terms[..] {
            return Ok(only);
        }
        let clauses = self.parts_agree((cx, at), (&all, &terms), &what, ty)?;
        Ok(self.split(&clauses, &terms))
    }

    /// [`El::under`], where the text is checked as it stands.
    pub fn check_under(
        &mut self,
        cx: Cx,
        phi: Val,
        e: TmId,
        how: Dead,
        ty: TypeAt,
        goal: Goal,
    ) -> Res<Tm> {
        self.under(cx, phi, e, how, ty, goal, &mut |el, cx, goal| {
            el.check(cx, e, goal)
        })
    }

    /// A type under φ (s4 §4.1); a disagreement of the branches is told at `at`.
    /// `alone`: no system stands around that answers for the comparisons that wait.
    pub fn type_under(
        &mut self,
        cx: Cx,
        phi: Val,
        (e, at): (TmId, Place),
        alone: bool,
        read: &mut dyn FnMut(&mut Self, Cx) -> Res<Tm>,
    ) -> Res<Tm> {
        let (mut branches, mark) = (Vec::new(), self.mark());
        let mut agree = |el: &mut Self| {
            let (all, terms) = el.in_branches(cx, phi, (e, Dead::Term), |el, cx, _, of| {
                branches.push(cx.k);
                let outer = (el.now.in_a_branch, el.now.branch);
                if of > 1 {
                    el.now.in_a_branch = true;
                    el.now.branch = Some((at, mark.blanks, el.what_stands_around()));
                }
                let found = read(el, cx);
                (el.now.in_a_branch, el.now.branch) = outer;
                found
            })?;
            let types = |_: &mut El, _| Val::NONE;
            let clauses = match terms.len() {
                1 => Vec::new(),
                0 => Vec::new(),
                _ => {
                    let other = terms.iter().find(|&&t| t != terms[0]).unwrap_or(&terms[0]);
                    let what = |_| Meeting::Types([terms[0], *other]);
                    el.parts_agree((cx, at), (&all, &terms), &what, &types)?
                }
            };
            Ok((clauses, terms))
        };
        let (clauses, terms) = if alone {
            self.faces_of_a_type(agree)
        } else {
            agree(self)
        }?;
        if let &[only] = &terms[..] {
            return Ok(only);
        }
        if alone && !self.nothing_open() {
            self.horizon(mark, Ends::TheText)?;
        }
        let each = |(&k, t)| {
            let t = self.computed_ahead(cx, t);
            self.m.zonk(k, t)
        };
        let terms = Vec::from_iter(branches.iter().zip(terms).map(each));
        // the readings are closed, but for what is older than a check that can wait
        let mut open = Vec::new();
        terms.iter().for_each(|&t| self.all_open(t, &mut open));
        let refuses = |it: &On| match *it {
            On::Blank(b) => b.0 >= mark.blanks || !self.now.can_wait_for(b.0),
            On::Level(p) => p - FIRST_BLANK >= mark.levels || self.now.began.is_none(),
        };
        if let Some(it) = open.into_iter().find(refuses).filter(|_| alone) {
            let (what, open, through) = (ForTheKernel::TypeInABranch, told::meta(it), None);
            let it = CannotInfer::TermForTheKernelMentionsSomethingOpen {
                what,
                open,
                through,
            };
            return Err(it.at(at));
        }
        let (mut known, none) = (Map::default(), self.mk(Node::Sys(&[])));
        let merged = terms
            .iter()
            .try_fold(none, |a, &b| self.merged(a, b, &mut known));
        let closed = !terms.iter().any(|&t| self.m.terms.hole(t));
        // one reading serves, if it is in each branch a type, and the one that was read there
        let serves = |&one: &Tm| {
            let same = |(&k, &own): (&antt_values::Cx, &Tm)| {
                own == one
                    || self.m.sort_in(k, one).is_ok() && {
                        let [a, b] = [one, own].map(|t| self.m.eval_in(k.env, t));
                        self.m.conv_ty(k.depth as usize, a, b)
                    }
            };
            branches.iter().zip(&terms).all(same)
        };
        let one = merged.ok_or_else(|| terms.iter().copied().filter(|_| closed).find(serves));
        // (a recursive call as it is written belongs to its branch)
        let functions = Vec::from_iter(self.functions_around(cx).iter().map(|it| it.1));
        let served = |one| self.one_side(one, branches[0].depth, &functions, false);
        let one = one.map_or_else(|one| one.map(served), Some);
        Ok(one.unwrap_or_else(|| self.split_inside(clauses, &terms, &mut known)))
    }

    /// The split goes inside the function types that all the terms begin with.
    fn split_inside(
        &mut self,
        clauses: Vec<Tm>,
        terms: &[Tm],
        known: &mut Map<(Tm, Tm), Option<Tm>>,
    ) -> Tm {
        self.m.meter.probe();
        let none = self.mk(Node::Sys(&[]));
        if let Some(one) = terms
            .iter()
            .try_fold(none, |a, &b| self.merged(a, b, known))
        {
            return one;
        }
        // (a branch in which the text was passed over has no say)
        let read = clauses.into_iter().zip(terms).filter(|it| *it.1 != none);
        let (mut clauses, terms): (Vec<_>, Vec<_>) = read.unzip();
        let parts = |&t| match self.m.terms.node(t) {
            Node::Pi(a, b) => Some((a, b)),
            _ => None,
        };
        let sort = |&a| {
            let node = self.m.terms.node(a);
            matches!(node, Node::Interval | Node::CofSort | Node::PrfSort(_))
        };
        match terms
            .iter()
            .map(parts)
            .collect::<Option<(Vec<_>, Vec<_>)>>()
        {
            Some((doms, cods)) if doms.iter().all(|&a| a == doms[0]) || !doms.iter().any(sort) => {
                let dom = self.split_inside(clauses.clone(), &doms, known);
                clauses.iter_mut().for_each(|c| *c = self.m.shift(*c, 1));
                let cod = self.split_inside(clauses, &cods, known);
                let name = self.m.terms.binder(terms[0]);
                self.m.out().pi(name, dom, cod)
            }
            _ => self.split(&clauses, &terms),
        }
    }

    /// Refuses if a comparison of `f` still waits: nothing stands for the faces of a type (s4 §4.3).
    pub fn faces_of_a_type<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        match self.all_held(f)? {
            (found, None) => Ok(found),
            (_, Some((at, on))) => {
                let waits_for = match on {
                    Some(On::Blank(b)) => Some(told::blank(b)),
                    _ => None,
                };
                Err(CannotInfer::AgreementOfFacesWaits { waits_for }.at(at))
            }
        }
    }

    /// Reads each face under ψ and its own formula, which `formula` reads, and compares it with those before (s4 §4.8).
    pub fn faces(
        &mut self,
        cx: Cx,
        faces: List<Face>,
        former: Former,
        psi: Val,
        ty: TypeAt,
        mut goal: Goal,
        formula: &mut dyn FnMut(&mut Self, Face) -> Res<Out>,
    ) -> Res<(Vec<[Tm; 2]>, Vec<Val>)> {
        goal.want = faces.len() > 1;
        let (mut pieces, mut rows) = (Vec::new(), Vec::new());
        for &face in &self.tree[faces] {
            let (phi, at) = (formula(self, face)?, self.tree.at(face.body));
            let here = self.m.cof_and(psi, phi.val);
            let u = Out::term(self.check_under(cx, here, face.body, Dead::Term, ty, goal)?);
            let what = |earlier| Meeting::Parts(former, earlier);
            self.meets_earlier((cx, at, psi), &mut pieces, [phi, u], (&what, true), ty)?;
            rows.push(([phi.tm, u.tm], phi.val));
            if !matches!(former, Former::ExtensionType) {
                goal.faces = self.carry_last(goal.faces, psi, &pieces);
            }
        }
        Ok(rows.into_iter().collect())
    }

    /// A system as a term: last, a face must hold.
    pub fn check_system(&mut self, cx: Cx, e: TmId, faces: List<Face>, goal: Goal) -> Res<Out> {
        let ty = |el: &mut El, s| el.m.subst(goal.ty, s);
        let (rows, phis) = self.faces(
            cx,
            faces,
            Former::System,
            Val::TOP,
            &ty,
            goal,
            &mut |el, face| el.cof(cx, face.cof, face.at),
        )?;
        self.covered(cx, e, &phis)?;
        Ok(Out::term(self.mk(Node::Sys(&rows))))
    }

    pub fn covered(&mut self, cx: Cx, e: TmId, phis: &[Val]) -> Res {
        if phis.contains(&Val::TOP) {
            return Ok(());
        }
        let together = self.m.cof_any(phis.iter().copied());
        let together = self.show(cx, together);
        Err(KernelRejected::FacesDoNotCoverTheContext { together }.at(self.tree.at(e)))
    }

    /// A system at `[ψ] → A`; `cx` has the proof.
    fn partial_element(
        &mut self,
        cx: Cx,
        (e, faces): (TmId, List<Face>),
        psi: Val,
        ty: TypeAt,
        goal: Goal,
    ) -> Res<Tm> {
        let all = self.branches(psi);
        if all.is_empty() {
            self.passed_over(cx, psi, e, Dead::AtAPartialType);
            return Ok(self.mk(Node::Sys(&[])));
        }
        self.faces.visited.push((e, None));
        let former = Former::System;
        let (rows, phis) = self.faces(cx, faces, former, psi, ty, goal, &mut |el, face| {
            el.cof(cx, face.cof, face.at)
        })?;
        let bare = |&s: &Subst| phis.iter().all(|&phi| self.m.subst(phi, s) != Val::TOP);
        let bare = Vec::from_iter(all.iter().copied().filter(bare));
        if bare.is_empty() {
            return Ok(self.mk(Node::Sys(&rows)));
        }
        let bare = if all.len() > 1 { &bare[..] } else { &[] };
        Err(self.not_covered(cx, e, psi, bare, faces.len()))
    }

    /// `bare`: of several branches of ψ, those on which no face holds.
    fn not_covered(&mut self, cx: Cx, e: TmId, psi: Val, bare: &[Subst], faces: usize) -> Finding {
        use KernelRejected::*;
        let needed = self.show(cx, psi);
        match (psi, faces, bare.len()) {
            (Val::TOP, 0, _) => EmptySystemWhereOneMustBeDefined { needed },
            (Val::TOP, ..) => FacesDoNotCoverWhereOneMustBeDefined { needed },
            (_, 0, _) => EmptySystemAtAPartialType { needed },
            (.., 0) => FacesDoNotCoverAPartialType { needed },
            _ => {
                let each = |&s| {
                    let clause = self.m.clause(s);
                    self.show(cx, clause)
                };
                let bare = bare.iter().map(each).collect();
                FacesDoNotCoverBranchesOfAPartialType { needed, bare }
            }
        }
        .at(self.tree.at(e))
    }

    /// φ, if the type as it stands is `[φ] → B`.
    #[inline]
    pub fn partial(&mut self, ty: Val) -> Option<Val> {
        if ty.tag() != Tag::Pi {
            return None;
        }
        let Node::Pi(dom, _) = self.m.terms.node(self.m.text_in(ty)) else {
            unreachable!()
        };
        matches!(self.m.terms.node(dom), Node::PrfSort(_)).then(|| {
            let dom = self.m.pi_dom(ty);
            self.m.part(dom, 0)
        })
    }

    /// The type behind the last proof that a term of this type is given, through subtypes.
    pub fn past_its_proofs(&mut self, ty: Val) -> Val {
        let (mut told, mut next) = (ty, self.m.open(ty));
        loop {
            if self.partial(next) == Some(Val::TOP) {
                told = self.m.pi_cod(next, Val::STAR);
                next = self.m.open(told);
            } else if self.is_subtype(next) {
                next = self.m.part(next, 0);
                next = self.m.open(next);
            } else {
                return told;
            }
        }
    }

    #[inline]
    pub fn is_subtype(&self, ty: Val) -> bool {
        ty.tag() == Tag::Obj && self.m.kind(ty) == Kind::Sub
    }

    /// Enters a goal that is a subtype or a partial type. None: it is neither, or the text is a hole at a subtype.
    #[inline]
    pub fn enter_goal(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Option<Out>> {
        let ty = self.m.open(goal.ty);
        if !matches!(ty.tag(), Tag::Pi | Tag::Obj) {
            return Ok(None);
        }
        // (an implicit place that comes next is bound in front of a system)
        let after = self.place(goal.ahead).1;
        let phi = self.partial(ty).filter(|_| self.place(after).0.is_none());
        match (self.tree[e], phi) {
            (Text::Hole { .. }, _) if self.is_subtype(ty) => Ok(None),
            (Text::Sys(faces), Some(phi)) if !faces.is_empty() => {
                self.enter_partial(cx, ty, goal, |el, cx, cod, goal| {
                    el.partial_element(cx, (e, faces), phi, cod, goal)
                })
            }
            // (the empty system stands under all the hypotheses)
            (Text::Sys(_), Some(phi)) if self.can_hold(ty) => {
                Err(self.not_covered(cx, e, phi, &[], 0))
            }
            _ => self.enter_by(cx, e, goal, &mut |el, cx, goal| el.check(cx, e, goal)),
        }
    }

    /// Enters such a goal and lets `read` go on at what is left; `e` is the text that refusals and notes name.
    pub fn enter_by(&mut self, cx: Cx, e: TmId, goal: Goal, read: Read) -> Res<Option<Out>> {
        let (ty, at) = (self.m.open(goal.ty), self.tree.at(e));
        if self.is_subtype(ty) {
            let [base, phi, u] = [0, 1, 2].map(|k| self.m.part(ty, k));
            let faces = self.carry(goal.faces, Carried::Out);
            let inner = Goal {
                ty: base,
                want: false,
                faces: self.carry(faces, Carried::Face(phi, u)),
                ..goal
            };
            let out = self.guarded(cx, base, at, |el| read(el, cx, inner))?;
            self.agree((cx, at), phi, Meeting::Subtype, true, &mut |el, s| {
                [el.m.subst(base, s), el.m.subst(out.val, s), el.on(u, s)]
            })?;
            return Ok(Some(Out::term(self.mk(Node::InS(out.tm)))));
        }
        let Some(phi) = self.partial(ty) else {
            return Ok(None);
        };
        self.enter_partial(cx, ty, goal, |el, cx, cod, goal| {
            let how = match el.tree[e] {
                Text::Section(..) => Dead::Section,
                _ => Dead::AtAPartialType,
            };
            el.under(cx, phi, e, how, cod, goal, read)
        })
    }

    /// `body` is built under the proof's binder, with nothing assumed yet.
    fn enter_partial(
        &mut self,
        cx: Cx,
        ty: Val,
        goal: Goal,
        body: impl FnOnce(&mut Self, Cx, TypeAt, Goal) -> Res<Tm>,
    ) -> Res<Option<Out>> {
        let View::Pi(text, _) = self.m.view(ty) else {
            unreachable!()
        };
        let (at, text) = (self.m.scope_of(ty), self.m.terms.children(text)[0]);
        let (written, dom) = (
            self.m.read_text(&Ren::own(cx.k), at, text, cx.depth()),
            self.m.pi_dom(ty),
        );
        let written = written.unwrap_or_else(|_| self.quote(cx, self.m.part(dom, 0)));
        let (inner, _) = self.bind(cx, Called::Hint(Name(0)), dom);
        let cod = move |el: &mut El, s| {
            let ty = el.m.subst(ty, s);
            let ty = el.m.open(ty);
            el.m.pi_cod(ty, Val::STAR)
        };
        let goal = Goal {
            faces: self.carry(goal.faces, Carried::At(Val::STAR)),
            ahead: self.place(goal.ahead).1,
            want: false,
            ..goal
        };
        let body = body(self, inner, &cod, goal)?;
        let tm = self.m.out().lam(Name(0), Binder::Proof(written), body);
        Ok(Some(Out::term(tm)))
    }

    /// The hypotheses with which the type begins can hold together.
    fn can_hold(&mut self, ty: Val) -> bool {
        self.m.deeper();
        let Some(psi) = self.partial(ty) else {
            return true;
        };
        self.branches(psi).into_iter().any(|s| {
            let ty = self.m.subst(ty, s);
            let ty = self.m.open(ty);
            let rest = self.m.pi_cod(ty, Val::STAR);
            let rest = self.m.open(rest);
            self.can_hold(rest)
        })
    }

    /// The term at the proofs of its faces and out of its subtypes, and its type then.
    #[inline]
    pub fn unwrapped(&mut self, cx: Cx, at: Place, out: Out, ty: Val) -> Res<(Out, Val)> {
        let opened = self.m.open(ty);
        match opened.tag() {
            Tag::Pi | Tag::Obj => self.unwrapping(cx, at, out, opened),
            _ => Ok((out, opened)),
        }
    }

    fn unwrapping(&mut self, cx: Cx, at: Place, mut out: Out, mut ty: Val) -> Res<(Out, Val)> {
        loop {
            let known = out.val.some();
            if self.is_subtype(ty) {
                out.tm = self.mk(Node::OutS(out.tm));
                out.val = known.map_or(Val::NONE, |_| self.later(cx, out.tm));
                ty = self.m.part(ty, 0);
            } else if let Some(phi) = self.partial(ty) {
                (out, ty) = self.at_its_proof(cx, at, out, ty, phi)?;
            } else {
                return Ok((out, ty));
            }
            ty = self.m.open(ty);
        }
    }

    /// Applies a term of the type `[φ] → B` to the proof of φ (s4 §4.5).
    pub fn at_its_proof(
        &mut self,
        cx: Cx,
        at: Place,
        out: Out,
        ty: Val,
        phi: Val,
    ) -> Res<(Out, Val)> {
        if phi != Val::TOP {
            let defined_on = self.show(cx, phi);
            return Err(TypeMismatch::PartialElementOffItsFace { defined_on }.at(at));
        }
        let star = self.mk(Node::Star);
        let tm = self.mk(Node::App(out.tm, &[star]));
        let val = (out.val.some()).map_or(Val::NONE, |_| self.later(cx, tm));
        Ok((Out { tm, val }, self.m.pi_cod(ty, Val::STAR)))
    }

    /// The term with the proofs and `out`s that it needs to meet `wanted`, and its type then.
    pub fn coerced_for(
        &mut self,
        cx: Cx,
        at: Place,
        out: Out,
        ty: Val,
        wanted: Val,
    ) -> Res<(Out, Val)> {
        let (found, wanted) = (self.m.open(ty), self.m.open(wanted));
        let wrapped = |el: &mut Self, ty| el.is_subtype(ty) || el.partial(ty).is_some();
        if !wrapped(self, found) || wrapped(self, wanted) || self.is_a_holes(wanted) {
            return Ok((out, ty));
        }
        self.unwrapping(cx, at, out, found)
    }

    /// A term in hand meets the goal as a written variable would: subtypes and partial types are entered, then `meet` is asked.
    pub fn meet_as_written(
        &mut self,
        cx: Cx,
        e: TmId,
        (out, ty): (Out, Val),
        goal: Goal,
        meet: &mut dyn FnMut(&mut El<'_, '_>, Cx, (Out, Val), Goal) -> Res<Out>,
    ) -> Res<Out> {
        self.m.meter.probe();
        let outer = self.ambient(cx).assumed;
        let entered = self.enter_by(cx, e, goal, &mut |el, inner, goal| {
            let new = el
                .assumed(inner)
                .next()
                .filter(|_| el.ambient(inner).assumed != outer);
            let s = new.map_or(Subst::ID, |it| it.clause);
            let tm = el.weaken(out.tm, cx, inner);
            let (val, ty) = (el.m.subst(out.val, s), el.m.subst(ty, s));
            el.meet_as_written(inner, e, (Out { tm, val }, ty), goal, meet)
        })?;
        match entered {
            Some(out) => Ok(out),
            None => meet(self, cx, (out, ty), goal),
        }
    }

    /// An element of the goal, an extension type in head form (s4 §4.4). `read` builds the body under dimensions of
    /// these names; the body is then compared with the type's faces.
    pub fn of_cube(
        &mut self,
        cx: Cx,
        goal: Goal,
        names: &[Called],
        (what, at, from): (Meets, Place, u32),
        read: Read,
    ) -> Res<Out> {
        let (mut inner, mark, ty) = (cx, self.m.sp, goal.ty);
        let each = |&name| {
            let i;
            (inner, i) = self.bind(inner, name, Val::INTERVAL);
            i
        };
        let dims = Vec::from_iter(names.iter().map(each));
        let dims = self.m.mk_tuple(dims);
        let family = self.m.family(ty, self.m.parts(dims));
        let goal = Goal {
            faces: self.carry(goal.faces, Carried::Cube(ty, dims)),
            ..Goal::part(family)
        };
        let body = self.guarded(inner, family, at, |el| read(el, inner, goal))?;
        let boundary = self.m.boundary(ty, self.m.parts(dims)).to_vec();
        self.m.sp = mark;
        for &[phi, u] in boundary.as_chunks().0 {
            self.agree(
                (inner, at),
                phi,
                Meeting::Boundary(what, from),
                true,
                &mut |el, s| {
                    let got = el.m.subst(body.val, s);
                    let got = through_face(el, got).unwrap_or(got);
                    [el.m.subst(family, s), got, el.on(u, s)]
                },
            )?;
        }
        let own = self.m.terms.dimensions(self.m.text_in(ty));
        let lam = |t, (k, &name)| {
            let name = match name {
                Called::Hint(Name(0)) => own.get(k).copied().unwrap_or(Name(0)),
                _ => self.binder_name(name),
            };
            self.m.out().named(Node::ExtLam(t), &[name])
        };
        let tm = names.iter().enumerate().rev().fold(body.tm, lam);
        Ok(Out::term(tm))
    }

    /// A check that takes apart the head form of its type: it waits while that is open, and at the last `go` refuses.
    pub fn at_its_head(
        &mut self,
        cx: Cx,
        e: TmId,
        ty: Val,
        go: impl FnOnce(&mut El<'_, '_>) -> Res<Out> + 'static,
    ) -> Res<Out> {
        self.wait(
            cx,
            ty,
            self.tree.at(e),
            Until::Head(ty),
            Speaks::Refuses,
            |el, _| go(el),
        )
    }

    /// A blank for the type of a term that waits for `on`.
    pub fn type_that_waits(&mut self, cx: Cx, at: Place, on: Option<BlankId>) -> Val {
        let binder = Thing::None;
        let what = BlankOrigin::TypeOfBinder { binder };
        let (b, ty, _) = self.type_blank(cx, at, what, Role::Free);
        self.told.types_that_wait.extend(on.map(|on| (b, on)));
        ty.val
    }

    /// A step of synthesis that cannot be made before `on`; until then a new blank stands for its type (s4 §4.5).
    pub fn synth_waits(
        &mut self,
        cx: Cx,
        at: Place,
        on: Until,
        go: impl FnOnce(&mut El<'_, '_>) -> Res<(Out, Val)> + 'static,
    ) -> Res<(Out, Val)> {
        let open = match self.open_in(&on) {
            None => return go(self),
            Some(On::Blank(b)) => Some(b),
            Some(On::Level(_)) => None,
        };
        let ty = self.type_that_waits(cx, at, open);
        let out = self.wait(cx, ty, at, on, Speaks::Refuses, move |el, _| {
            let (out, found) = go(el)?;
            el.same_types(cx, at, [found, ty], false, of_a_term)
                .map(|()| out)
        })?;
        Ok((out, ty))
    }

    /// Boundaries go inward, since a hole or an `unfold … in` may ask for them.
    #[inline]
    pub fn carries(&self) -> bool {
        self.group_holds(text::HOLE | text::UNFOLD)
    }

    /// One more step of a boundary, where a hole may ask for it.
    #[inline]
    pub fn carry(&mut self, faces: u32, step: Carried) -> u32 {
        let adds = !matches!(step, Carried::At(_) | Carried::Out | Carried::Under(_));
        if !self.carries() || faces == 0 && !adds {
            return faces;
        }
        self.faces.carried.push((faces, step));
        self.faces.carried.len() as u32
    }

    /// Carries the last of the pieces, which stand under ψ.
    pub fn carry_last(&mut self, faces: u32, psi: Val, pieces: &[Piece]) -> u32 {
        let it = pieces[pieces.len() - 1];
        let face = self.m.cof_and(psi, it.face);
        self.carry(faces, Carried::Face(face, it.partial))
    }

    /// The carried faces that can hold, clause by clause, each with its value and the call that it is, or `NONE`.
    pub fn carried(&mut self, faces: u32) -> Vec<[Val; 3]> {
        let row = |at: u32| Some(self.faces.carried[at.checked_sub(1)? as usize]);
        let steps = Vec::from_iter(std::iter::successors(row(faces), |it| row(it.0)));
        // each clause with its value there; so many of the first wait for the branch in which a proof holds
        let (mut all, mut partial) = (Vec::<(Subst, [Val; 2])>::new(), 0);
        for (_, step) in steps.into_iter().rev() {
            let (mut more, mut call) = (Vec::new(), Val::NONE);
            match step {
                Carried::Face(phi, u) => more.extend([phi, u]),
                Carried::OfACase(phi, u, its) => (more, call) = (vec![phi, u], its),
                Carried::At(Val::STAR) => partial = all.len(),
                Carried::Under(s) => {
                    for (k, (was, both)) in std::mem::take(&mut all).into_iter().enumerate() {
                        let phi = self.m.clause(was);
                        let (phi, both) = (self.m.subst(phi, s), both.map(|v| self.m.subst(v, s)));
                        for s in self.branches(phi) {
                            let there = |v| match k < partial && v != Val::NONE {
                                true => self.on(v, s),
                                false => self.m.subst(v, s),
                            };
                            all.push((s, both.map(there)));
                        }
                    }
                    partial = 0;
                }
                _ => {
                    for (s, both) in &mut all {
                        for v in both.iter_mut().filter(|v| **v != Val::NONE) {
                            *v = match step {
                                Carried::At(x) => {
                                    let x = self.m.subst(x, *s);
                                    self.m.app(*v, x)
                                }
                                Carried::Cube(_, dims) => {
                                    self.m.ext_app(*v, self.m.parts(dims), Val::NONE)
                                }
                                _ => self.m.out_s(*v),
                            }
                        }
                    }
                }
            }
            if let Carried::Cube(ty, dims) = step {
                let mark = self.m.sp;
                more = self.m.boundary(ty, self.m.parts(dims)).to_vec();
                self.m.sp = mark;
            }
            for &[phi, u] in more.as_chunks().0 {
                let now = self.branches(phi);
                all.extend(
                    now.into_iter()
                        .map(|s| (s, [self.on(u, s), self.m.subst(call, s)])),
                );
            }
        }
        (all.into_iter())
            .map(|(s, [v, call])| [self.m.clause(s), v, call])
            .collect()
    }
}
