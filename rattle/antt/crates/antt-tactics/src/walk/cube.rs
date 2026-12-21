// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms of the cube. What stands under a face is visited, and written back, clause by clause. Dimensions and faces are no places.

use super::Ty;
use super::told::Step;
use super::visit::{Order, Place, Role, Seeker, Walk};
use crate::no::{Class, Part};
use crate::{Kind as Refusal, No, Res, Tc};
use antt_values::value::{META, SYM};
use antt_values::{Binder, Cx, Kind, Name, Node, Run, Subst, Tag, Tm, Val, View};

/// A clause of a face.
#[derive(Clone, Copy)]
struct Clause {
    /// which of the form's faces it belongs to, from 0
    face: usize,
    /// from 1, among the clauses of all these faces, those that are left out too; a place is told by it
    number: u32,
    /// what solves the clause
    s: Subst,
}

/// Given the context under a clause: what stands there, with its own context and its type.
type Under<'f> = &'f dyn Fn(&mut Tc, Cx, Clause) -> (Cx, Val, Ty);

fn clauses(tc: &mut Tc, faces: impl IntoIterator<Item = Val>) -> Vec<Clause> {
    let mut all = Vec::new();
    for (face, it) in faces.into_iter().enumerate() {
        for s in tc.m.clauses(it) {
            let number = all.len() as u32 + 1;
            all.push(Clause { face, number, s });
        }
    }
    all
}

/// The clauses that no other covers; of equal ones, the first.
fn uncovered(tc: &mut Tc, faces: impl IntoIterator<Item = Val>) -> Vec<Clause> {
    let all = clauses(tc, faces);
    let mut covers = |it: &Clause, by: &Clause| {
        it.number != by.number
            && tc.m.lies_within(it.s, by.s)
            && (by.number < it.number || !tc.m.lies_within(by.s, it.s))
    };
    Vec::from_iter((all.iter().copied()).filter(|it| !all.iter().any(|by| covers(it, by))))
}

/// The value of a partial element under a clause of its face.
fn applied(tc: &mut Tc, u: Val, s: Subst) -> Val {
    let u = tc.m.subst(u, s);
    tc.m.app(u, Val::STAR)
}

/// The refusal of a change beneath a form that cannot be written anew.
fn not_yet(tc: &Tc, beneath: &'static str) -> Box<No> {
    let code = "tactic-occurrence-cannot-be-abstracted-yet";
    No::new(
        Refusal::NotYetSupported,
        Class::NotYetSupported,
        code,
        tc.at,
    )
    .with("beneath", Part::Word(beneath))
}

/// The refusal where a form cannot be written for want of its type. No further try goes past it.
pub(super) fn lacks_its_type(tc: &Tc) -> Box<No> {
    let mut no = not_yet(tc, "VprojOrCap");
    no.says_little = Some(antt_tree::call::No::STANDS);
    no
}

impl<S: Seeker> Walk<'_, S> {
    /// What has become of the value under each clause. Clause number `n` is part `first + n` of `p`.
    fn under_each(
        &mut self,
        tc: &mut Tc,
        (p, first): (&Place, usize),
        all: &[Clause],
        step: impl Fn(u32) -> Step,
        under: Under,
    ) -> Res<Vec<Option<Tm>>> {
        tc.m.meter.probe();
        let mut news = Vec::new();
        for &it in all {
            news.push(self.under(tc, (p.cx, it.s), |w, tc, cx| {
                let (cx, v, ty) = under(tc, cx, it);
                let here = p.part(first + it.number as usize, v, ty).within(cx);
                w.part(tc, step(it.number), &here)
            })?);
        }
        Ok(news)
    }

    /// The rows of a system in `cx`: each clause with what stands under it, changed or not.
    fn rows(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (all, news): (&[Clause], &[Option<Tm>]),
        under: Under,
    ) -> Vec<[Tm; 2]> {
        let row = |(&it, new): (&Clause, &Option<Tm>)| {
            let face = tc.m.clause(it.s);
            let kept = || {
                self.under(tc, (cx, it.s), |w, tc, cx| {
                    let (cx, v, ty) = under(tc, cx, it);
                    w.keep_place(tc, cx, v, ty)
                })
            };
            let body = new.unwrap_or_else(kept);
            [tc.m.quote(cx, face), body]
        };
        all.iter().zip(news).map(row).collect()
    }

    /// The body under a hypothesis, if it has changed: a system, unless the face is one clause. The context of `p` has the proof's variable.
    fn under_a_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        (face, word): (Val, &'static str),
        under: Under,
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let all = clauses(tc, [face]);
        let news = self.under_each(tc, (p, 0), &all, |_| Step::Word(word), under)?;
        if news.iter().all(Option::is_none) {
            return Ok(None);
        }
        let rows = self.rows(tc, p.cx, (&all, &news), under);
        Ok(Some(match rows[..] {
            [[_, one]] => one,
            _ => tc.mk(Node::Sys(&rows)),
        }))
    }

    /// A function type whose domain `sort` is the proofs of `face`.
    #[inline(never)]
    pub(super) fn type_under_a_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        v: Val,
        (sort, face): (Val, Val),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let name = tc.m.terms.binder(tc.m.text_in(v));
        let cx = self.bind(tc, p.cx, name, sort).0;
        let under = |tc: &mut Tc, cx, it: Clause| {
            let v = tc.m.subst(v, it.s);
            (cx, tc.m.pi_cod(v, Val::STAR), Ty::Type)
        };
        let new = self.under_a_hypothesis(tc, &p.within(cx), (face, "codomain"), &under)?;
        Ok(new.map(|cod| {
            let dom = tc.m.quote(p.cx, sort);
            tc.m.out().pi(name, dom, cod)
        }))
    }

    /// A function of a proof of `face`. `ty`: the head form of its type, or `NONE`.
    #[inline(never)]
    pub(super) fn body_under_a_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        (f, ty): (Val, Val),
        (sort, face): (Val, Val),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let name = match tc.m.view(f) {
            View::Lam(..) => tc.m.terms.binder(tc.m.text_in(f)),
            _ => Name(0),
        };
        let cx = self.bind(tc, p.cx, name, sort).0;
        let under = |tc: &mut Tc, cx, it: Clause| {
            let of = match tc.m.view(ty) {
                View::Pi(..) => {
                    let ty = tc.m.subst(ty, it.s);
                    Ty::Of(tc.m.pi_cod(ty, Val::STAR))
                }
                _ => Ty::Unknown,
            };
            (cx, applied(tc, f, it.s), of)
        };
        let word = "body under a hypothesis";
        let new = self.under_a_hypothesis(tc, &p.within(cx), (face, word), &under)?;
        Ok(new.map(|body| {
            let face = tc.m.quote(p.cx, face);
            tc.m.out().lam(name, Binder::Proof(face), body)
        }))
    }

    /// New variables for `n` dimensions.
    fn dimensions<'h>(
        &mut self,
        tc: &mut Tc<'_, 'h>,
        mut cx: Cx,
        (n, names): (u32, &[Name]),
    ) -> (Cx, Run<'h>) {
        let mut dims = Vec::new();
        for k in 0..n as usize {
            let name = names.get(k).copied().unwrap_or_default();
            let (inner, i) = self.bind(tc, cx, name, Val::INTERVAL);
            cx = inner;
            dims.push(i);
        }
        (cx, tc.m.run_of(&dims))
    }

    /// A form of the cube that is not neutral. A `box` is not searched, and its place is noted as skipped.
    #[inline(never)]
    pub(super) fn of_the_cube(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        match tc.m.view(v) {
            View::Ext(..) => self.path_type(tc, p, v),
            View::ExtLam(_) => self.path(tc, p, v),
            View::Sub(..) => self.subtype(tc, p, v),
            View::InS(x) => {
                let ty = Self::former(tc, p);
                let of = match tc.m.view(ty) {
                    View::Sub(a, ..) => Ty::Of(a),
                    _ => Ty::Unknown,
                };
                let new = self.part(tc, Step::Word("under in_s"), &p.part(0, x, of))?;
                Ok(new.map(|t| tc.mk(Node::InS(t))))
            }
            View::Cube(Kind::V) => self.v_type(tc, p, v),
            View::Cube(Kind::VIn) => self.v_element(tc, p, v),
            View::Cube(Kind::HComType | Kind::FHCom) => self.composition(tc, p, v),
            View::Cube(Kind::FCoe) => self.coercion(tc, p, v),
            View::Cube(Kind::Box) => {
                self.skips(tc, p.cx);
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// The inside of a stuck form at the head of a spine. A change beneath `vproj`, `cap` or `tcoe` is refused.
    #[inline(never)]
    pub(super) fn head_of_the_cube(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        // (its parts are numbered apart from those of the spine)
        let p = &p.part(usize::MAX, v, Ty::Unknown);
        match tc.m.kind(v) {
            Kind::OutS => {
                let on = tc.m.part(v, 0);
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                let new = self.part(tc, Step::Word("under out_s"), &here)?;
                Ok(new.map(|t| tc.mk(Node::OutS(t))))
            }
            Kind::VProj | Kind::Cap => {
                let on = tc.m.part(v, 0);
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                match self.part(tc, Step::Word("under a stuck vproj or cap"), &here)? {
                    Some(_) => Err(not_yet(tc, "VprojOrCap")),
                    None => Ok(None),
                }
            }
            Kind::StuckTCoe => self.total_coercion(tc, p, v),
            Kind::StuckCoe => self.coercion(tc, p, v),
            Kind::StuckHCom => self.composition(tc, p, v),
            _ => Ok(None),
        }
    }

    #[inline(never)]
    fn path_type(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let View::Ext(n, ..) = tc.m.view(v) else {
            unreachable!("an extension type")
        };
        let names = tc.m.terms.dimensions(tc.m.text_in(v));
        let (cx, dims) = self.dimensions(tc, p.cx, (n, names));
        let (family, faces) = (tc.m.family(v, dims), tc.m.boundary(v, dims));
        let first = p.former(0, cx, family);
        let new = self.part(tc, Step::Word("family of the path type"), &first)?;
        let all = uncovered(tc, faces.iter().step_by(2));
        let under = |tc: &mut Tc, cx, it: Clause| {
            let u = applied(tc, faces.get(2 * it.face + 1), it.s);
            (cx, u, Ty::Of(tc.m.subst(family, it.s)))
        };
        let step = |k| Step::Clause("face", "of the path type", k);
        let news = self.under_each(tc, (&p.within(cx), 0), &all, step, &under)?;
        if new.is_none() && news.iter().all(Option::is_none) {
            return Ok(None);
        }
        let family = self.term(tc, &first, new);
        let rows = self.rows(tc, cx, (&all, &news), &under);
        Ok(Some(tc.m.out().named(Node::Ext(n, family, &rows), names)))
    }

    /// A path abstraction, entered under as many dimensions as its type has; under one, if the type is not known.
    #[inline(never)]
    fn path(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let ty = Self::former(tc, p);
        let n = if let View::Ext(n, ..) = tc.m.view(ty) {
            n
        } else {
            0
        };
        let (mut names, mut body) = (Vec::new(), v);
        for i in (p.cx.depth..p.cx.depth + n.max(1)).map(Val::dim) {
            body = tc.m.force(body);
            let View::ExtLam(line) = tc.m.view(body) else {
                break;
            };
            names.push(Name(tc.m.aux(body)));
            body = tc.m.app(line, i);
        }
        names.resize(n.max(1) as usize, Name(0));
        let (cx, dims) = self.dimensions(tc, p.cx, (n.max(1), &names));
        let (body, of) = match n {
            0 => (body, Ty::Unknown),
            _ => (tc.m.ext_app(v, dims, ty), Ty::Of(tc.m.family(ty, dims))),
        };
        let step = Step::Word("body of a path abstraction");
        let new = self.part(tc, step, &p.part(0, body, of).within(cx))?;
        let over = |t, &name| tc.m.out().named(Node::ExtLam(t), &[name]);
        Ok(new.map(|t| names.iter().rfold(t, over)))
    }

    #[inline(never)]
    fn subtype(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let View::Sub(a, face, u) = tc.m.view(v) else {
            unreachable!("a subtype")
        };
        let first = p.former(0, p.cx, a);
        let new = self.part(tc, Step::Word("base of the subtype"), &first)?;
        let under =
            |tc: &mut Tc, cx, it: Clause| (cx, applied(tc, u, it.s), Ty::Of(tc.m.subst(a, it.s)));
        let step = |k| Step::Clause("face", "of the subtype", k);
        let all = uncovered(tc, [face]);
        let news = self.under_each(tc, (p, 0), &all, step, &under)?;
        if new.is_none() && news.iter().all(Option::is_none) {
            return Ok(None);
        }
        let (a, rows) = (
            self.term(tc, &first, new),
            self.rows(tc, p.cx, (&all, &news), &under),
        );
        let (face, u) = (tc.m.quote(p.cx, face), tc.mk(Node::Sys(&rows)));
        Ok(Some(tc.mk(Node::Sub(a, face, u))))
    }

    /// Part `k` of a V type or of a `vin`, which is a partial element where the dimension is 0, as a place under that face. `left`: the left type,
    /// or `NONE`. The equivalence gets no type, so it is never an occurrence: the result would be ill typed.
    fn on_the_left(tc: &mut Tc, p: &Place, (v, k): (Val, usize), left: Val) -> (Subst, Place) {
        let face = tc.m.cof_eq(tc.m.part(v, 0), Val::ZERO);
        let s = tc.m.clauses(face).next().expect("a variable may be 0");
        let left = left.some().map(|it| applied(tc, it, s));
        let mut here = p.part(k, applied(tc, tc.m.part(v, k), s), Ty::Unknown);
        match (tc.m.kind(v), k, left) {
            (Kind::V, 1, _) => here.ty = Ty::Type,
            (Kind::V, _, Some(left)) => here.role = Role::Equivalence(left),
            _ => here.ty = left.map_or(Ty::Unknown, Ty::Of),
        }
        (s, here)
    }

    /// `part`, under the face that `s` solves.
    fn part_under(
        &mut self,
        tc: &mut Tc,
        word: &'static str,
        (s, p): (Subst, Place),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        self.under(tc, (p.cx, s), |w, tc, cx| {
            w.part(tc, Step::Word(word), &p.within(cx))
        })
    }

    /// `term`, likewise.
    fn term_under(&mut self, tc: &mut Tc, (s, p): (Subst, Place), new: Option<Tm>) -> Tm {
        let kept = || self.under(tc, (p.cx, s), |w, tc, cx| w.term(tc, &p.within(cx), None));
        new.unwrap_or_else(kept)
    }

    #[inline(never)]
    fn v_type(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let left = Self::on_the_left(tc, p, (v, 1), Val::NONE);
        let a = self.part_under(tc, "V type's left type", left)?;
        let right = p.former(2, p.cx, tc.m.part(v, 2));
        let b = self.part(tc, Step::Word("V type's right type"), &right)?;
        let map = Self::on_the_left(tc, p, (v, 3), tc.m.part(v, 1));
        let e = self.part_under(tc, "V type's equivalence", map)?;
        if [a, b, e] == [None; 3] {
            return Ok(None);
        }
        let (i, a) = (
            tc.m.quote(p.cx, tc.m.part(v, 0)),
            self.term_under(tc, left, a),
        );
        let (b, e) = (self.term(tc, &right, b), self.term_under(tc, map, e));
        Ok(Some(tc.mk(Node::V([i, a, b, e]))))
    }

    #[inline(never)]
    fn v_element(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let ty = Self::former(tc, p);
        let typed = tc.m.kind_of(ty) == Some(Kind::V);
        let [a, b] = [1, 2].map(|k| if typed { tc.m.part(ty, k) } else { Val::NONE });
        let left = Self::on_the_left(tc, p, (v, 1), a);
        let u = self.part_under(tc, "left component of a vin", left)?;
        let right = p.part(2, tc.m.part(v, 2), Ty::known(b));
        let new = self.part(tc, Step::Word("right component of a vin"), &right)?;
        if u.is_none() && new.is_none() {
            return Ok(None);
        }
        // (the types that a `vin` may carry serve to write it; only the type of its place types its parts)
        let carried = [0, 3, 4, 5].map(|k| tc.m.part(v, k));
        let ty = match typed || carried.contains(&Val::NONE) {
            true => typed.then_some(ty),
            false => Some(tc.m.mk(Kind::V, 0, carried)),
        };
        let written = ty.map(|ty| tc.without_lets(p.cx, ty));
        let Some(Node::V([i, a, b, e])) = written.map(|t| tc.m.node(t)) else {
            return Err(lacks_its_type(tc));
        };
        let (u, new) = (self.term_under(tc, left, u), self.term(tc, &right, new));
        Ok(Some(tc.mk(Node::VIn([i, a, b, e, u, new]))))
    }

    #[inline(never)]
    fn coercion(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let parts = tc.m.parts(v);
        let (line, name) = (parts.get(2), tc.m.line_name(parts.get(2)));
        let (cx, i) = self.bind(tc, p.cx, name, Val::INTERVAL);
        // (the line of a stuck coercion is read as it has computed, which shows what it is stuck on)
        let along = tc.m.app(line, i);
        let stuck = tc.m.kind(v) == Kind::StuckCoe;
        let first = p.former(0, cx, if stuck { tc.m.force(along) } else { along });
        let new = self.part(tc, Step::Word("type line of a coercion"), &first)?;
        let second = p.part(1, parts.get(3), Ty::Of(tc.m.app(line, parts.get(0))));
        let moved = self.part(tc, Step::Word("argument of a coercion"), &second)?;
        if new.is_none() && moved.is_none() {
            return Ok(None);
        }
        let [r, s] = [0, 1].map(|k| tc.m.quote(p.cx, parts.get(k)));
        let all = [
            r,
            s,
            self.term(tc, &first, new),
            self.term(tc, &second, moved),
        ];
        let node = match tc.m.kind(v) {
            Kind::FCoe => Node::FCoe(all),
            _ => Node::Coe(all),
        };
        Ok(Some(tc.m.out().named(node, &[name])))
    }

    /// What a stuck form stands on. A search tests it, without η. A round gets it as a type, since those it walks and does not offer.
    fn fixed(p: &Place, (k, v): (usize, Val), ty: Val) -> Place {
        let role = Role::Waited;
        match S::ORDER {
            Order::Round => p.former(k, p.cx, v),
            _ => Place {
                role,
                ..p.part(k, v, Ty::known(ty))
            },
        }
    }

    /// It is visited to refuse a change, not to be written. Its line is visited as the sort at its parameters, without the indices.
    #[inline(never)]
    fn total_coercion(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let parts = tc.m.parts(v);
        let moved = Self::fixed(p, (1, parts.get(3)), tc.m.type_of(parts.get(3)));
        let step = Step::Word("under a stuck total-space coercion");
        let moved = self.part(tc, step, &moved)?;
        let (line, name) = (parts.get(2), tc.m.line_name(parts.get(2)));
        let (cx, i) = self.bind(tc, p.cx, name, Val::INTERVAL);
        let sort = tc.m.app(line, i);
        let sort = tc.m.force(sort);
        let front = tc.m.parts(sort).to(2 + tc.m.params(sort).len()).iter();
        let (d, own) = (tc.m.aux(sort), sort.flags() & (SYM | META));
        let sort = tc.m.make(Kind::DataPart, Tag::Lam, d, own, front);
        let (ty, params) = tc.m.function(sort);
        let line = Self::fixed(&p.within(cx), (0, sort), tc.m.along(ty, params, false));
        let step = Step::Word("parameter line of a stuck total-space coercion");
        match self.part(tc, step, &line)?.or(moved) {
            Some(_) => Err(not_yet(tc, "Tcoe")),
            None => Ok(None),
        }
    }

    #[inline(never)]
    fn composition(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let parts = tc.m.parts(v);
        let (ty, tubes) = (parts.get(2), parts.from(4));
        let first = p.former(0, p.cx, ty);
        let new = self.part(tc, Step::Word("type of a composition"), &first)?;
        let of = |kind, ty| {
            if kind == Kind::HComType {
                Ty::Type
            } else {
                Ty::Of(ty)
            }
        };
        let kind = tc.m.kind(v);
        let second = p.part(1, parts.get(3), of(kind, ty));
        let cap = self.part(tc, Step::Word("cap of a composition"), &second)?;
        let (all, names) = (
            uncovered(tc, tubes.iter().step_by(2)),
            tc.m.tube_names(tubes),
        );
        let under = |tc: &mut Tc, cx, it: Clause| {
            let (cx, i) = tc.m.assume(cx, Val::INTERVAL);
            let line = tc.m.subst(tubes.get(2 * it.face + 1), it.s);
            (cx, tc.m.app(line, i), of(kind, tc.m.subst(ty, it.s)))
        };
        // (the tubes' dimension takes its place among the names, by which heads are told)
        self.bind(tc, p.cx, Name(0), Val::INTERVAL);
        let step = |k| Step::Clause("tube", "of a composition", k);
        let news = self.under_each(tc, (p, 1), &all, step, &under)?;
        if new.is_none() && cap.is_none() && news.iter().all(Option::is_none) {
            return Ok(None);
        }
        let [r, s] = [0, 1].map(|k| tc.m.quote(p.cx, parts.get(k)));
        let front = [
            r,
            s,
            self.term(tc, &first, new),
            self.term(tc, &second, cap),
        ];
        let rows = self.rows(tc, p.cx, (&all, &news), &under);
        let names = Vec::from_iter(all.iter().map(|it| names[it.face]));
        Ok(Some(tc.m.out().named(Node::HCom(front, &rows), &names)))
    }
}
