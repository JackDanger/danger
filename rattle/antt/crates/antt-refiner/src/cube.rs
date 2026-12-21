// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dimensions, cofibrations and cubical terms (s4 §4.8).

use crate::face::{Carried, Meeting};
use crate::hover::Noted;
use crate::wait::{Speaks, Until};
use crate::{Called, Cx, El, Goal, Named, Out, Res, told};
use antt_tree::Place;
use antt_tree::finding::parts::{ForTheKernel, Former, NoDimension, Sortless};
use antt_tree::finding::{
    Blank, CannotInfer, ExpectedDataType, ExpectedType, KernelRejected, Shown, Thing, TypeMismatch,
};
use antt_tree::made::{Dead, Hovered, Shows};
use antt_tree::syntax::{Coercion, Cof, CofId, Dim, List, Marks, Tm as Text, TmId, Tube, Var};
use antt_values::{At, Held, Kind, Node, Subst, Tm, Val, View};

/// The variables that the `∀`s around bind.
struct Foralls<'a>(Var, Option<&'a Foralls<'a>>);

impl<'h> El<'_, 'h> {
    /// A variable that may be a dimension or a cofibration, and its type.
    fn sorted(&mut self, cx: Cx, x: Var) -> Option<(Out, Val)> {
        let known = matches!(self.named(cx, x)?, Named::Level(_) | Named::Term { .. });
        known.then(|| self.variable(cx, x, self.tree[x].at).ok())?
    }

    fn end(&mut self, one: bool) -> Out {
        let (node, val) = if one {
            (Node::One, Val::ONE)
        } else {
            (Node::Zero, Val::ZERO)
        };
        Out {
            tm: self.mk(node),
            val,
        }
    }

    /// Of a variable that a host has given as a dimension: it is read as nothing else.
    pub fn built_as_a_dimension(&self, e: TmId) -> bool {
        self.tree.marks(e).has(Marks::DIMENSION)
    }

    /// A dimension (s4 §4.1).
    pub fn dim(&mut self, cx: Cx, e: TmId) -> Res<Out> {
        let at = self.tree.at(e);
        self.hover(cx, || Noted::Plain(Hovered::Node(e), Shows::Dimension));
        self.mark_read_as_a_dimension(e);
        let found = match self.tree[e] {
            Text::End(one) => return Ok(self.end(one)),
            Text::Blank => return Err(CannotInfer::BlankForADimension.at(at)),
            Text::Var(x) => match self.sorted(cx, x) {
                Some((out, Val::INTERVAL)) => {
                    self.hover_name(cx, Hovered::Head(e), Val::INTERVAL);
                    return Ok(out);
                }
                Some((_, ty)) => match self.open_or_shown(cx, ty) {
                    Ok(waits_on) => NoDimension::VariableOfAnOpenType { waits_on },
                    Err(actual) => NoDimension::VariableOfAnotherType { actual },
                },
                None => NoDimension::NoVariableHere,
            },
            Text::Numeral(_) => NoDimension::Number,
            Text::Cof(_) => NoDimension::Connection,
            _ => NoDimension::AnotherForm,
        };
        Err(TypeMismatch::DimensionExpected { found }.at(at))
    }

    /// The blank on which the type's head form is stuck.
    pub fn stuck_on(&mut self, ty: Val) -> Option<Blank> {
        let head = self.m.former(ty);
        self.m.blocker(head).map(told::blank)
    }

    /// The blank on which the type is stuck, or else the type to show.
    pub fn open_or_shown(&mut self, cx: Cx, ty: Val) -> Result<Blank, Shown> {
        self.stuck_on(ty).ok_or_else(|| self.show(cx, ty))
    }

    /// The head form is a blank under arguments, projections and eliminators alone.
    pub fn headed_by_a_blank(&mut self, head: Val) -> bool {
        let on = self.m.principal_of(head);
        self.m.kind_of(on) == Some(Kind::Blank)
    }

    /// A cofibration (s4 §4.1).
    pub fn cof(&mut self, cx: Cx, phi: CofId, at: Place) -> Res<Out> {
        self.hover(cx, || {
            Noted::Plain(Hovered::Formula(at), Shows::Cofibration)
        });
        self.formula(cx, phi, at)
    }

    fn connected(&mut self, and: bool, a: Out, b: Out) -> Out {
        let (tm, val) = match and {
            true => (Node::And(a.tm, b.tm), self.m.cof_and(a.val, b.val)),
            false => (Node::Or(a.tm, b.tm), self.m.cof_or(a.val, b.val)),
        };
        let tm = self.mk(tm);
        Out { tm, val }
    }

    /// The formula without the clauses that name one of these variables. No clause absorbs another.
    fn without(&mut self, cx: Cx, phi: CofId, at: Place, all: &Foralls) -> Res<Out> {
        self.m.deeper();
        let bound = |d| std::iter::successors(Some(all), |it| it.1).any(|it| d == Dim::Var(it.0));
        if let (Cof::Forall(i, _), true) = (self.tree[phi], self.mode.hovers) {
            self.uncounted(|el| el.bind(cx, Called::Var(i), Val::INTERVAL));
        }
        let holds = match self.tree[phi] {
            Cof::Forall(i, body) => return self.without(cx, body, at, &Foralls(i, Some(all))),
            Cof::Eq(Dim::Zero, Dim::One) | Cof::Eq(Dim::One, Dim::Zero) => false,
            Cof::Eq(r, s) if r == s || bound(r) || bound(s) => {
                for d in [r, s].into_iter().filter(|&d| !bound(d)) {
                    self.written_dim(cx, d, at)?;
                }
                r == s
            }
            Cof::And(a, b) | Cof::Or(a, b) => {
                let and = matches!(self.tree[phi], Cof::And(..));
                let (a, b) = (self.without(cx, a, at, all)?, self.without(cx, b, at, all)?);
                return Ok(match (and, self.m.node(a.tm), self.m.node(b.tm)) {
                    (true, Node::Bot, _) | (true, _, Node::Top) | (false, _, Node::Bot) => a,
                    (true, _, Node::Bot) | (true, Node::Top, _) | (false, Node::Bot, _) => b,
                    _ => self.connected(and, a, b),
                });
            }
            _ => return self.formula(cx, phi, at),
        };
        let (node, val) = match holds {
            true => (Node::Top, Val::TOP),
            false => (Node::Bot, Val::BOT),
        };
        let tm = self.mk(node);
        Ok(Out { tm, val })
    }

    fn formula(&mut self, cx: Cx, phi: CofId, at: Place) -> Res<Out> {
        self.m.deeper();
        match self.tree[phi] {
            Cof::Forall(i, _) => self.without(cx, phi, at, &Foralls(i, None)),
            Cof::Eq(r, s) => {
                let (r, s) = (self.written_dim(cx, r, at)?, self.written_dim(cx, s, at)?);
                let (tm, val) = (self.mk(Node::Eq(r.tm, s.tm)), self.m.cof_eq(r.val, s.val));
                Ok(Out { tm, val })
            }
            Cof::And(a, b) | Cof::Or(a, b) => {
                let (a, b) = (self.formula(cx, a, at)?, self.formula(cx, b, at)?);
                Ok(self.connected(matches!(self.tree[phi], Cof::And(..)), a, b))
            }
            Cof::Var(x) => {
                use TypeMismatch::*;
                let ty = match self.sorted(cx, x) {
                    Some((out, Val::COF_SORT)) => return Ok(out),
                    other => other.ok_or_else(|| NotACofibrationVariable.at(at))?.1,
                };
                Err(match self.open_or_shown(cx, ty) {
                    Ok(waits_on) => CofibrationVariableOfAnOpenType { waits_on }.at(at),
                    Err(actual) => CofibrationVariableExpected { actual }.at(at),
                })
            }
        }
    }

    fn written_dim(&mut self, cx: Cx, d: Dim, at: Place) -> Res<Out> {
        let Dim::Var(x) = d else {
            return Ok(self.end(d == Dim::One));
        };
        let ty = match self.sorted(cx, x) {
            Some((out, Val::INTERVAL)) => return Ok(out),
            other => {
                other
                    .ok_or_else(|| TypeMismatch::NotAnIntervalVariable.at(at))?
                    .1
            }
        };
        Err(match self.open_or_shown(cx, ty) {
            Ok(waits_on) => TypeMismatch::IntervalVariableOfAnOpenType { waits_on }.at(at),
            Err(actual) => TypeMismatch::IntervalVariableExpected { actual }.at(at),
        })
    }

    /// An argument at 𝔽.
    pub fn cof_argument(&mut self, cx: Cx, e: TmId) -> Res<Out> {
        let at = self.tree.at(e);
        self.mark_read(e);
        match self.tree[e] {
            Text::Cof(phi) => self.cof(cx, phi, at),
            Text::Var(x) if !self.built_as_a_dimension(e) => match self.sorted(cx, x) {
                Some((out, Val::COF_SORT)) => {
                    self.hover_name(cx, Hovered::Head(e), Val::COF_SORT);
                    Ok(out)
                }
                _ => Err(TypeMismatch::CofibrationExpected { a_variable: true }.at(at)),
            },
            _ => Err(TypeMismatch::CofibrationExpected { a_variable: false }.at(at)),
        }
    }

    /// A system, `hcom`, `com` or `vin` against a type.
    pub fn check_cube(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        match self.tree[e] {
            Text::Sys(faces) => self.check_system(cx, e, faces, goal),
            Text::Hcom { .. } => self.hcom(cx, e, goal),
            Text::Com { .. } => Ok(self.com(cx, e, Some(goal))?.0),
            _ => self.at_its_head(cx, e, goal.ty, move |el| el.vin(cx, e, goal.ty)),
        }
    }

    /// A coercion, `com`, `V` or `vproj`, and its type.
    pub fn synth_cube(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        match self.tree[e] {
            Text::Coe {
                kind: Coercion::Total,
                ..
            } => self.tcoe(cx, e),
            Text::Coe { .. } => self.coe(cx, e),
            Text::Com { .. } => self.com(cx, e, None),
            Text::V(parts) => self.v_type(cx, parts),
            _ => self.vproj(cx, e),
        }
    }

    /// Reads each tube at the type that `line` has at its dimension, and compares it with the cap at `r` and with earlier tubes.
    fn tubes(
        &mut self,
        cx: Cx,
        (former, tubes): (Former, List<Tube>),
        line: Val,
        (r, cap): (Val, Val),
        mut goal: Goal,
    ) -> Res<Vec<[Tm; 2]>> {
        let mut pieces = Vec::new();
        let (repeated, j) = (former == Former::Hcom, Val::dim(cx.depth()));
        goal.faces = 0;
        if self.carries() {
            let (start, cap) = (self.m.cof_eq(j, r), self.m.mk(Kind::Delay, 0, [cap]));
            goal.faces = self.carry(0, Carried::Face(start, cap));
        }
        for tube in &self.tree[tubes] {
            let (phi, at) = (self.cof(cx, tube.cof, tube.at)?, self.tree.at(tube.body));
            let (inner, _) = self.bind(cx, Called::Var(tube.dim), Val::INTERVAL);
            let ty = move |el: &mut El, s| el.on_at(line, j, s);
            let u = self.check_under(inner, phi.val, tube.body, Dead::Term, &ty, goal)?;
            let this = self.m.line_in(cx.k.env, u);
            let start = Meeting::Cap(former, r);
            self.agree((cx, at), phi.val, start, repeated, &mut |el, s| {
                let [ty, got] = [line, this].map(|it| el.on_at(it, r, s));
                [ty, got, el.m.subst(cap, s)]
            })?;
            let (what, row) = (|it| Meeting::Parts(former, it), [phi, Out::term(u)]);
            self.meets_earlier(
                (inner, at, Val::TOP),
                &mut pieces,
                row,
                (&what, repeated),
                &ty,
            )?;
            goal.faces = self.carry_last(goal.faces, Val::TOP, &pieces);
        }
        Ok(pieces.iter().map(|it| it.row).collect())
    }

    fn composition(&mut self, front: [Tm; 4], tubes: List<Tube>, rows: &[[Tm; 2]]) -> Tm {
        let tree = self.tree;
        let names = Vec::from_iter(tree[tubes].iter().map(|it| self.name(tree[it.dim].name)));
        self.m.out().named(Node::HCom(front, rows), &names)
    }

    /// A coercion whose line binds `dim`.
    fn along(&mut self, dim: Var, node: Node) -> Tm {
        let name = self.name(self.tree[dim].name);
        self.m.out().named(node, &[name])
    }

    /// `hcom` against a type (s4 §4.8).
    fn hcom(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let Text::Hcom { r, s, cap, tubes } = self.tree[e] else {
            unreachable!()
        };
        let (r, s) = (self.dim(cx, r)?, self.dim(cx, s)?);
        if self.m.is_pretype(cx.depth(), goal.ty) {
            let expected = self.show(cx, goal.ty);
            return Err(KernelRejected::HcomInAPretype { expected }.at(self.tree.at(e)));
        }
        let want = !tubes.is_empty();
        let goal = Goal {
            want,
            faces: 0,
            ..goal
        };
        let cap = self.check(cx, cap, goal)?;
        let line = self.m.mk(Kind::Delay, 0, [goal.ty]);
        let rows = self.tubes(cx, (Former::Hcom, tubes), line, (r.val, cap.val), goal)?;
        let a = self.quote(cx, goal.ty);
        Ok(Out::term(self.composition(
            [r.tm, s.tm, a, cap.tm],
            tubes,
            &rows,
        )))
    }

    /// The ends, and the line of types between them: its context, its term and its value.
    fn line_of(
        &mut self,
        cx: Cx,
        [r, s, text]: [TmId; 3],
        dim: Var,
        refuse: impl FnOnce(Sortless, Shown) -> ExpectedType,
    ) -> Res<([Out; 3], Cx)> {
        let (r, s) = (self.dim(cx, r)?, self.dim(cx, s)?);
        let (inner, _) = self.bind(cx, Called::Var(dim), Val::INTERVAL);
        let tm = self.kan_type(inner, text, false, refuse)?.0.tm;
        let val = self.m.line_in(cx.k.env, tm);
        Ok(([r, s, Out { tm, val }], inner))
    }

    /// `com` (s4 §4.8).
    fn com(&mut self, cx: Cx, e: TmId, goal: Option<Goal>) -> Res<(Out, Val)> {
        let Text::Com {
            r,
            s,
            dim,
            line,
            cap,
            tubes,
        } = self.tree[e]
        else {
            unreachable!()
        };
        let ([r, s, a], _) = self.line_of(cx, [r, s, line], dim, |line_is, ty| {
            ExpectedType::LineOfAComInNoUniverse { line_is, ty }
        })?;
        let (line, [start, end]) = (a.val, [r, s].map(|it| self.m.app(a.val, it.val)));
        if let Some(goal) = goal {
            let lands = |expected, actual, reason| TypeMismatch::ComLandsElsewhere {
                actual,
                expected,
                reason,
            };
            self.same_types(cx, self.tree.at(e), [end, goal.ty], true, lands)?;
        }
        let goal = Goal {
            want: !tubes.is_empty(),
            ..Goal::part(start)
        };
        let cap = self.check(cx, cap, goal)?;
        let mut rows = self.tubes(cx, (Former::Com, tubes), line, (r.val, cap.val), goal)?;
        let (here, tube) = (cx.k, self.m.assume(cx.k, Val::INTERVAL).0);
        let to = self.m.weaken(At { tm: s.tm, cx: here }, tube);
        let moved = self.m.weaken_under(At { tm: a.tm, cx: here }, 1, tube);
        let j = self.m.out().var(0);
        for [_, u] in &mut rows {
            *u = self.along(dim, Node::Coe([j, to, moved, *u]));
        }
        let (cap, ty) = (
            self.along(dim, Node::Coe([r.tm, s.tm, a.tm, cap.tm])),
            self.quote(cx, end),
        );
        Ok((
            Out::term(self.composition([r.tm, s.tm, ty, cap], tubes, &rows)),
            end,
        ))
    }

    /// `coe` and `fcoe` (s4 §4.8).
    fn coe(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let Text::Coe {
            kind,
            r,
            s,
            dim,
            line: text,
            body,
        } = self.tree[e]
        else {
            unreachable!()
        };
        let ([r, s, a], inner) = self.line_of(cx, [r, s, text], dim, |line_is, ty| {
            ExpectedType::LineOfACoeInNoUniverse { line_is, ty }
        })?;
        let [start, end] = [r, s].map(|it| self.m.app(a.val, it.val));
        if kind == Coercion::Coe {
            let x = self.check_part(cx, body, start)?;
            return Ok((
                Out::term(self.along(dim, Node::Coe([r.tm, s.tm, a.tm, x]))),
                end,
            ));
        }
        let (at, generic) = (self.tree.at(text), self.m.app(a.val, Val::dim(cx.depth())));
        let go = move |el: &mut El, _| {
            use ExpectedDataType::*;
            let head = el.m.former(generic);
            let View::Data(d, sort, lv, _) = el.m.view(head) else {
                return Err(match el.open_or_shown(inner, generic) {
                    Ok(undetermined) => LineOfAnFcoeIsOpen { undetermined }.at(at),
                    Err(line) => LineOfAnFcoeIsNoDataType { line }.at(at),
                });
            };
            let data_type = el.thing_of_type(head);
            if el.m.indices(head).is_empty() {
                return Err(FcoeAtADataTypeWithoutIndices { data_type }.at(at));
            }
            let zero = (el.m).substitution(&mut [(cx.depth(), Val::ZERO)], Held::NONE);
            let indices = el.m.indices(head).iter();
            let params = el.m.params(head).iter().map(|p| el.m.subst(p, zero));
            let all = Vec::from_iter(params.chain(indices));
            let (fixed, dimension) = (el.m.data_value(d, sort, lv, &all), Thing::Var(dim));
            let varies = |expected, actual, reason| TypeMismatch::FcoeVariesTheParameters {
                data_type,
                actual,
                dimension,
                expected,
                reason,
            };
            el.same_types(inner, at, [generic, fixed], true, varies)?;
            let x = el.check_part(cx, body, start)?;
            Ok(Out::term(el.along(dim, Node::FCoe([r.tm, s.tm, a.tm, x]))))
        };
        let out = self.wait(cx, end, at, Until::Head(generic), Speaks::Refuses, go)?;
        Ok((out, end))
    }

    /// A term whose type's head form the rule takes apart, out of its subtypes.
    pub fn taken_apart(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let (out, ty) = self.synth(cx, e, false)?;
        self.unwrapped(cx, self.tree.at(e), out, ty)
    }

    /// `tcoe` (s4 §4.8).
    fn tcoe(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let Text::Coe {
            r,
            s,
            dim,
            line: text,
            body,
            ..
        } = self.tree[e]
        else {
            unreachable!()
        };
        let (r, s, (x, ty)) = (
            self.dim(cx, r)?,
            self.dim(cx, s)?,
            self.taken_apart(cx, body)?,
        );
        self.at_the_head_of(cx, e, ty, move |el| {
            use ExpectedDataType::*;
            let (head, at) = (el.m.former(ty), el.tree.at(body));
            let View::Data(d, sort, ..) = el.m.view(head) else {
                return Err(match el.open_or_shown(cx, ty) {
                    Ok(undetermined) => TcoeOfAnOpenType { undetermined }.at(at),
                    Err(actual) => TcoeOfNoDataType { actual }.at(at),
                });
            };
            let (data_type, indices) = (el.thing_of_type(head), el.m.indices(head));
            if indices.is_empty() {
                return Err(TcoeAtADataTypeWithoutIndices { data_type }.at(at));
            }
            let (inner, _) = el.bind(cx, Called::Var(dim), Val::INTERVAL);
            let Out { tm: a, val } = el.part_by_part(|el| el.line_of_a_tcoe(inner, text))?;
            if let Some(undetermined) = el.stuck_on(val) {
                return Err(LineOfATcoeIsOpen {
                    data_type,
                    undetermined,
                }
                .at(el.tree.at(text)));
            }
            let (name, params) = antt_values::data::spine(el.m.terms, a);
            if !matches!(el.m.node(name), Node::Data(its, k, _) if (its, k) == (d, sort))
                || params.len() != el.m.params(head).len()
            {
                let line = el.show_tm(inner, a);
                return Err(LineOfATcoeIsAnother { data_type, line }.at(el.tree.at(text)));
            }
            let line = el.m.line_in(cx.k.env, a);
            let start = el.m.apps(line, [r.val].into_iter().chain(indices.iter()));
            let begins = |expected, actual, reason| TypeMismatch::TcoeBeginsElsewhere {
                actual,
                expected,
                reason,
            };
            let (_, waits) = el.all_held(|el| el.same_types(cx, at, [ty, start], false, begins))?;
            if waits.is_some() {
                let (actual, expected) = (el.show(cx, ty), el.show(cx, start));
                return Err(CannotInfer::TcoeMayBeginElsewhere { actual, expected }.at(at));
            }
            let carried = Vec::from_iter(indices.iter().map(|ix| el.quote(cx, ix)));
            let tm = el.along(dim, Node::TCoe([r.tm, s.tm, a, x.tm], &carried));
            Ok((Out::term(tm), el.m.tcoe_type(r.val, s.val, line, indices)))
        })
    }

    /// `V r A B e` (s4 §4.8).
    fn v_type(&mut self, cx: Cx, [r, a, b, e]: [TmId; 4]) -> Res<(Out, Val)> {
        let r = self.dim(cx, r)?;
        let (b, level) = self.kan_type(cx, b, true, |b_is, ty| {
            ExpectedType::BOfAVTypeInNoUniverse { b_is, ty }
        })?;
        let (zero, universe) = (self.m.cof_eq(r.val, Val::ZERO), self.m.universe_at(level));
        let goal = Goal::wanted(universe);
        let a = self.check_under(cx, zero, a, Dead::InAV, &|_, _| universe, goal)?;
        let left = self.m.delay_in(cx.k.env, a);
        let ty = |el: &mut El, s| {
            let (a, b) = (el.on(left, s), el.m.subst(b.val, s));
            el.m.equiv_at(level, a, b)
        };
        let e = self.check_under(cx, zero, e, Dead::InAV, &ty, Goal::part(universe))?;
        Ok((Out::term(self.mk(Node::V([r.tm, a, b.tm, e]))), universe))
    }

    /// A type in head form as a term of that form, whatever let names it.
    fn form_of(&mut self, cx: Cx, ty: Val) -> Node<'h> {
        let mut t = self.quote(cx, ty);
        if self.m.terms.var(t).is_some() {
            let mut bare = cx.k;
            bare.lets = Val::NONE;
            t = self.m.quote(bare, ty);
        }
        self.m.node(t)
    }

    fn v_terms(&mut self, cx: Cx, ty: Val) -> [Tm; 4] {
        let Node::V(parts) = self.form_of(cx, ty) else {
            unreachable!()
        };
        parts
    }

    fn vin(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Out> {
        let (Text::Vin([r, a, b]), head) = (self.tree[e], self.m.former(ty)) else {
            unreachable!()
        };
        let written = self.dim(cx, r)?;
        if self.m.kind_of(head) != Some(Kind::V) {
            return Err(match self.open_or_shown(cx, ty) {
                Ok(undetermined) => TypeMismatch::VinAtAnOpenType { undetermined },
                Err(expected) => TypeMismatch::VinAtNoVType { expected },
            }
            .at(self.tree.at(e)));
        }
        let [i, left, right, equiv] = [0, 1, 2, 3].map(|k| self.m.part(head, k));
        if written.val != i {
            let (written, of_the_type) = (self.show(cx, written.val), self.show(cx, i));
            let it = KernelRejected::VinAtAnotherDimension {
                written,
                of_the_type,
            };
            return Err(it.at(self.tree.at(r)));
        }
        let goal = Goal::wanted(right);
        let (v, zero) = (self.check(cx, b, goal)?, self.m.cof_eq(i, Val::ZERO));
        let u = self.check_under(cx, zero, a, Dead::InAV, &|el, s| el.on(left, s), goal)?;
        let part = self.m.delay_in(cx.k.env, u);
        let at = self.tree.at(b);
        self.agree((cx, at), zero, Meeting::Vin, true, &mut |el, s| {
            let (f, u) = (el.on(equiv, s), el.on(part, s));
            let [ty, got] = [right, v.val].map(|it| el.m.subst(it, s));
            [ty, got, el.m.equiv_app(f, u)]
        })?;
        let [_, a, b, e] = self.v_terms(cx, head);
        Ok(Out::term(
            self.mk(Node::VIn([written.tm, a, b, e, u, v.tm])),
        ))
    }

    /// A rule that takes the type of its subject apart waits only for a blank that is older than the check in hand.
    pub fn at_the_head_of(
        &mut self,
        cx: Cx,
        e: TmId,
        ty: Val,
        go: impl FnOnce(&mut El<'_, '_>) -> Res<(Out, Val)> + 'static,
    ) -> Res<(Out, Val)> {
        match self.stuck_on(ty) {
            Some(it) if self.now.can_wait_for(it.0) => {
                self.synth_waits(cx, self.tree.at(e), Until::Head(ty), go)
            }
            _ => go(self),
        }
    }

    fn vproj(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let Text::Vproj([r, v, equiv]) = self.tree[e] else {
            unreachable!()
        };
        let (written, (x, ty)) = (self.dim(cx, r)?, self.taken_apart(cx, v)?);
        self.at_the_head_of(cx, e, ty, move |el| {
            let (head, at) = (el.m.former(ty), el.tree.at(v));
            if el.m.kind_of(head) != Some(Kind::V) {
                return Err(match el.open_or_shown(cx, ty) {
                    Ok(undetermined) => TypeMismatch::VprojOfAnOpenType { undetermined }.at(at),
                    Err(actual) => TypeMismatch::VprojOfNoVType { actual }.at(at),
                });
            }
            let [i, left, right, its] = [0, 1, 2, 3].map(|k| el.m.part(head, k));
            if written.val != i {
                let (written, of_the_type) = (el.show(cx, written.val), el.show(cx, i));
                let it = KernelRejected::VprojAtAnotherDimension {
                    written,
                    of_the_type,
                };
                return Err(it.at(el.tree.at(r)));
            }
            let open = move |el: &mut El| match el.m.sort_of(cx.depth(), right).level() {
                Ok(_) => None,
                Err(_) => el.first_open(right),
            };
            let (whole, until) = (el.tree.at(e), Until::Asked(Box::new(open)));
            let out = el.wait(cx, right, whole, until, Speaks::Refuses, move |el, _| {
                let Ok(level) = el.m.sort_of(cx.depth(), right).level() else {
                    let (what, through) = (ForTheKernel::UniverseOfAType, None);
                    let open = told::meta(el.first_open(right).expect("open"));
                    let it = CannotInfer::TermForTheKernelMentionsSomethingOpen {
                        what,
                        open,
                        through,
                    };
                    return Err(it.at(at));
                };
                let zero = el.m.cof_eq(i, Val::ZERO);
                let of = |el: &mut El, s| {
                    let (a, b) = (el.on(left, s), el.m.subst(right, s));
                    el.m.equiv_at(level, a, b)
                };
                let goal = Goal::wanted(right);
                let given = el.check_under(cx, zero, equiv, Dead::InAV, &of, goal)?;
                let (part, at) = (el.m.delay_in(cx.k.env, given), el.tree.at(e));
                el.agree((cx, at), zero, Meeting::Equivalence, true, &mut |el, s| {
                    [of(el, s), el.on(part, s), el.on(its, s)]
                })?;
                let [_, a, b, _] = el.v_terms(cx, head);
                Ok(Out::term(
                    el.mk(Node::VProj([written.tm, a, b, given, x.tm])),
                ))
            })?;
            Ok((out, right))
        })
    }

    /// The ends, base and tubes of a composite type in head form, as terms.
    fn composite_terms(&mut self, cx: Cx, ty: Val) -> ([Tm; 3], Vec<[Tm; 2]>) {
        let Node::HCom([r, s, _, a], tubes) = self.form_of(cx, ty) else {
            unreachable!()
        };
        ([r, s, a], tubes.to_vec())
    }

    /// A pair against a composite type (s4 §4.8).
    pub fn check_box(&mut self, cx: Cx, e: TmId, parts: List<TmId>, ty: Val) -> Res<Out> {
        let &[sides, cap] = &self.tree[parts] else {
            let components = parts.len() as u32;
            return Err(TypeMismatch::TupleAtACompositeType { components }.at(self.tree.at(e)));
        };
        let [r, s, base] = [0, 1, 3].map(|k| self.m.part(ty, k));
        let tubes = self.m.parts(ty).from(4).to_vec();
        let tubes = tubes.as_chunks::<2>().0;
        let goal = Goal::wanted(base);
        let a = self.check(cx, cap, goal)?;
        let (([from, to, over], lines), whole) = (self.composite_terms(cx, ty), self.tree.at(e));
        // each with the number of its tube and its face
        let face = |(&[val, _], &[tm, _]): (&[Val; 2], &[Tm; 2])| Out { tm, val };
        let all = tubes.iter().zip(&lines).map(face).enumerate();
        let live = all.filter(|it| !self.branches(it.1.val).is_empty());
        let mut texts = Vec::from_iter(live.map(|(k, phi)| (k, phi, sides)));
        if let (Text::Sys(faces), false) = (self.tree[sides], texts.is_empty()) {
            let each = (self.tree[faces].iter()).map(|f| Ok((self.cof(cx, f.cof, f.at)?, f.body)));
            let mut left = each.collect::<Res<Vec<_>>>()?;
            // a side for the tube's face, or one for each branch of it
            let own = |&(k, phi, _): &(usize, Out, TmId)| {
                let mut take = |el: &mut Self, phi| {
                    let j = left.iter().position(|it| el.m.equivalent(it.0.val, phi))?;
                    Some(left.remove(j))
                };
                if let Some((_, text)) = take(self, phi.val) {
                    return Some(vec![(k, phi, text)]);
                }
                let each = self.branches(phi.val).into_iter().map(|s| {
                    let clause = self.m.clause(s);
                    take(self, clause).map(|(phi, text)| (k, phi, text))
                });
                each.collect()
            };
            let found = texts.iter().map(own).collect::<Option<Vec<_>>>();
            texts = (found.filter(|_| left.is_empty())).map_or(texts, |it| it.concat());
            if texts.iter().any(|it| it.2 != sides) {
                self.mark_read(sides);
            }
        }
        match texts.is_empty() {
            true => self.passed_over(cx, Val::BOT, sides, Dead::Term),
            false => self.visits(sides, None),
        }
        let mut pieces = Vec::new();
        let again = texts.len() > 1 && texts.iter().all(|it| it.2 == sides);
        let first = self.next_assumed();
        for (nth, &(k, face, text)) in texts.iter().enumerate() {
            let (phi, line) = (face.val, tubes[k][1]);
            let of = |el: &mut El, at: Subst| el.on_at(line, s, at);
            let here = match again {
                true => self.one_reading(cx, [nth, texts.len(), first]),
                false => cx,
            };
            let read = |el: &mut Self| el.check_under(here, phi, text, Dead::Term, &of, goal);
            let u = match again {
                true => self.until_it_ends(read),
                false => read(self),
            }?;
            // (of a system each face has been checked, though their agreement may wait for the cap)
            let built = |el: &mut Self, t| match (el.tree[text], el.m.node(t)) {
                (Text::Sys(faces), Node::Blank(id)) if faces.len() > 1 => {
                    el.behind(id).unwrap_or(t)
                }
                _ => t,
            };
            let seen = match self.m.node(u) {
                Node::Sys(rows) if self.branches(phi).len() > 1 => {
                    let rows = Vec::from_iter(rows.iter().map(|&[c, t]| [c, built(self, t)]));
                    self.mk(Node::Sys(&rows))
                }
                _ => built(self, u),
            };
            let side = self.m.delay_in(cx.k.env, seen);
            self.agree(
                (cx, whole),
                phi,
                Meeting::CapOfAPair,
                true,
                &mut |el, at| {
                    let [r, s, line, base, cap] =
                        [r, s, line, base, a.val].map(|v| el.m.subst(v, at));
                    let side = el.on(side, at);
                    [base, cap, el.m.coe(s, r, line, side)]
                },
            )?;
            let row = [face, Out::term(u)];
            let what = (&Meeting::SidesOfAPair as &dyn Fn(_) -> _, true);
            self.meets_earlier((cx, whole, Val::TOP), &mut pieces, row, what, &of)?;
        }
        let side = |(k, &[phi, b]): (usize, &[Tm; 2])| {
            let own = texts.iter().zip(&pieces).filter(|it| it.0.0 == k);
            match Vec::from_iter(own.map(|it| it.1.row))[..] {
                [[_, only]] => [phi, b, only],
                ref rows => [phi, b, self.mk(Node::Sys(rows))],
            }
        };
        let sides = Vec::from_iter(lines.iter().enumerate().map(side));
        let names = self.m.tube_names(self.m.parts(ty).from(4));
        let pair = Node::Box([from, to, over, a.tm], &sides);
        Ok(Out::term(self.m.out().named(pair, &names)))
    }

    /// `cap v`, of a term in hand whose type is this composite type in head form.
    pub fn cap_of(&mut self, cx: Cx, v: Tm, ty: Val) -> (Out, Val) {
        let ([r, s, base], tubes) = self.composite_terms(cx, ty);
        let names = self.m.tube_names(self.m.parts(ty).from(4));
        let cap = (self.m.out()).named(Node::Cap([r, s, base, v], &tubes), &names);
        (Out::term(cap), self.m.part(ty, 3))
    }
}
