// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! λ, `let`, and the patterns that they bind (s4 §4.2, §4.4, §4.11).

use crate::face::{Carried, Read};
use crate::former::Known;
use crate::rules::of_a_term;
use crate::skeleton::Implicit;
use crate::unify::refine_to_product;
use crate::wait::{Late, Site, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res, Sort, told};
use antt_tree::finding::parts::{AtBinder, CheckedOnly};
use antt_tree::finding::{
    CannotInfer, ExpectedFunctionType, ExpectedType, LevelOrigin, Meets, Thing, TypeMismatch,
};
use antt_tree::made::Dead;
use antt_tree::syntax::{ArgLabel, LamBinder, List, Pat, PatId, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{Binder, Name, Tm, Val, View};

/// A λ, from one of its binders on.
#[derive(Clone, Copy)]
struct Lam {
    e: TmId,
    binders: List<LamBinder>,
    /// of the first binder's names
    var: usize,
    known: Known,
    bound: u32,
    body: TmId,
}

impl Lam {
    fn next(self, names: usize) -> Lam {
        let (bound, var) = (self.bound + 1, self.var + 1);
        match var == names {
            true => Lam {
                binders: self.binders.skip(1),
                var: 0,
                known: None,
                bound,
                ..self
            },
            false => Lam { var, bound, ..self },
        }
    }
}

/// What is read when a pattern's names are bound.
#[derive(Clone, Copy)]
enum Then {
    Lam(Lam, Goal),
    Check(TmId, Goal),
    Synth(TmId, bool),
    Type(TmId),
}

/// A pattern, and what it takes apart: a term with its value, the term's context and its type.
#[derive(Clone, Copy)]
pub struct Part {
    pub pat: PatId,
    pub whole: Out,
    pub cx: Cx,
    pub ty: Val,
}

/// The binder that a domain asks of a λ.
pub fn binder_at(dom: Val) -> Binder {
    match dom {
        Val::INTERVAL => Binder::Dim,
        Val::COF_SORT => Binder::Cof,
        _ => Binder::Term,
    }
}

impl El<'_, '_> {
    /// `e` at a goal whose next place is an implicit one of the signature (s4 §4.11)
    pub fn check_ahead(&mut self, cx: Cx, e: TmId, it: Implicit, goal: Goal) -> Res<Out> {
        match self.tree[e] {
            Text::Lam(..) => self.check_form(cx, e, goal),
            Text::Elim { subject: None, .. } if !self.is_bound_outside(cx, goal) => {
                self.check_form(cx, e, goal)
            }
            _ => self.insert(cx, e, it, goal, &mut |el, cx, goal| el.check(cx, e, goal)),
        }
    }

    /// Among the implicit places that are next is an instance, or behind them stands `[φ]`.
    fn is_bound_outside(&mut self, cx: Cx, goal: Goal) -> bool {
        let run = self.places(goal.ahead).map_while(|it| it);
        if run.clone().any(|it| it.instance) {
            return true;
        }
        let run = run.count() as u32;
        let mut ty = self.m.former(goal.ty);
        for level in cx.depth()..cx.depth() + run {
            let dom = self.m.pi_dom(ty);
            let x = self.m.fresh_variable(level, dom).1;
            ty = self.m.pi_cod(ty, x);
            ty = self.m.former(ty);
        }
        matches!(self.m.view(ty), View::Pi(dom, _) if matches!(self.m.node(dom), crate::Node::PrfSort(_)))
    }

    /// Under the Π `pi`, at the variable `x`.
    pub fn past_binder(&mut self, pi: Val, x: Val, goal: Goal) -> Goal {
        Goal {
            ty: self.m.pi_cod(pi, x),
            want: false,
            faces: self.carry(goal.faces, Carried::At(x)),
            ahead: self.place(goal.ahead).1,
        }
    }

    /// A λ that the text does not write.
    pub fn insert(&mut self, cx: Cx, e: TmId, it: Implicit, goal: Goal, read: Read) -> Res<Out> {
        let pi = self.m.former(goal.ty);
        if !matches!(self.m.view(pi), View::Pi(..)) {
            return Err(Finding::internal(
                self.tree.at(e),
                "the type at an implicit place is no function type",
            ));
        }
        let dom = self.m.pi_dom(pi);
        let cx = self.before_the_place(cx, goal.ahead, it.name);
        let (mut inner, x) = self.bind(cx, Called::Hint(it.name), dom);
        if it.instance {
            inner = self.a_candidate(inner, cx.depth());
        }
        let goal = self.past_binder(pi, x, goal);
        let body = read(self, inner, goal)?;
        Ok(Out::term(self.m.out().lam(
            it.name,
            binder_at(dom),
            body.tm,
        )))
    }

    /// A λ against a type (s4 §4.4).
    pub fn check_lam(
        &mut self,
        cx: Cx,
        e: TmId,
        binders: List<LamBinder>,
        body: TmId,
        goal: Goal,
    ) -> Res<Out> {
        let (var, known, bound) = (0, None, 0);
        self.lam(
            cx,
            Lam {
                e,
                binders,
                var,
                known,
                bound,
                body,
            },
            goal,
        )
    }

    fn lam(&mut self, cx: Cx, mut l: Lam, goal: Goal) -> Res<Out> {
        let Some(&binder) = self.tree[l.binders].first() else {
            return self.check(cx, l.body, goal);
        };
        self.m.deeper();
        let cx = self.for_a_lambda(cx, goal.ty);
        if l.bound > 0 {
            let ty = self.m.open(goal.ty);
            let phi = self.partial(ty);
            if let Some(phi) = phi {
                let written = |b: &LamBinder| match *b {
                    LamBinder::Typed(_, a) | LamBinder::Pattern(_, Some(a)) => Some(a),
                    _ => None,
                };
                let types = self.tree[l.binders].iter().filter_map(written);
                self.binders_passed_over(cx, phi, [l.body, l.e], Dead::Binders, types);
            }
            let e = if phi.is_some() { l.body } else { l.e };
            if let Some(out) = self.enter_by(cx, e, goal, &mut |el, cx, g| el.lam(cx, l, g))? {
                return Ok(out);
            }
        }
        match (self.place(goal.ahead).0, binder) {
            (Some(it), LamBinder::Implicit(label, _)) if self.answers(label, it, goal.ahead)? => {}
            (Some(it), _) => {
                let l = Lam {
                    bound: l.bound + 1,
                    ..l
                };
                return self.insert(cx, l.e, it, goal, &mut |el, cx, g| el.lam(cx, l, g));
            }
            (None, LamBinder::Implicit(label, _)) => {
                let written = Thing::Label(label.label.name, label.instance);
                let it = CannotInfer::ImplicitBinderAnswersNothing { written };
                return Err(it.at(label.label.at));
            }
            _ => {}
        }
        let pi = self.m.former(goal.ty);
        match self.m.view(pi) {
            View::Pi(..) => {}
            View::Ext(n, ..) => return self.lam_into_cube(cx, l, (n, pi), goal),
            _ if self.m.blocker(pi).is_some() => {
                let at = self.tree.at(l.e);
                let l = Lam {
                    bound: l.bound.max(1),
                    ..l
                };
                let go = move |el: &mut El, when| match when {
                    When::Ready => el.lam(cx, l, goal),
                    When::Last => Err(el.no_function_type(cx, l, goal.ty)),
                };
                return self.wait(cx, goal.ty, at, Until::Head(pi), Speaks::Refuses, go);
            }
            _ => return Err(self.no_function_type(cx, l, goal.ty)),
        }
        let dom = self.m.pi_dom(pi);
        let (called, written, names) = match binder {
            LamBinder::Var(x) | LamBinder::Implicit(_, x) => (Called::Var(x), None, 1),
            LamBinder::Typed(xs, a) => (Called::Var(self.tree[xs][l.var]), Some(a), xs.len()),
            LamBinder::Pattern(_, a) => (Called::Hint(Name(0)), a, 1),
        };
        let kept = match written {
            Some(a) => self.annotation(cx, (a, l.var + 1 < names), dom, &mut l.known)?,
            None => None,
        };
        let name = match self.binder_name(called) {
            Name(0) => self.m.terms.binder(self.m.text_in(pi)),
            written => written,
        };
        let called = if let Called::Hint(_) = called {
            Called::Hint(name)
        } else {
            called
        };
        let cx = self.before_the_place(cx, goal.ahead, self.m.terms.binder(self.m.text_in(pi)));
        let (bound, x) = self.bind_shown(cx, called, name, dom);
        let mut inner = bound;
        if let Some(a) = kept {
            inner = self.define(inner, Called::Hint(Name(0)), a.val, x);
        }
        let (goal, l) = (self.past_binder(pi, x, goal), l.next(names));
        let mut body = match binder {
            LamBinder::Pattern(pat, _) => {
                let at = self.first_name(pat);
                if let Some(domain_is) = self.binder_sort(dom) {
                    return Err(TypeMismatch::PatternAtABinderSort { domain_is }.at(at));
                }
                let tm = self.m.out().var(0);
                let part = Part {
                    pat,
                    whole: Out { tm, val: x },
                    cx: bound,
                    ty: dom,
                };
                self.take_apart(inner, vec![part], (at, false), Then::Lam(l, goal))?
                    .0
                    .tm
            }
            _ => self.lam(inner, l, goal)?.tm,
        };
        if let Some(a) = kept {
            let (a, x) = (self.weaken(a.tm, cx, bound), self.m.out().var(0));
            body = self.m.out().let_in(Name(0), a, x, body);
        }
        Ok(Out::term(self.m.out().lam(name, binder_at(dom), body)))
    }

    /// Whether `{x}` binds this place. If not, it must name a later one.
    fn answers(&mut self, label: ArgLabel, it: Implicit, ahead: u32) -> Res<bool> {
        let (name, at) = (self.name(label.label.name), label.label.at);
        let fits = |it: Implicit| (it.name, it.instance) == (name, label.instance);
        let mut run = self.places(ahead).map_while(|it| it);
        match run.find(|it| it.name == name) {
            _ if self.places(ahead).flatten().any(fits) => Ok(fits(it)),
            Some(found) => {
                let (binder, binds) = (implicit_thing(found), true);
                Err(TypeMismatch::InOtherBrackets { binder, binds }.at(at))
            }
            None => {
                let here = self
                    .places(ahead)
                    .map_while(|it| it)
                    .map(implicit_thing)
                    .collect();
                let written = Thing::Label(label.label.name, label.instance);
                Err(CannotInfer::NamesNoImplicitOfTheSignature { written, here }.at(at))
            }
        }
    }

    fn no_function_type(&mut self, cx: Cx, l: Lam, ty: Val) -> Finding {
        let name = |x| {
            (
                AtBinder::Name {
                    written: Thing::Var(x),
                },
                self.tree[x].at,
            )
        };
        let (binder, at) = match self.tree[l.binders][0] {
            LamBinder::Var(x) | LamBinder::Implicit(_, x) => name(x),
            LamBinder::Typed(xs, _) => name(self.tree[xs][l.var]),
            LamBinder::Pattern(p, _) => match self.tree[p] {
                Pat::Tuple(_) => (AtBinder::TuplePattern, self.tree.at(l.e)),
                _ => (AtBinder::PatternOfARecord, self.tree.at(l.e)),
            },
        };
        let head = self.m.former(ty);
        match self.m.blocker(head) {
            Some(b) => ExpectedFunctionType::LambdaAtAnOpenType {
                undetermined: told::blank(b),
            },
            None => ExpectedFunctionType::LambdaAtNoFunctionType {
                at: binder,
                bound_already: l.bound,
                expected: self.show(cx, ty),
            },
        }
        .at(at)
    }

    /// Compares the type written on a binder, perhaps for later names too, with the domain. Returns that type if it stays in the term
    /// (s4 §4.4).
    fn annotation(
        &mut self,
        cx: Cx,
        a: (TmId, bool),
        dom: Val,
        known: &mut Known,
    ) -> Res<Option<Out>> {
        if self.now.around > 0 || self.now.inside {
            return self.meets_the_domain(cx, a, dom, known);
        }
        self.until_it_ends(|el| {
            el.now.annotates = true;
            el.meets_the_domain(cx, a, dom, known)
        })
    }

    /// `shared`: the annotation `a` serves more names than one.
    fn meets_the_domain(
        &mut self,
        cx: Cx,
        (a, shared): (TmId, bool),
        dom: Val,
        known: &mut Known,
    ) -> Res<Option<Out>> {
        let read = self.type_of_group(cx, a, known);
        // (the comparison with the domain may wake the calls that wait in the annotation, for all names that share it)
        if let (true, Some((Some(_), first, _))) = (shared, *known) {
            self.serves_another(first);
        }
        self.now.annotates = false;
        let (at, (written, sort)) = (self.tree.at(a), read?);
        if sort == Sort::Proof {
            return Err(TypeMismatch::BinderAnnotatedAsAProof.at(at));
        }
        let refuse = |el: &mut Self, reason| {
            let (expected, actual) = (el.show(cx, dom), el.show_tm(cx, written.tm));
            TypeMismatch::AnnotationAgainstTheDomain {
                expected,
                actual,
                reason,
            }
            .at(at)
        };
        if sort.binder().is_some() {
            return if written.val == dom {
                Ok(None)
            } else {
                Err(refuse(self, None))
            };
        }
        let (late, stays) = (Late::Types, !self.ambient(cx).declared_type);
        self.same(
            Site::new(cx, at, late),
            None,
            [written.val, dom],
            false,
            refuse,
        )?;
        if stays {
            return Ok(Some(written));
        }
        let (bound, x) = self.bind(cx, Called::Hint(Name(0)), dom);
        let held = self.define(bound, Called::Hint(Name(0)), written.val, x);
        let [inside, further] = [bound, held].map(|to| self.weaken(written.tm, cx, to));
        let (dom, x) = (self.quote(cx, dom), self.m.out().var(0));
        let held = self.m.out().let_in(Name(0), inside, x, further);
        let question = self.m.out().pi(Name(0), dom, held);
        self.owe_type(cx, question, at);
        Ok(None)
    }

    fn lam_into_cube(&mut self, cx: Cx, mut l: Lam, (n, ty): (u32, Val), goal: Goal) -> Res<Out> {
        let (whole, mut names) = (self.tree.at(l.e), Vec::new());
        while names.len() < n as usize {
            let Some(&binder) = self.tree[l.binders].first() else {
                if let Text::Lam(binders, body) = self.tree[l.body] {
                    self.mark_read(l.body);
                    l = Lam {
                        e: l.body,
                        binders,
                        body,
                        ..l
                    };
                    continue;
                }
                return Err(ExpectedFunctionType::LambdaBindsTooFewDimensions {
                    binds: names.len() as u32,
                    arity: n,
                    expected: self.show(cx, goal.ty),
                }
                .at(whole));
            };
            let (x, group) = match binder {
                LamBinder::Var(x) => (x, 1),
                LamBinder::Typed(xs, a) if matches!(self.tree[a], Text::I) => {
                    self.mark_read(a);
                    (self.tree[xs][l.var], xs.len())
                }
                LamBinder::Typed(_, a) => {
                    let at = self.tree.at(a);
                    return Err(TypeMismatch::DimensionBinderAnnotatedOtherwise.at(at));
                }
                LamBinder::Implicit(label, _) => {
                    let written = Thing::Label(label.label.name, label.instance);
                    let it = TypeMismatch::ImplicitBinderAtAnExtensionType { written };
                    return Err(it.at(label.label.at));
                }
                LamBinder::Pattern(..) => {
                    return Err(TypeMismatch::PatternAtAnExtensionType.at(self.tree.at(l.e)));
                }
            };
            names.push(Called::Var(x));
            l = l.next(group);
        }
        let what = (Meets::LambdasBody, self.tree.at(l.body), u32::MAX);
        self.of_cube(
            cx,
            Goal { ty, ..goal },
            &names,
            what,
            &mut |el, cx, goal| el.lam(cx, l, goal),
        )
    }

    /// A λ whose binders all have types, and its type (s4 §4.4).
    pub fn synth_lam(
        &mut self,
        cx: Cx,
        e: TmId,
        binders: List<LamBinder>,
        body: TmId,
    ) -> Res<(Out, Val)> {
        let (tree, of) = (self.tree, CheckedOnly::Lambda);
        let no_type = || Err(CannotInfer::NoTypeIsKnownHere { of }.at(tree.at(e)));
        let (mut inner, mut doms, mut all, mut body) =
            (cx, Vec::new(), tree[binders].to_vec(), body);
        while let Text::Lam(more, further) = tree[body] {
            self.mark_read(body);
            all.extend(&tree[more]);
            body = further;
        }
        for binder in all {
            let (LamBinder::Typed(xs, a), mut known) = (binder, None) else {
                return no_type();
            };
            for &x in &self.tree[xs] {
                let (dom, sort) = self.type_of_group(inner, a, &mut known)?;
                if sort.binder().is_some() {
                    return no_type();
                }
                doms.push((self.binder_name(Called::Var(x)), dom.tm));
                inner = self.bind(inner, Called::Var(x), dom.val).0;
            }
        }
        let (t, cod) = self.synth(inner, body, false)?;
        if self.binder_sort(cod).is_some() {
            return no_type();
        }
        let cod = self.quote(inner, cod);
        let ty = (doms.iter().rev()).fold(cod, |b, &(x, a)| self.m.out().pi(x, a, b));
        let tm = (doms.iter().rev()).fold(t.tm, |t, &(x, _)| self.m.out().lam(x, Binder::Term, t));
        Ok((
            Out::term(self.mk(antt_values::Node::The(ty, tm))),
            self.eval(cx, ty),
        ))
    }

    /// A `let` against a type (s4 §4.2).
    pub fn check_let(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let then = |body| {
            Then::Check(
                body,
                Goal {
                    want: false,
                    ..goal
                },
            )
        };
        Ok(self.let_in(cx, e, then)?.0)
    }

    pub fn synth_let(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
        let outer = std::mem::replace(&mut self.now.in_a_let, true);
        let found = self.let_in(cx, e, |body| Then::Synth(body, want));
        self.now.in_a_let = outer;
        found
    }

    pub fn type_let(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        let began = self.now.began;
        self.now.began.get_or_insert(0);
        let outer = std::mem::replace(&mut self.now.inside, true);
        let found = self.let_in(cx, e, Then::Type);
        (self.now.began, self.now.inside) = (began, outer);
        let (out, sort) = found?;
        match self.m.view(sort) {
            View::Type(l) => Ok((out, Sort::Kan(l))),
            _ => Ok((out, Sort::Pre)),
        }
    }

    fn let_in(&mut self, cx: Cx, e: TmId, then: impl FnOnce(TmId) -> Then) -> Res<(Out, Val)> {
        let Text::Let { pat, ty, val, body } = self.tree[e] else {
            unreachable!()
        };
        let refuse = |binds, annotated, at| {
            Err(ExpectedType::LetBindsABinderSort { binds, annotated }.at(at))
        };
        let value = match self.ambient(cx).in_a_value {
            true => cx,
            false => self.with_ambient(cx, |it| it.in_a_value = true),
        };
        let (mut first, mark) = (None, self.mark());
        let (a, v) = match ty {
            Some(ty) => {
                let (a, sort) = self.type_of_a_value(cx, ty, true)?;
                if let Some(binds) = sort.binder() {
                    return refuse(binds, true, self.tree.at(ty));
                }
                let value = self.for_a_value(value, a.val);
                let v = self.check(value, val, Goal::wanted(a.val));
                let past = |no| match self.past_a_no(cx, a.val, &no) {
                    Some(hole) => Ok((hole, first = Some(no)).0),
                    None => Err(no),
                };
                (a, v.or_else(past)?)
            }
            None => {
                let (v, ty) = self.synth(value, val, true)?;
                if let Some(binds) = self.binder_sort(ty) {
                    return refuse(binds, false, self.tree.at(val));
                }
                (
                    Out {
                        tm: self.quote_or_name(cx, ty, Val::NONE, self.tree.at(e)),
                        val: ty,
                    },
                    v,
                )
            }
        };
        self.part_ends(mark, false)?;
        self.determined_if_it_lists_arguments(e, mark)?;
        let called = match self.tree[pat] {
            Pat::Var(x) => Called::Var(x),
            _ => Called::Hint(Name(0)),
        };
        let (name, inner) = (
            self.binder_name(called),
            self.define(cx, called, a.val, v.val),
        );
        self.note_written_let(inner, antt_values::At { tm: v.tm, cx: cx.k });
        self.as_written(inner, ty.map(|_| a.tm), v.tm);
        let read = match self.tree[pat] {
            Pat::Var(_) | Pat::Blank => self.go_on_with(inner, then(body)),
            _ => {
                let whole = Out {
                    tm: self.m.out().var(0),
                    val: v.val,
                };
                let part = Part {
                    pat,
                    whole,
                    cx: inner,
                    ty: a.val,
                };
                self.take_apart(inner, vec![part], (self.tree.at(e), false), then(body))
            }
        };
        if let Some(first) = first {
            let later = read
                .err()
                .filter(|no| no.open.is_none() && !no.is_declined());
            return Err(first.and_also(later));
        }
        let (out, found) = read?;
        let tm = self.m.out().let_in(name, a.tm, v.tm, out.tm);
        Ok((Out { tm, ..out }, found))
    }

    /// The term, and its type; of a type, its universe, or `STAR` for a pretype.
    fn go_on_with(&mut self, cx: Cx, then: Then) -> Res<(Out, Val)> {
        Ok(match then {
            Then::Lam(l, goal) => (self.lam(cx, l, goal)?, goal.ty),
            Then::Check(e, goal) => (self.check(cx, e, goal)?, goal.ty),
            Then::Synth(e, want) => self.synth(cx, e, want)?,
            Then::Type(e) => match self.type_or_pretype(cx, e)? {
                (out, Sort::Kan(l)) => (out, self.m.universe_at(l)),
                (out, _) => (out, Val::STAR),
            },
        })
    }

    fn first_name(&self, mut p: PatId) -> Place {
        loop {
            p = match self.tree[p] {
                Pat::Var(x) => return self.tree[x].at,
                Pat::Tuple(parts) => self.tree[parts][0],
                Pat::Record { parts, .. } if !parts.is_empty() => self.tree[parts][0].1,
                _ => return self.tree.pat_at(p),
            }
        }
    }

    /// Binds the names of the patterns, the last of the list first, each as a `let` of its projection (s4 §4.4, §4.6).
    /// `spoke`: the pattern has had a last word, so what is left of it is heard first.
    fn take_apart(
        &mut self,
        cx: Cx,
        mut todo: Vec<Part>,
        (at, spoke): (Place, bool),
        then: Then,
    ) -> Res<(Out, Val)> {
        self.m.deeper();
        let Some(part) = todo.pop() else {
            return self.go_on_with(cx, then);
        };
        let tm = self.weaken(part.whole.tm, part.cx, cx);
        let called = match self.tree[part.pat] {
            Pat::Var(x) => Called::Var(x),
            Pat::Blank => {
                let blank = antt_tree::made::Hovered::Token(self.tree.pat_at(part.pat));
                self.hover_name(cx, blank, part.ty);
                Called::Hint(Name(0))
            }
            pat => {
                let (whole, ty) = self.unwrapped(cx, at, Out { tm, ..part.whole }, part.ty)?;
                let head = self.m.former(ty);
                if self.m.blocker(head).is_some() {
                    todo.push(part);
                    return self.pattern_waits(cx, todo, head, (at, spoke), then);
                }
                let parts = self.parts_of(cx, pat, whole, ty, at)?;
                todo.extend(parts.into_iter().rev());
                return self.take_apart(cx, todo, (at, spoke), then);
            }
        };
        if let Called::Var(x) = called {
            self.a_pattern_binds(x, part.ty, [false; 2]);
        }
        let name = self.binder_name(called);
        let a = self.quote_or_name(cx, part.ty, Val::NONE, at);
        let inner = self.define(cx, called, part.ty, part.whole.val);
        self.as_written(inner, None, tm);
        let (out, found) = self.take_apart(inner, todo, (at, spoke), then)?;
        let tm = self.m.out().let_in(name, a, tm, out.tm);
        Ok((Out { tm, ..out }, found))
    }

    fn pattern_waits(
        &mut self,
        cx: Cx,
        todo: Vec<Part>,
        head: Val,
        (at, spoke): (Place, bool),
        then: Then,
    ) -> Res<(Out, Val)> {
        let tuple = match self.tree[todo[todo.len() - 1].pat] {
            Pat::Tuple(parts) => Some(parts.len() as u32),
            _ => None,
        };
        // (an entry of a tactic's list says nothing of its type: its refusal need not end the declaration)
        let refines = tuple.filter(|_| !self.in_an_entry(cx));
        // (no blank could stand for what is synthesized, if that is a pretype)
        if let (Some(n), Then::Synth(..), 0) = (refines, then, self.now.around)
            && let site = Site::new(cx, at, Late::Types)
            && self.asked_at(site, |el| refine_to_product(el, head, n, at))?
        {
            self.settle()?;
            return self.take_apart(cx, todo, (at, true), then);
        }
        if let (None, Then::Synth(..), Some(undetermined)) = (tuple, then, self.stuck_on(head))
            && !self.now.can_wait_for(undetermined.0)
        {
            return Err(CannotInfer::PatternOfARecordAtAnOpenType { undetermined }.at(at));
        }
        let ty = match then {
            Then::Lam(_, goal) | Then::Check(_, goal) => goal.ty,
            Then::Synth(..) => {
                let on = self.m.blocker(head);
                self.type_that_waits(cx, at, on)
            }
            Then::Type(_) => {
                let l = self.level_blank(at, LevelOrigin::Written);
                self.m.universe_at(l)
            }
        };
        let speaks = if refines.is_some() || spoke {
            Speaks::OfItsType
        } else {
            Speaks::Refuses
        };
        let go_on = move |el: &mut El, when| {
            if let Some(undetermined) = el.stuck_on(head) {
                return Err(match tuple {
                    Some(_) => CannotInfer::TuplePatternAtAnOpenType { undetermined },
                    None => CannotInfer::PatternOfARecordAtAnOpenType { undetermined },
                }
                .at(at));
            }
            let (out, found) = el.take_apart(cx, todo, (at, spoke || when == When::Last), then)?;
            el.same_types(cx, at, [found, ty], false, of_a_term)
                .map(|()| out)
        };
        let out = self.wait(cx, ty, at, Until::Head(head), speaks, move |el, when| {
            let head = el.m.former(head);
            match refines {
                // (with nothing to say, it waits as any check does)
                Some(n) if when == When::Last && !refine_to_product(el, head, n, at)? => {
                    el.wait(cx, ty, at, Until::Head(head), Speaks::Refuses, go_on)
                }
                _ => go_on(el, when),
            }
        })?;
        Ok((out, ty))
    }

    /// The term `t` under these names and types, the outermost first.
    pub fn lams(&mut self, binders: &[(Name, Val)], t: Tm) -> Tm {
        (binders.iter().rev()).fold(t, |t, &(x, a)| self.m.out().lam(x, binder_at(a), t))
    }
}

pub fn implicit_thing(it: Implicit) -> Thing {
    match it.instance {
        true => Thing::Instance(told::sym(it.name)),
        false => Thing::Implicit(told::sym(it.name)),
    }
}
