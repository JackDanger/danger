// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code: a text under binders is read as its *skeleton*, the text with a variable for each largest part that names none of its
//! binders, and these parts are read as terms.

use super::Search;
use super::terms::{Code, Head, N};
use super::trail::kept;
use antt_values::{Binder, DIM, DataId, Kind, Lenv, Levels, Map, Node, Scope, Set, Tm, Val};
use std::rc::Rc;

/// The nodes of a text past which it is not taken apart.
const VERY_LONG: u64 = 1_000;

/// A closure's text, taken apart.
pub struct Plan {
    /// its free variables, in their order, stand for the parts
    pub skeleton: Tm,
    /// as terms of the closure's environment
    pub parts: Vec<Part>,
}

#[derive(Clone, Copy)]
pub struct Part {
    pub text: Tm,
    /// a variable or a field of one, a literal, a constant: it takes no computing
    pub plain: bool,
    /// it stands in a type on which the rest may depend
    pub leaned_on: bool,
}

#[derive(Default)]
pub struct Codes {
    plans: Map<(Tm, Lenv, bool), Rc<Plan>>,
    /// for each skeleton, the first plan that gave it
    pub first: Map<Tm, Rc<Plan>>,
    levelless: Map<Tm, Tm>,
    silent: Set<(Tm, Tm, bool)>,
}

/// How far parts are taken out.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Mode {
    /// calls, literals and constants too, and not only variables and their fields
    all: bool,
    leaned_on: bool,
}

/// A part of the text of a closure, and its value.
struct Use {
    at: Scope,
    part: Tm,
    v: Val,
}

struct Walk {
    lv: Lenv,
    /// Each place has a part of its own, so that the skeleton does not depend on whether two parts are written alike. Not so in a
    /// long text, nor as a rule in cases.
    each: bool,
    parts: Vec<Part>,
    place: Map<Tm, u32>,
    done: Map<(Tm, u32, Mode), Tm>,
}

impl Search<'_, '_, '_> {
    /// Two codes that were read have different skeletons, and would have one under `Means::parts`.
    pub fn codes_may_meet(&mut self) -> bool {
        let outer = std::mem::replace(&mut self.how.means.parts, true);
        let mut met = Map::default();
        let found = (0..self.terms.len() as u32).map(N).any(|n| {
            let (Head::Code(code, now), closure) = (self.head(n), self.node(n).val) else {
                return false;
            };
            self.tc.m.is_closure(closure) && {
                let then = self.code_plan(code, closure).skeleton;
                let [now, then] = [now, then].map(|t| self.levelless(t));
                *met.entry(then).or_insert(now) != now
            }
        });
        self.how.means.parts = outer;
        found
    }

    pub(super) fn code_plan(&mut self, code: Code, closure: Val) -> Rc<Plan> {
        let (text, lv) = (self.tc.m.text_in(closure), self.tc.m.scope_of(closure).lv);
        if let Some(known) = (self.terms.codes.plans).get(&(text, lv, self.how.means.parts)) {
            return known.clone();
        }
        if let Some(plan) = self.its_own_skeleton(code, text, lv) {
            return self.keeps((text, lv), plan);
        }
        let (written, text) = (text, self.tc.m.as_computed(text));
        let (parts, place, done) = Default::default();
        let short = self.tc.m.terms.weight(text) < u8::MAX;
        let each = short && (code != Code::Cases || self.how.means.parts);
        let w = &mut Walk {
            lv,
            each,
            parts,
            place,
            done,
        };
        let all = self.how.means.parts || short;
        let mode = Mode {
            all,
            leaned_on: false,
        };
        let skeleton = match (code, self.tc.m.node(text)) {
            (Code::Cases, Node::App(..)) => self.cases(w, text, 0, mode, true),
            (Code::Pi, Node::Pi(a, b)) => {
                let leaned_on = self.tc.m.terms.mentions(b, 0, 1);
                let a = self.part(w, a, 0, Mode { leaned_on, ..mode });
                let b = self.a_type_in(w, b, 1, mode);
                self.tc.mk(Node::Pi(a, b))
            }
            (Code::RecTy, Node::RecTy(labels, fields)) => {
                let named = self.tc.m.named_later(fields);
                let each =
                    |((&t, k), leaned_on)| self.a_type_in(w, t, k, Mode { leaned_on, ..mode });
                let fields = Vec::from_iter(fields.iter().zip(0..).zip(named).map(each));
                self.tc.mk(Node::RecTy(labels, &fields))
            }
            _ => self.over_skeletons(w, text, 0, mode),
        };
        let skeleton = self.at_levels(skeleton, lv.levels());
        let skeleton = self.tc.unnamed(skeleton);
        let parts = std::mem::take(&mut w.parts);
        self.keeps((written, lv), Plan { skeleton, parts })
    }

    fn keeps(&mut self, (text, lv): (Tm, Lenv), plan: Plan) -> Rc<Plan> {
        let (plan, codes) = (Rc::new(plan), &mut self.terms.codes);
        (codes.first.entry(plan.skeleton)).or_insert_with(|| plan.clone());
        (codes.plans).insert((text, lv, self.how.means.parts), plan.clone());
        plan
    }

    /// A very long text is its own skeleton, over its variables.
    fn its_own_skeleton(&mut self, code: Code, text: Tm, lv: Lenv) -> Option<Plan> {
        let terms = self.tc.m.terms;
        let takes = matches!(code, Code::Lam | Code::Cases) && terms.weight(text) == u8::MAX;
        let size = takes.then(|| terms.sizes(text, VERY_LONG))?;
        self.toil(size.0);
        size.1.is_none().then_some(())?;
        let types = match (code, terms.node(text)) {
            (Code::Cases, Node::App(e, args)) if let Node::Elim(d, ..) = terms.node(e) => {
                &args[..self.tc.m.data(d).params.len() + self.tc.m.data(d).sorts.len()]
            }
            _ => &[],
        };
        let free = Vec::from_iter(self.tc.m.free(text, false));
        let part = |x| Part {
            text: self.tc.m.out().var(x),
            plain: true,
            leaned_on: types.iter().any(|&t| terms.mentions(t, x, x + 1)),
        };
        let parts = free.into_iter().map(part).collect();
        let skeleton = self.at_levels(text, lv.levels());
        Some(Plan { skeleton, parts })
    }

    fn a_type_in(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
        match self.tc.m.names_inner(t, under as usize) {
            true => self.skeleton(w, t, under, mode),
            false => self.part(w, t, under, mode),
        }
    }

    /// The variable that stands for `t`, which names none of the innermost `under` binders.
    fn part(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
        let text = match under > 0 && self.tc.m.terms.loose(t) > 0 {
            true => self.tc.m.substitute(t, &|m, x| m.out().var(x - under)),
            false => t,
        };
        let plain = self.is_a_path(t) || self.tc.m.terms.children(t).is_empty();
        if w.each {
            w.place.remove(&text);
        }
        let k = *w.place.entry(text).or_insert_with(|| {
            w.parts.push(Part {
                text,
                plain,
                leaned_on: false,
            });
            w.parts.len() as u32 - 1
        });
        w.parts[k as usize].leaned_on |= mode.leaned_on;
        self.tc.m.out().var(under + k)
    }

    /// The type that the text of a closure, which is of type `of`, gives to its part `v` by the way it uses it.
    pub(super) fn type_by_use(
        &mut self,
        (closure, of): (Val, Val),
        part: Tm,
        v: Val,
    ) -> Option<Val> {
        let (at, text) = (self.tc.m.scope_of(closure), self.tc.m.text_in(closure));
        (self.tc.m.terms.loose(part) > 0).then_some(())?;
        // (where a text has once told nothing, it is not gone through again)
        (self
            .terms
            .codes
            .silent
            .insert((text, part, of == Val::NONE)))
        .then_some(())?;
        let ty = self.used_in(&Use { at, part, v }, &mut Vec::new(), text, of)?;
        self.terms
            .codes
            .silent
            .remove(&(text, part, of == Val::NONE));
        self.names_no_more_than(ty, closure).then_some(ty)
    }

    /// `t` stands under the variables `bound`, and is of type `of` if that is told.
    fn used_in(&mut self, it: &Use, bound: &mut Vec<Val>, t: Tm, of: Val) -> Option<Val> {
        self.descend();
        let (terms, under) = (self.tc.m.terms, bound.len());
        let here = self.tc.m.shift(it.part, under as u32);
        let least = terms.least(it.part).saturating_add(under as u32);
        if t == here {
            return of.some();
        }
        (least == u32::MAX || terms.mentions(t, least, least + 1)).then_some(())?;
        let (f, args) = terms.applied(t);
        let value = |s: &mut Self, bound: &[Val], x| s.tc.m.later_with(it.at, bound, x);
        if f == here {
            let args = Vec::from_iter(args.iter().map(|&x| value(self, bound, x)));
            return self.type_taking(it.v, &args, of);
        }
        let mut ty = match terms.node(t) {
            Node::App(..) => {
                let f = value(self, bound, f);
                self.type_of_function(f)
            }
            _ => self.force(of),
        };
        let kids = match terms.node(t) {
            Node::App(..) => Vec::from_iter([f].iter().chain(&*args).map(|&x| (x, 0))),
            _ => terms.kids(t).collect(),
        };
        let (mut earlier, mut found) = (Vec::new(), None);
        for (k, &(c, more)) in kids.iter().enumerate() {
            let its = match terms.node(t) {
                Node::App(..) if k > 0 => self.tc.term_pi(ty).map_or(Val::NONE, |(dom, pi)| {
                    let x = value(self, bound, c);
                    ty = self.tc.m.pi_cod(pi, x);
                    dom
                }),
                Node::Lam(Binder::Term, _) => {
                    let (dom, pi) = self.tc.term_pi(ty)?;
                    bound.push(self.tc.rigid(dom).1);
                    self.tc.m.pi_cod(pi, bound[under])
                }
                Node::Con(..) | Node::Rec(..) => self.type_of_entry(ty, t, k, &earlier),
                Node::The(..) | Node::Let(..) if k == 1 => earlier[0],
                Node::Let(..) if k == 2 => {
                    bound.push(earlier[1]);
                    of
                }
                Node::App(..) | Node::Pi(..) | Node::RecTy(..) | Node::The(..) | Node::Let(..) => {
                    Val::NONE
                }
                Node::Proj(..) => Val::NONE,
                _ if more == 0 => Val::NONE,
                _ => break,
            };
            found = self.used_in(it, bound, c, its);
            if found.is_some() {
                break;
            }
            earlier.push(value(self, bound, c));
            if let Node::Pi(..) | Node::RecTy(..) = terms.node(t) {
                bound.push(self.tc.rigid(earlier[k]).1);
            }
        }
        bound.truncate(under);
        found
    }

    pub(super) fn type_of_function(&mut self, f: Val) -> Val {
        let f = self.tc.m.open(f);
        let f = match self.tc.m.kind_of(f) {
            Some(Kind::Cases) => self.tc.m.elim_part(f, None),
            Some(Kind::ElimPart | Kind::DataPart | Kind::RecordPart | Kind::PathConPart) => f,
            _ => return self.tc.own_type(f).unwrap_or(Val::NONE),
        };
        let (ty, args) = self.tc.m.function(f);
        self.tc.m.along(ty, args, false)
    }

    /// The type of a function that takes these arguments, if they tell theirs, to a value of type `end`, or to one that tells it.
    fn type_taking(&mut self, f: Val, args: &[Val], end: Val) -> Option<Val> {
        let (mut cx, mut doms, mut at) = (self.cx, Vec::new(), f);
        for &x in args {
            let dom = self.type_in(self.cx, x)?;
            doms.push(dom);
            let x;
            (cx, x) = self.tc.m.assume_so(cx, dom, false);
            at = self.tc.m.app(at, x);
        }
        let end = end.some().or_else(|| self.type_in(cx, at))?;
        let n = doms.len() as u32;
        // Domain k is variable k, under k binders; the end is variable n, under all.
        let first = self.tc.m.out().var(2 * n);
        let ty = (0..n).rev().fold(first, |cod, k| {
            let dom = self.tc.m.out().var(2 * k);
            self.tc.mk(Node::Pi(dom, cod))
        });
        doms.push(end);
        doms.reverse();
        Some(self.tc.m.eval_with(Scope::empty(self.cx.env.lv), &doms, ty))
    }

    /// `f` is the name of a definition.
    fn is_native(&mut self, lv: Lenv, f: Tm) -> bool {
        use antt_values::View::{Call, Rigid};
        let it = self.tc.m.closed(lv, f);
        matches!(self.view(it), Rigid(..) | Call(..)) && self.tc.m.is_operation(it)
    }

    /// A variable, or a field of one.
    fn is_a_path(&self, mut t: Tm) -> bool {
        while let Node::Proj(r, _) = self.tc.m.node(t) {
            t = r;
        }
        self.tc.m.terms.var(t).is_some()
    }

    fn is_a_constant(&self, t: Tm) -> bool {
        match self.tc.m.node(t) {
            Node::Nat(_) | Node::Big(_) | Node::Char(_) | Node::Str(_) => true,
            Node::Con(c, []) => !self.typed(c),
            _ => false,
        }
    }

    /// It tells its type, or is a type.
    fn stands_alone(&self, t: Tm) -> bool {
        use Node::*;
        match self.tc.m.node(t) {
            Con(c, _) => !self.typed(c),
            Var(_) | Def(..) | Proj(..) | Data(..) | Record(..) | Type(_) => true,
            App(..) if self.tc.m.terms.cases(t).is_some() => false,
            App(..) | Pi(..) | RecTy(..) | Ext(..) | ExtApp(..) | The(..) => true,
            _ => self.is_a_constant(t),
        }
    }

    /// A function that does not compute at any arguments: a sealed definition, an axiom, a variable or its field.
    fn text_is_shut(&mut self, w: &Walk, f: Tm) -> bool {
        match self.tc.m.terms.def(f) {
            Some((d, _)) => {
                let (native, m) = (self.is_native(w.lv, f), &mut *self.tc.m);
                let sealed = m.is_sealed(d) && !m.unfolds(d, w.lv.held());
                !native && (sealed || m.is_an_axiom(d))
            }
            None => self.is_a_path(f),
        }
    }

    fn skeleton(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
        self.probe();
        let terms = self.tc.m.terms;
        let (loose, free) = (terms.loose(t), !self.tc.m.names_inner(t, under as usize));
        let light = || loose > 0 || terms.weight(t) <= 8;
        if free && (self.is_a_path(t) || mode.all && light() && self.stands_alone(t)) {
            return self.part(w, t, under, mode);
        }
        if loose <= under && (!mode.all || free) {
            return t;
        }
        if let Some(&known) = w.done.get(&(t, under, mode)).filter(|_| !w.each) {
            return known;
        }
        let new = self.over_skeletons(w, t, under, mode);
        w.done.insert((t, under, mode), new);
        new
    }

    /// The node over the skeletons of its children.
    fn over_skeletons(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode) -> Tm {
        self.descend();
        let terms = self.tc.m.terms;
        if terms.cases(t).is_some() {
            return self.cases(w, t, under, mode, false);
        }
        if let Node::App(..) = terms.node(t) {
            let (f, args) = terms.applied(t);
            let mut free = 0;
            let f = if mode.all && !terms.mentions(f, 0, under) && self.text_is_shut(w, f) {
                free = (args.iter())
                    .take_while(|&&x| !terms.mentions(x, 0, under))
                    .count();
                let front = self.tc.app(f, &args[..free]);
                self.part(w, front, under, mode)
            } else if terms.loose(f) == 0 {
                f
            } else {
                self.skeleton(w, f, under, mode)
            };
            let each = |&x| self.skeleton(w, x, under, mode);
            let args = Vec::from_iter(args[free..].iter().map(each));
            return self.tc.app(f, &args);
        }
        // What stands in a form of the cube may have to agree on a face.
        let cube =
            terms.flags(t) & DIM != 0 && !matches!(terms.node(t), Node::Lam(Binder::Term, _));
        let mode = match terms.node(t) {
            Node::Pi(..) | Node::RecTy(..) | Node::Ext(..) | Node::Con(..) | Node::Rec(..) => mode,
            _ => Mode {
                all: mode.all && !cube,
                ..mode
            },
        };
        let each = |(c, more)| self.skeleton(w, c, under + more, mode);
        let kids = Vec::from_iter(terms.kids(t).map(each));
        self.tc.m.out().remake(t, &kids)
    }

    /// An eliminator at its parameters, motives and methods. `top`: it is the code itself.
    fn cases(&mut self, w: &mut Walk, t: Tm, under: u32, mode: Mode, top: bool) -> Tm {
        let Node::App(e, args) = self.tc.m.node(t) else {
            unreachable!("cases")
        };
        let Node::Elim(d, ..) = self.tc.m.node(e) else {
            unreachable!("cases")
        };
        let data = self.tc.m.data(d);
        let (params, all) = (data.params.len(), self.how.means.parts && mode.all);
        let types = params + data.sorts.len();
        let each = |(k, &x): (usize, &Tm)| {
            let (lams, body) = self.tc.m.terms.lams(x);
            if top && k < params {
                self.a_type_in(
                    w,
                    x,
                    under,
                    Mode {
                        all,
                        leaned_on: true,
                    },
                )
            } else if top && k >= types && self.is_a_constant(body) {
                let it = self.part(w, body, lams, mode);
                self.tc.m.out().lams(lams, it)
            } else {
                let leaned_on = mode.leaned_on || top && k < types;
                self.skeleton(w, x, under, Mode { all, leaned_on })
            }
        };
        let args = Vec::from_iter(args.iter().enumerate().map(each));
        self.tc.app(e, &args)
    }

    /// The same cases under the eliminator of this sort.
    pub(super) fn at_sort(&mut self, head: Head, sort: u32) -> Head {
        let Head::Code(code, t) = head else {
            return head;
        };
        let Node::App(e, args) = self.tc.m.node(t) else {
            return head;
        };
        match self.tc.m.node(e) {
            Node::Elim(d, written, ls, ..) if written != sort => {
                let e = self.tc.m.elim_node(d, sort, ls);
                let (other, codes) = (self.tc.app(e, args), &mut self.terms.codes);
                let plan = codes.first[&t].clone();
                codes.first.entry(other).or_insert(plan);
                Head::Code(code, other)
            }
            _ => head,
        }
    }

    fn at_levels(&mut self, t: Tm, levels: Levels) -> Tm {
        let all = (0..).zip(self.tc.m.terms.levels(levels).iter().copied());
        self.tc.with_levels(t, &Vec::from_iter(all))
    }

    /// The text with 0 for each level, as a key.
    pub(super) fn levelless(&mut self, t: Tm) -> Tm {
        kept!(self.terms.codes.levelless, t, {
            let zero = self.tc.m.level_nat(0);
            self.tc.m.rewrite(t, &mut |m, t, _| match m.node(t) {
                Node::Type(_) => Some(m.out().mk(Node::Type(zero))),
                _ => {
                    let n = m.terms.levels(m.terms.levels_at(t)?).len();
                    let ls = m.levels(&vec![zero; n]);
                    Some(m.at_levels(t, ls))
                }
            })
        })
    }

    /// Cases that are short of their subject, as the λ that waits for it.
    pub(super) fn as_a_lambda(&mut self, v: Val) -> Option<Val> {
        let m = &mut *self.tc.m;
        let (at, cases, given) = match m.kind_of(v)? {
            Kind::Cases if !m.terms.rooted(m.text_in(v)) => (m.scope_of(v), m.text_in(v), 0),
            Kind::ElimPart => {
                let (ls, args, sort) = (m.levels_at(v), m.parts(v).from(2), m.part(v, 1).as_nat()?);
                let e = m.elim_node(DataId(m.aux(v)), sort as u32, ls);
                let Node::Elim(.., shared, _) = m.node(e) else {
                    return None;
                };
                let given = (args.len() as u32).checked_sub(shared)?;
                let vars = Vec::from_iter((given..given + shared).rev().map(|x| m.out().var(x)));
                let at = m.push_all(Scope::empty(self.cx.env.lv), args.iter());
                (at, m.out().app(e, &vars), given)
            }
            _ => return None,
        };
        let more = m.terms.cases(cases)?.1 as u32 + 1 - given;
        let cases = m.shift(cases, more);
        let rest = Vec::from_iter((0..given + more).rev().map(|x| m.out().var(x)));
        let body = m.out().app(cases, &rest);
        let whole = m.out().lams(more, body);
        Some(m.eval_in(at, whole))
    }

    /// η: `f` for `λ x̄. f x̄`, where `f` names none of these binders and is headed by a variable, its field or a definition that is no
    /// native operation.
    pub(super) fn shorter(&mut self, closure: Val) -> Option<Val> {
        let terms = self.tc.m.terms;
        let (mut n, mut body) = (0, self.tc.m.text_in(closure));
        while let Node::Lam(Binder::Term, inner) = terms.node(body) {
            (n, body) = (n + 1, inner);
        }
        let (f, args) = terms.applied(body);
        let front = args.len().checked_sub(n)?;
        let ends = (args[front..].iter().rev().zip(0..)).all(|(&x, k)| terms.var(x) == Some(k));
        let free = |t| !terms.mentions(t, 0, n as u32);
        let head = match terms.def(f) {
            Some(_) => !self.is_native(self.tc.m.scope_of(closure).lv, f),
            None => self.is_a_path(f),
        };
        (head && ends && free(f) && args[..front].iter().all(|&x| free(x))).then_some(())?;
        let (f, at) = (self.tc.app(f, &args[..front]), self.tc.m.scope_of(closure));
        Some(self.tc.m.eval_with(at, &vec![Val::STAR; n], f))
    }
}
