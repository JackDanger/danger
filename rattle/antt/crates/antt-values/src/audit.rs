// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The audit build: what is read back is evaluated again and must be the value that it was read from.
//! An open blank is a rigid head, equal to itself at places that agree. What breaks or is dear to compare is passed over.

use crate::cube::FIELDS;
use crate::hash::Map;
use crate::machine::Machine;
use crate::read::{Ren, Way, Why};
use crate::scope::Scope;
use crate::term::{Binder, BlankId, Node, Tm, tag};
use crate::value::*;
use crate::view::{Stopped, View};

const WORK: u64 = 1 << 24;

#[derive(Default)]
pub struct Audit {
    pub(crate) busy: bool,
    /// the hold is under way
    pub(crate) holds: bool,
    /// the machine is not to be used again
    pub(crate) spoiled: bool,
    /// the first that was not held
    pub(crate) apart: Option<crate::hold::Held>,
    /// the words of the first panic in the hold
    pub(crate) broke_the_hold: Option<String>,
    /// a term is being finished
    pub(crate) finishing: bool,
    /// two variables of one level have different types, or a dimension and a term have changed places
    captured: bool,
    /// a value is compared with itself, part by part
    alone: bool,
    /// calls were opened, so that one may have come to another of the same name
    opened: bool,
    /// the task declares a data type, with which nothing computes yet
    pub(crate) declares_data: bool,
    /// what is read is shown to a reader, in the names of the text
    shows: bool,
    /// of texts in their environments
    texts: Map<[(Scope, Tm); 2], bool>,
    failed: Option<String>,
}

impl Audit {
    /// A failure on a machine aside is the task's.
    pub(crate) fn takes_from(&mut self, aside: &mut Audit) {
        self.failed = self.failed.take().or(aside.failed.take());
    }
}

impl<'h> Machine<'h> {
    /// `t` was read from `v`. They are compared if the renaming's environment has a value for each variable of `t`.
    pub(crate) fn audit_reading(&mut self, site: &str, r: &Ren, t: Tm, [v, ty]: [Val; 2]) {
        let at = Scope {
            list: r.env,
            lv: r.home.env.lv,
        };
        let given = |m: &mut Self, l: u32, to: u32| {
            to < r.dst && {
                let x = m.at_level(at, to);
                let x = m.open(x);
                matches!(m.view(x), View::Var(k) | View::Dim(k) | View::CofVar(k) if k == l)
            }
        };
        if cfg!(antt_audit_read_back)
            && r.way != Way::Scan
            && self.count(r.env) == r.dst
            && r.extra
                .sorted()
                .into_iter()
                .all(|(l, to)| given(self, l, to))
        {
            self.audit.opened = r.opens;
            self.audit(site, r.src, ty, |m| [m.later_in(at, t), v], &[t]);
            self.audit.opened = false;
        }
    }

    pub fn fail_the_audit(&mut self, what: &str, shown: &[Tm]) {
        let terms = Vec::from_iter(shown.iter().map(|&t| self.show(t, 700))).join("  |  ");
        (self.audit.failed).get_or_insert(format!("audit: {what}: {terms}"));
    }

    /// At the end of a task, where nothing catches it.
    pub(crate) fn tell_the_audit(&mut self) {
        if let Some(failed) = self.audit.failed.take() {
            panic!("{failed}")
        }
    }

    /// What `work` reads back is not held to its values.
    pub fn unaudited<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let busy = std::mem::replace(&mut self.audit.busy, true);
        let done = work(self);
        self.audit.busy = busy;
        done
    }

    /// While this is on, what is read back is not held to its values.
    pub fn reads_to_show(&mut self, shows: bool) {
        self.audit.shows = shows;
    }

    /// The value is one of the blank's own context.
    pub(crate) fn audit_scope(&mut self, id: BlankId, v: Val) {
        if cfg!(antt_audit_read_back) && !self.audit.busy {
            let (cx, ty, stamp) = (self.row(id).cx, self.row(id).ty, self.stamp());
            let (occurs, bars) = (Some(id), Some(Vec::new()));
            let r = Ren {
                occurs,
                bars,
                stamp,
                opens: true,
                opens_all: true,
                ..Ren::own(cx)
            };
            let there = |m: &mut Self| {
                *m.openings() = u32::MAX;
                let read = m.read_at(&r, v, ty, cx.depth);
                m.guards_met();
                match read {
                    Ok(t) => [m.eval_in(cx.env, t), v],
                    Err(stop) => [Val::nat((stop.why == Why::Scope).into()), Val::nat(0)],
                }
            };
            let openings = *self.openings();
            self.audit_opened("a solution's value", cx.depth, Val::NONE, there, &[]);
            *self.openings() = openings;
        }
    }

    /// The two that `sides` gives are equal, at `ty` if that is known.
    pub fn audit(
        &mut self,
        site: &str,
        depth: u32,
        ty: Val,
        sides: impl FnOnce(&mut Self) -> [Val; 2],
        shown: &[Tm],
    ) {
        if !cfg!(antt_audit_read_back) || self.audit.busy || self.audit.failed.is_some() {
            return;
        }
        let felt = self.felt();
        let held = !(self.audit.declares_data || self.audit.shows);
        if held && self.differ(depth, ty, WORK, sides) {
            self.fail_the_audit(&format!("{site} is not what it was read from"), shown);
        }
        self.felt_again(felt);
    }

    /// The same where calls were opened.
    pub fn audit_opened(
        &mut self,
        site: &str,
        depth: u32,
        ty: Val,
        sides: impl FnOnce(&mut Self) -> [Val; 2],
        shown: &[Tm],
    ) {
        self.audit.opened = true;
        self.audit(site, depth, ty, sides, shown);
        self.audit.opened = false;
    }

    /// Whether the sides are seen to differ within so much work, which no task is charged for.
    pub(crate) fn differ(
        &mut self,
        depth: u32,
        ty: Val,
        work: u64,
        sides: impl FnOnce(&mut Self) -> [Val; 2],
    ) -> bool {
        let busy = std::mem::replace(&mut self.audit.busy, true);
        self.audit.texts.clear();
        let (meter, broke, reading) = (self.meter.apart(), self.broke.len(), self.reading.mark());
        let mut old = Val::NONE;
        let mut equal = self.catch(|m| {
            m.within(work, |m| {
                let [a, b] = sides(m);
                old = b;
                m.same_untyped(a, b, depth, &mut Map::default())
                    || ty != Val::NONE && m.conv(depth as usize, ty, a, b)
            })
        });
        // (a panic counts against the first side if the second can be gone through by itself)
        if cfg!(antt_audit_read_back) && equal == Err(Stopped::Broke) && old != Val::NONE {
            self.audit.alone = true;
            self.audit.texts.clear();
            let whole = |m: &mut Self| m.same_untyped(old, old, depth, &mut Map::default());
            let alone = self.catch(|m| m.within(work, whole));
            self.audit.alone = false;
            equal = alone.map(|it| it.map(|_| false));
        }
        self.reading.cut_to(reading);
        self.broke.truncate(broke);
        self.meter.back(meter);
        self.audit.busy = busy;
        std::mem::take(&mut self.audit.captured) || equal == Ok(Some(false))
    }

    /// A value is not of the form that its use needs. The audit and the hold compare parts with no types and faces in hand: the one
    /// goes on in silence, the other keeps the words. Anywhere else it is a panic.
    #[cold]
    #[track_caller]
    pub(crate) fn ill_typed(&self, what: &str) -> ! {
        if self.audit.holds {
            std::panic::resume_unwind(Box::new(String::from(what)))
        }
        if self.audit.busy {
            Stopped::Broke.go_on()
        }
        panic!("{what}")
    }

    /// Conversion where a type shows, else by form: a variable that a λ binds has no type here.
    fn same_untyped(&mut self, a: Val, b: Val, d: u32, seen: &mut Map<(Val, Val), bool>) -> bool {
        self.meter.probe();
        let text =
            |m: &Self, v: Val| v.tag() > Tag::Lit && m.is_closure(v) && m.kind(v) != Kind::Line;
        if (a != b || self.audit.alone) && text(self, a) && text(self, b) {
            let [x, y] = [a, b].map(|v| (self.scope_of(v), self.text_in(v)));
            if self.terms.tag(x.1) == self.terms.tag(y.1)
                || [a, b].map(|v| self.kind(v)) == [Kind::Thunk; 2]
            {
                return self.same_texts([x, y], x.0 == y.0, d, seen);
            }
        }
        let (a, b) = (self.open(a), self.open(b));
        if let Some(known) = (a == b && (!self.audit.alone || a.tag() <= Tag::Lit))
            .then_some(true)
            .or(seen.get(&(a, b)).copied())
        {
            return known;
        }
        self.deeper();
        // (a face would act here, if the type were known)
        let blind = |m: &mut Self, mut v: Val| {
            let mut blind = false;
            while m.is_frame(v) {
                let acts = !matches!(m.kind(v), Kind::App | Kind::Proj | Kind::Elim);
                v = m.below(v);
                blind |= acts && v.neutral() && m.type_of(v) == Val::NONE;
            }
            blind
        };
        if self.header_differs(a, b) && (blind(self, a) || blind(self, b)) {
            return true;
        }
        let ty = [a, b]
            .into_iter()
            .filter(|v| v.neutral())
            .find_map(|v| self.type_of(v).some());
        if let (View::Call(f, _, args), true) = (self.view(a), cfg!(antt_audit_read_back)) {
            let mut ty = self.type_text(f);
            for x in args.iter() {
                let Node::Pi(dom, cod) = self.node(ty) else {
                    break;
                };
                let x = self.open(x);
                self.audit.captured |= (self.terms.tag(dom) == tag::ITYPE) != (x.tag() == Tag::Dim);
                ty = cod;
            }
        }
        // (two calls of one name are held argument by argument, also where the body drops one)
        let calls = matches!(self.view(a), View::Call(..) | View::Rigid(..))
            && !self.audit.opened
            && b.neutral()
            && self.header(a) == self.header(b);
        let same = self.same_forms(a, b, d, seen)
            || !calls
                && ty.is_some_and(|ty| match self.catch(|m| m.conv(d as usize, ty, a, b)) {
                    Err(limit @ Stopped::Limit(_)) => limit.go_on(),
                    said => said == Ok(true),
                })
            || !calls && (a.waits() || b.waits()) && {
                let (a, b) = (self.force(a), self.force(b));
                self.same_untyped(a, b, d, seen)
            };
        seen.insert((a, b), same);
        same
    }

    fn header_differs(&self, a: Val, b: Val) -> bool {
        a.tag() <= Tag::Lit || b.tag() <= Tag::Lit || self.header(a) != self.header(b)
    }

    fn same_forms(&mut self, a: Val, b: Val, d: u32, seen: &mut Map<(Val, Val), bool>) -> bool {
        let mut all = |m: &mut Self, xs: Run<'h>, ys: Run<'h>, d| {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| m.same_untyped(x, y, d, seen))
        };
        let alike = a.tag() > Tag::Lit && b.tag() > Tag::Lit && self.header(a) == self.header(b);
        match (self.view(a), self.view(b)) {
            (View::Call(..) | View::Rigid(..) | View::Data(..) | View::Record(..), _) if alike => {
                let [x, y] = [a, b].map(|v| self.levels_at(v));
                self.levels_may_meet(x, y)
                    && all(self, self.parts(a).from(1), self.parts(b).from(1), d)
            }
            (View::Blank(id, x), View::Blank(_, y)) if alike => {
                let [xs, ys] = [x, y].map(|at| self.placed(id, at.list, 0));
                (xs.into_iter().zip(ys)).all(|(x, y)| {
                    [x.1, y.1]
                        .iter()
                        .any(|&it| it == Val::DEAD || it == Val::STAR)
                        || self.same_untyped(x.1, y.1, d, seen)
                })
            }
            (View::Type(l), View::Type(k)) => self.solved_level(l) == self.solved_level(k),
            (View::Pi(..), View::Pi(..)) => {
                let (dom, other) = (self.pi_dom(a), self.pi_dom(b));
                let face = if let View::ProofSort(face) = self.view(dom) {
                    face
                } else {
                    Val::TOP
                };
                let x = self.variable(d, dom).1;
                self.same_untyped(dom, other, d, seen)
                    && self.clauses(face).all(|s| {
                        let [a, b] = [a, b].map(|v| self.subst(v, s)).map(|v| self.pi_cod(v, x));
                        self.same_untyped(a, b, d + 1, seen)
                    })
            }
            (View::RecTy(labels, fields), View::RecTy(others, _)) => {
                let mut earlier = Vec::new();
                labels == others
                    && (0..fields.len()).zip(d..).all(|(k, d)| {
                        let [p, q] =
                            [a, b].map(|v| self.entry_type(v, FIELDS, k, |_, j| earlier[j]));
                        earlier.push(self.var(d as usize, p));
                        self.same_untyped(p, q, d, seen)
                    })
            }
            (View::Ext(n, _, faces), View::Ext(k, _, others))
                if (n, faces.len()) == (k, others.len()) =>
            {
                let at = self.new_dims(d, a);
                let ([p, q], [x, y]) = (
                    [a, b].map(|v| self.family(v, at)),
                    [a, b].map(|v| self.boundary(v, at)),
                );
                self.same_untyped(p, q, d + n, seen)
                    && self.same_systems(x, y, Val::STAR, d + n, seen)
            }
            (View::Sub(p, ..), View::Sub(q, ..)) => {
                let (x, y) = (self.parts(a).from(1), self.parts(b).from(1));
                self.same_untyped(p, q, d, seen) && self.same_systems(x, y, Val::STAR, d, seen)
            }
            (View::ProofSort(p), View::ProofSort(q)) => self.equivalent(p, q),
            (View::Elim(..), View::Elim(..)) => {
                let (p, q) = (self.elim_whole(a, 1), self.elim_whole(b, 1));
                self.aux(p) == self.aux(q)
                    && all(self, self.parts(p).from(1), self.parts(q).from(1), d)
            }
            (
                View::App(..) | View::Proj(..) | View::ExtApp(..) | View::OutS(_) | View::InS(_),
                _,
            ) if alike => all(self, self.parts(a), self.parts(b), d),
            (View::Cube(k) | View::Kan(k), _) if alike => {
                let (x, y) = (self.parts(a), self.parts(b));
                match k {
                    Kind::HCom | Kind::StuckHCom | Kind::FHCom | Kind::HComType => {
                        all(self, x.to(4), y.to(4), d)
                            && self.same_systems(x.from(4), y.from(4), Val::dim(d), d + 1, seen)
                    }
                    Kind::Coe | Kind::StuckCoe | Kind::FCoe => {
                        let [p, q] = [x, y].map(|it| self.app(it.get(2), Val::dim(d)));
                        all(self, x.to(2), y.to(2), d)
                            && all(self, x.from(3), y.from(3), d)
                            && self.same_untyped(p, q, d + 1, seen)
                    }
                    _ => true,
                }
            }
            _ if a.waits() || b.waits() => false,
            (View::Lam(Binder::Proof(face), _), _) | (_, View::Lam(Binder::Proof(face), _)) => {
                let written = if matches!(self.view(a), View::Lam(Binder::Proof(_), _)) {
                    a
                } else {
                    b
                };
                let face = self.atomic_in(self.scope_of(written), face);
                self.clauses(face).all(|s| {
                    let [a, b] = [a, b]
                        .map(|v| self.subst(v, s))
                        .map(|v| self.app(v, Val::STAR));
                    self.same_untyped(a, b, d + 1, seen)
                })
            }
            // (parts that stand side by side need not have one type)
            _ if !a.neutral()
                && !b.neutral()
                && [Tag::Lam, Tag::Rec]
                    .into_iter()
                    .any(|it| (a.tag() == it) != (b.tag() == it)) =>
            {
                false
            }
            (View::Rec(k, _), View::Rec(l, _)) if k != l => false,
            _ if a.tag() == Tag::Lam || b.tag() == Tag::Lam => {
                let binds = |m: &Self, v: Val| match m.view(v) {
                    View::Lam(Binder::Dim, _) => Some(Val::dim(d)),
                    View::Lam(Binder::Cof, _) => Some(Val::cof_var(d)),
                    View::Function => match m.kind(v) {
                        Kind::DimClo | Kind::Native => Some(Val::dim(d)),
                        Kind::Delay => Some(Val::STAR),
                        _ => None,
                    },
                    _ => None,
                };
                let x = binds(self, a)
                    .or(binds(self, b))
                    .unwrap_or_else(|| self.var(d as usize, Val::NONE));
                let (a, b) = (self.app(a, x), self.app(b, x));
                self.same_untyped(a, b, d + 1, seen)
            }
            (View::ExtLam(f), View::ExtLam(g)) => {
                let (a, b) = (self.app(f, Val::dim(d)), self.app(g, Val::dim(d)));
                self.same_untyped(a, b, d + 1, seen)
            }
            (View::Rec(labels, _), _) | (_, View::Rec(labels, _)) => {
                self.terms.labels(labels).iter().all(|&l| {
                    let (a, b) = (self.proj(a, l), self.proj(b, l));
                    self.same_untyped(a, b, d, seen)
                })
            }
            (View::Con(..), _) | (_, View::Con(..)) if !a.neutral() && !b.neutral() => {
                let both = self.as_con(a).zip(self.as_con(b));
                both.is_some_and(|((c, xs), (e, ys))| c == e && all(self, xs, ys, d))
            }
            _ if Self::is_literal(a) && Self::is_literal(b) => self.same_literal(a, b),
            _ if self.is_cof(a) && self.is_cof(b) => self.equivalent(a, b),
            (View::Var(l), View::Var(k)) => {
                let (p, q) = (self.part(a, 0), self.part(b, 0));
                let typed = l == k && p != Val::NONE && q != Val::NONE;
                // (a match refines the arguments in a variable's type)
                let former = |m: &mut Self, ty| {
                    let ty = m.force(ty);
                    m.kind_of(ty).filter(|_| !ty.neutral())
                };
                let other = typed
                    && former(self, p)
                        .zip(former(self, q))
                        .is_some_and(|(f, g)| f != g);
                self.audit.captured |= other;
                l == k
            }
            (View::PathCon(c, _, xs), View::PathCon(e, _, ys)) => c == e && all(self, xs, ys, d),
            _ => false,
        }
    }

    /// Part by part as far as they have one form, so that what evaluation passes over is held too, and little is computed.
    /// `twins`: the environments have been found equal entry by entry.
    fn same_texts(
        &mut self,
        both: [(Scope, Tm); 2],
        twins: bool,
        d: u32,
        seen: &mut Map<(Val, Val), bool>,
    ) -> bool {
        let itself = twins && !self.audit.alone && both[0].1 == both[1].1;
        if let Some(known) = itself
            .then_some(true)
            .or(self.audit.texts.get(&both).copied())
        {
            return known;
        }
        let same = self.same_parts(both, twins, d, seen);
        self.audit.texts.insert(both, same);
        same
    }

    fn same_parts(
        &mut self,
        both: [(Scope, Tm); 2],
        twins: bool,
        d: u32,
        seen: &mut Map<(Val, Val), bool>,
    ) -> bool {
        self.deeper();
        let ([(p, t), (q, u)], terms) = (both, self.terms);
        let under = |m: &mut Self, face: Tm, proof: bool, [x, y]: [Tm; 2], seen: &mut Map<_, _>| {
            let face = m.atomic_in(p, face);
            m.clauses(face).all(|s| {
                let [p, q] = [p, q].map(|at| m.subst_scope(at, s));
                let [p, q] = [p, q].map(|at| if proof { m.push_on(at, Val::STAR) } else { at });
                m.same_texts([(p, x), (q, y)], twins, d + u32::from(proof), seen)
            })
        };
        // whether their parts are to be equal, and whether that must be so
        let (parts, must) = match (terms.node(t), terms.node(u)) {
            (Node::Moved(t, []), _) => {
                return self.same_texts([(Scope::empty(p.lv), t), (q, u)], false, d, seen);
            }
            (_, Node::Moved(u, [])) => {
                let top = Scope::empty(q.lv);
                return self.same_texts([(p, t), (top, u)], p.list == top.list, d, seen);
            }
            (Node::Lam(Binder::Proof(c), x), Node::Lam(Binder::Proof(e), y)) => {
                return self.same_texts([(p, c), (q, e)], twins, d, seen)
                    && under(self, c, true, [x, y], seen);
            }
            (Node::Pi(a, x), Node::Pi(b, y)) if let Node::PrfSort(c) = terms.node(a) => {
                return self.same_texts([(p, a), (q, b)], twins, d, seen)
                    && under(self, c, true, [x, y], seen);
            }
            (Node::Sys(xs), Node::Sys(ys)) if xs.len() == ys.len() => {
                return xs.iter().zip(ys).all(|(&[c, x], &[e, y])| {
                    self.same_texts([(p, c), (q, e)], twins, d, seen)
                        && under(self, c, false, [x, y], seen)
                });
            }
            (_, Node::Blank(_)) if terms.tag(t) != tag::BLANK => {
                let it = self.eval_in(q, u);
                if let Some((id, at)) = self.away(it) {
                    let text = self.own_term(id).tm;
                    return self.same_texts([(p, t), (at, text)], false, d, seen);
                }
                (false, false)
            }
            // (a reading keeps some lets and not others)
            (Node::Let(..), Node::Let(..)) => (true, twins),
            (Node::The(..), Node::The(..)) | (Node::Pi(..), Node::Pi(..)) => (true, true),
            (Node::Lam(x, _), Node::Lam(y, _)) => (x == y, true),
            (Node::Rec(k, _), Node::Rec(l, _)) | (Node::RecTy(k, _), Node::RecTy(l, _)) => {
                (k == l, true)
            }
            (Node::Con(c, _), Node::Con(e, _)) => (c == e, true),
            (Node::App(f, xs), Node::App(g, ys)) => {
                let name = |t| terms.def(t).map(|it| it.0);
                let named = terms.levels_at(f).is_some()
                    && (terms.tag(f), name(f)) == (terms.tag(g), name(g));
                let alike = (xs.len(), terms.tag(f), name(f)) == (ys.len(), terms.tag(g), name(g));
                (alike, named && !self.audit.opened)
            }
            (Node::Proj(_, k), Node::Proj(_, l)) => (k == l, false),
            (Node::Ext(n, _, xs), Node::Ext(k, _, ys)) => ((n, xs.len()) == (k, ys.len()), false),
            (Node::Var(_) | Node::Blank(_) | Node::Moved(..) | Node::Prim(..), _) => (false, false),
            _ => {
                let (xs, ys) = (terms.children(t), terms.children(u));
                (
                    terms.tag(t) == terms.tag(u) && xs.len() == ys.len() && !xs.is_empty(),
                    false,
                )
            }
        };
        let first = [t, u].map(|t| terms.children(t));
        let mut each = |m: &mut Self, (k, ((x, more), (y, _))): (usize, ((Tm, u32), (Tm, u32)))| {
            let around = p;
            let (mut p, mut q) = (p, q);
            for j in 0..more {
                let new = match terms.node(t) {
                    Node::Let(..) => [m.later_in(p, first[0][1]), m.later_in(q, first[1][1])],
                    Node::Pi(..) | Node::RecTy(..) => {
                        let ty = m.later_in(p, first[0][j as usize]);
                        let ty = if terms.loose(first[0][j as usize]) == 0 {
                            m.open(ty)
                        } else {
                            ty
                        };
                        [m.variable(d + j, ty).1; 2]
                    }
                    _ => [m.bound_by(t, d + j); 2],
                };
                (p, q) = (m.push_on(p, new[0]), m.push_on(q, new[1]));
            }
            let face = match terms.node(t) {
                Node::HCom(..) | Node::Cap(..) if k > 4 && k % 2 == 1 => {
                    m.atomic_in(around, first[0][k - 1])
                }
                Node::Box(..) if k > 4 && k % 3 != 1 => {
                    m.atomic_in(around, first[0][k - (k - 1) % 3])
                }
                Node::Ext(..) if k > 0 && k % 2 == 0 => m.atomic_in(p, first[0][k - 1]),
                Node::Sub(_, face, _) if k == 2 => m.atomic_in(p, face),
                Node::V(_) | Node::VIn(_) | Node::VProj(_)
                    if k % 2 == 1 && k < 5 || k == 4 && first[0].len() == 6 =>
                {
                    let r = m.atomic_in(p, first[0][0]);
                    m.cof_eq(r, Val::ZERO)
                }
                _ => Val::TOP,
            };
            m.clauses(face).all(|s| {
                let [p, q] = [p, q].map(|at| m.subst_scope(at, s));
                m.same_texts([(p, x), (q, y)], twins, d + more, seen)
            })
        };
        if parts
            && terms
                .kids(t)
                .zip(terms.kids(u))
                .enumerate()
                .all(|it| each(self, it))
        {
            return true;
        }
        !(parts && must) && {
            let [a, b] = both.map(|(at, t)| self.later_in(at, t));
            let [a, b] = [a, b].map(|v| self.open(v));
            self.same_untyped(a, b, d, seen)
        }
    }

    /// Face by face, the parts applied to `arg`.
    fn same_systems(
        &mut self,
        x: Run<'h>,
        y: Run<'h>,
        arg: Val,
        d: u32,
        seen: &mut Map<(Val, Val), bool>,
    ) -> bool {
        x.len() == y.len()
            && (0..x.len()).step_by(2).all(|k| {
                self.equivalent(x.get(k), y.get(k))
                    && self.clauses(x.get(k)).all(|s| {
                        let [u, v] = [x, y]
                            .map(|it| self.subst(it.get(k + 1), s))
                            .map(|it| self.app(it, arg));
                        self.same_untyped(u, v, d, seen)
                    })
            })
    }
}
