// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the graph of a proof to a term.
//!
//! The term is first built *loosely*: as a term of the call's context, in which a variable that the proof binds is a *slot*, an
//! index past that context that stays the same under every binder of the proof. So equal parts are one node wherever they stand.
//! place.rs binds those that are repeated, and turns slots into variables.

mod cases;
mod paths;
mod place;

use super::proof::{Bound, Of, P, Pf, V};
use super::terms::{Head, N};
use super::told::Outside;
use super::trail::and_defaults;
use super::trail::kept;
use super::{Search, Stop, Try};
use crate::omega::write;
use crate::tc::within;
use antt_values::{Binder, Map, Name, Node, Ren, Scope, Set, Tm, Val, View};

// The marks of the nodes that only loose terms have. Each names a slot, the first if no other, so that it is seen to be loose.
/// [slot, body]: the body under a binder
const UNDER: u32 = 0;
/// [type, start, end]: a path type
const PATH: u32 = 1;
/// [type, value]: a value that does not tell its type
const AS: u32 = 2;
/// [body, number]: the body of a run of binders, whose type may be known
const HERE: u32 = 3;
/// From so many nodes on, the parts of a value are looked at one by one.
const HEAVY: u8 = 12;
/// The steps in which to write the type of such a part.
const A_TYPE: u64 = 5_000;

#[derive(Clone, Copy)]
enum Slot {
    /// by a binder of the proof
    Bound,
    /// it stands for this term
    For(Tm),
}

/// What tells the type of a loose term, so that a `let` may bind it.
#[derive(Clone, Copy)]
enum Typed {
    Proof(P),
    Term(N),
    Of(Val),
    /// a text that tells its type, in its environment
    In(Scope, Tm),
    /// a type in the universe of this one
    Beside(Val),
    /// the type itself, as a loose term
    Written(Tm),
}

struct Writer<'w, 'c, 'a, 'h> {
    s: &'w mut Search<'c, 'a, 'h>,
    /// the depth of the call's context
    base: u32,
    slots: Vec<(Slot, Name)>,
    slot_of: Map<V, Tm>,
    /// how often each row is named
    uses: Map<P, u32>,
    /// congruences as they are written, and those that are written out wherever they stand
    parted: Map<P, Pf>,
    always: Set<P>,
    rows: Map<P, Tm>,
    values: Map<(Val, Val), Tm>,
    renamings: Map<Vec<V>, (Ren, Scope)>,
    texts: Map<(Tm, Scope, Val), Tm>,
    /// the variable for each part of a line, by its place; how a line is written, by its end and the parts that move; its text, with
    /// `binds_over_a_variable`
    holes: Map<(N, usize), Val>,
    lines: Map<(Val, N, Vec<(N, Val, N)>), Val>,
    texts_of_lines: Map<(Val, usize), (Tm, bool)>,
    /// long applications, by the terms for the variables that they name
    loose_calls: Map<(Tm, u32, Vec<Tm>), Tm>,
    /// 0, 1, the faces at which the innermost dimension is one of these, and the first slot
    often: [Tm; 5],
    /// paths that are applied at a dimension
    applied: Set<Tm>,
    in_values: Set<Tm>,
    /// eliminators at closed methods
    functions: Map<(Val, Tm, (u32, usize)), Tm>,
    typed: Map<Tm, Typed>,
    /// for each body marked `HERE`: its number, and what tells its type
    goals: Map<Tm, (usize, Typed)>,
    free: place::Free,
}

fn untold() -> Stop {
    Stop::Outside(Outside::TypeNotTold)
}

impl Search<'_, '_, '_> {
    /// The proof of the call's goal, as a term of its context.
    pub fn written(&mut self, p: P) -> Try<Tm> {
        // (a match that a call has left is written as the call)
        let outer = std::mem::take(&mut self.tc.m.leaves_matches);
        let done = self.written_so(p);
        self.tc.m.leaves_matches = outer;
        done
    }

    fn written_so(&mut self, p: P) -> Try<Tm> {
        let (base, goal) = (self.call.cx.depth, self.call.goal);
        let [zero, one, i, first] =
            [Node::Zero, Node::One, Node::Var(0), Node::Var(base + 1)].map(|it| self.tc.mk(it));
        let often = [
            zero,
            one,
            self.tc.mk(Node::Eq(i, zero)),
            self.tc.mk(Node::Eq(i, one)),
            first,
        ];
        let slots = vec![(Slot::Bound, Name(0)); 1 + self.proofs.vars.len()];
        let mut w = and_defaults! {
            Writer { s: self, base, slots, often, }
            slot_of uses parted always rows values renamings texts holes lines
            texts_of_lines loose_calls applied in_values functions typed goals free
        };
        w.count(p);
        let loose = w.row(p)?;
        let loose = w.here(loose, Typed::Of(goal));
        w.placed(loose)
    }
}

impl Pf {
    /// The rows that it names.
    pub fn rows(&self) -> Vec<P> {
        match self {
            Pf::Term(_) | Pf::Val(..) | Pf::Tm(_) | Pf::Refl(_) | Pf::Same(..) => Vec::new(),
            Pf::App(f, all) => [&[*f], &all[..]].concat(),
            Pf::Rec(_, all)
            | Pf::Con(_, all)
            | Pf::Trans(all)
            | Pf::Refuted(_, all)
            | Pf::Line(.., all) => all.to_vec(),
            Pf::Proj(p, _) | Pf::Lam(.., p) | Pf::At(p, ..) | Pf::Sym(p) => vec![*p],
            Pf::Field(p, _) | Pf::Apart(p) | Pf::Absurd(p, ..) => vec![*p],
            Pf::Along(_, all, _) => all.iter().map(|it| it.1).collect(),
            Pf::Moved(p, q) => vec![*p, *q],
            Pf::Cases(it) => it.each.iter().map(|it| it.body).chain([it.on]).collect(),
        }
    }
}

impl Writer<'_, '_, '_, '_> {
    fn count(&mut self, first: P) {
        let mut todo = vec![first];
        while let Some(p) = todo.pop() {
            let uses = self.uses.entry(p).or_default();
            *uses += 1;
            if *uses > 1 && !self.always.contains(&p) {
                // (each use of a path that is turned, or noted with other ends, is a use of the path itself)
                if let Pf::At(q, ..) | Pf::Sym(q) = self.is(p) {
                    todo.push(q);
                }
                continue;
            } else if !self.parted.contains_key(&p) {
                self.part_out(p);
            }
            todo.extend(self.is(p).rows());
            self.s.toil(1);
        }
    }

    fn mk(&mut self, node: Node) -> Tm {
        self.s.toil(1);
        self.s.tc.mk(node)
    }

    fn node(&self, t: Tm) -> Node<'_> {
        self.s.tc.m.terms.node(t)
    }

    /// The slot of this index, if it is one. The first is bound by nothing; the search's variables follow, in their order.
    fn slot(&self, ix: u32) -> Option<u32> {
        ix.checked_sub(self.base + 1)
    }

    fn a_slot(&mut self, is: Slot, name: Name) -> Tm {
        self.slots.push((is, name));
        self.s.tc.m.out().var(self.base + self.slots.len() as u32)
    }

    fn a_dimension(&mut self) -> Tm {
        let i = self.s.tc.m.name("i");
        self.a_slot(Slot::Bound, i)
    }

    fn under(&mut self, slot: Option<Tm>, body: Tm) -> Tm {
        let slot = slot.unwrap_or(self.often[4]);
        self.mk(Node::Prim(UNDER, &[slot, body]))
    }

    fn lam(&mut self, slot: Option<Tm>, body: Tm) -> Tm {
        let body = self.under(slot, body);
        self.mk(Node::Lam(Binder::Term, body))
    }

    fn arrow(&mut self, dom: Tm, cod: Tm) -> Tm {
        let cod = self.under(None, cod);
        self.mk(Node::Pi(dom, cod))
    }

    fn app(&mut self, f: Tm, args: &[Tm]) -> Tm {
        self.s.toil(1);
        self.s.tc.app(f, args)
    }

    fn variable(&mut self, x: V) -> Try<Tm> {
        Ok(kept!(self.slot_of, x, {
            let it = self.s.proofs.var(x);
            let (ty, name) = (it.ty, it.name);
            let is = match it.is {
                Bound::Binder => Slot::Bound,
                Bound::For(p) => {
                    self.count(p);
                    let t = self.row(p)?;
                    Slot::For(self.stated(t, Typed::Of(ty))?)
                }
            };
            self.slots[1 + x.0 as usize] = (is, name);
            self.s.tc.m.out().var(self.base + 2 + x.0)
        }))
    }

    /// A value of type `ty`, or one that tells its type.
    fn value(&mut self, v: Val, ty: Val) -> Try<Tm> {
        Ok(kept!(self.values, (v, ty), {
            let mut named = self.s.bound_in(v);
            if ty != Val::NONE {
                named.extend(self.s.bound_in(ty));
            }
            named.sort_unstable();
            named.dedup();
            let slots = (named.iter().map(|&x| self.variable(x))).collect::<Try<Vec<_>>>()?;
            let (call, m, vars) = (self.s.call.cx, &mut *self.s.tc.m, &self.s.proofs);
            let (by, at) = self.renamings.entry(named.clone()).or_insert_with(|| {
                let vars = || named.iter().map(|&x| vars.var(x));
                let src = vars().fold(call.depth, |src, it| src.max(it.level + 1));
                let stamp = if named.is_empty() { 0 } else { m.stamp() };
                let dst = call.depth + named.len() as u32;
                let mut by = Ren {
                    src,
                    dst,
                    stamp,
                    ..Ren::own(call)
                };
                (vars().zip(call.depth..)).for_each(|(it, to)| _ = m.send(&mut by, it.val, to));
                (by, m.push_all(call.env, vars().map(|it| it.val)))
            });
            let (t, at) = (m.read_at(by, v, ty, by.src).map_err(|_| untold())?, *at);
            let t = self.unrooted(t);
            let t = self.text(t, ty, (at, &slots))?;
            self.stands_in_a_value(t);
            t
        }))
    }

    /// A text as a loose term. Its heavy parts, unless closed, are noted with their types, so that they may be bound.
    fn text(&mut self, t: Tm, ty: Val, (at, with): (Scope, &[Tm])) -> Try<Tm> {
        self.s.probe();
        let terms = self.s.tc.m.terms;
        if let Node::Ext(1, of, &[[zero, from], [one, to]]) = terms.node(t)
            && [zero, one] == self.often[2..4]
            && terms.weight(t) >= HEAVY
            && !terms.hole(t)
            && [of, from, to].iter().all(|&it| !terms.mentions(it, 0, 1))
        {
            let out = |it| (self.s.tc.m).substitute(it, &|m, ix| m.out().var(ix - 1));
            let [of, from, to] = [of, from, to].map(out);
            let ty = self.s.tc.m.eval_in(at, of);
            let one = |(it, ty)| self.text(it, ty, (at, with));
            let [of, from, to] = [(of, Val::NONE), (from, ty), (to, ty)].map(one);
            return Ok(self.path_type(of?, from?, to?));
        }
        let goes_in = match terms.node(t) {
            Node::App(..) | Node::Proj(..) => terms.cases(t).is_none(),
            Node::Con(..) | Node::Rec(..) => ty != Val::NONE,
            _ => false,
        };
        if terms.weight(t) < HEAVY || !goes_in || terms.hole(t) || terms.loose(t) == 0 {
            return Ok(self.loosened(t, with));
        }
        let ty = if self.s.tc.m.infers(t) { Val::NONE } else { ty };
        Ok(kept!(self.texts, (t, at, ty), {
            self.s.tc.m.meter.enters();
            let one = |(k, &c)| {
                let asks = matches!(terms.node(c), Node::Con(..) | Node::Rec(..))
                    && terms.weight(c) >= HEAVY;
                let of = match asks {
                    true => self.type_of_child(t, k, ty, at),
                    false => Val::NONE,
                };
                self.text(c, of, (at, with))
            };
            let kids = (terms.children(t).iter().enumerate().map(one)).collect::<Try<Vec<_>>>();
            self.s.tc.m.meter.leaves();
            self.s.toil(1);
            let mut it = self.s.tc.m.out().remake(t, &kids?);
            if ty == Val::NONE {
                self.typed.entry(it).or_insert(Typed::In(at, t));
            } else if let Some(of) = self.short_type(ty) {
                it = self.marked(AS, &[of, it]);
            }
            it
        }))
    }

    /// A type as a term, unless writing it takes long: a part with no type in hand stays where it stands.
    fn short_type(&mut self, ty: Val) -> Option<Tm> {
        let met = self.s.tc.met_a_bound;
        let it = within(self, |w| w.s.tc, A_TYPE, |w| w.value(ty, Val::NONE).ok());
        self.s.tc.met_a_bound = met;
        it?
    }

    /// The type at which child `k` of the text stands. `ty` is that of the text, if it does not tell it.
    fn type_of_child(&mut self, t: Tm, k: usize, ty: Val, at: Scope) -> Val {
        let m = &mut *self.s.tc.m;
        let (whole, ty, all) = (m.eval_in(at, t), m.force(ty), m.terms.children(t));
        // (the text may have computed, if its head is a `let`)
        let (Node::App(f, _), view) = (m.node(t), m.view(whole)) else {
            let built = matches!(m.node(t), Node::Con(..) | Node::Rec(..));
            return (self.s).type_of_field(if built { ty } else { Val::NONE }, whole, k);
        };
        let same = match (m.node(f), view) {
            (Node::Def(d, _), View::Call(e, ..) | View::Rigid(e, ..)) => d == e,
            (Node::Data(..), View::Data(..)) | (Node::Record(..), View::Record(..)) => true,
            (_, View::App(g, _)) => m.eval_in(at, f) == g,
            _ => false,
        };
        let (f, args) = if same {
            m.function(whole)
        } else {
            return Val::NONE;
        };
        match args.len() + 1 == all.len() && k > 0 {
            true => m.along(f, args.to(k - 1), true),
            false => Val::NONE,
        }
    }

    /// A term of the call's context and so many more variables, with these terms for them.
    fn loosened(&mut self, t: Tm, with: &[Tm]) -> Tm {
        self.s.probe();
        let (n, terms) = (with.len() as u32, self.s.tc.m.terms);
        let long = terms.weight(t) == u8::MAX && !terms.hole(t);
        let (Some((f, args)), true) = (terms.app(t), long && n > 0) else {
            return match n {
                0 => t,
                _ => (self.s.tc.m).substitute(t, &|m, ix| match ix.checked_sub(n) {
                    Some(outer) => m.out().var(outer),
                    None => with[(n - 1 - ix) as usize],
                }),
            };
        };
        // (the cases of a long match are the same in many lines, of which each has another subject)
        self.s.owes(u64::from(n) / 16);
        let mask = terms.mask(t);
        let named = (with.iter().rev().zip(0..)).filter(|it| mask >> it.1.min(63) & 1 == 1);
        let key = (t, n, Vec::from_iter(named.map(|it| *it.0)));
        kept!(self.loose_calls, key, {
            let head = self.loosened(f, with);
            let args = Vec::from_iter(args.iter().map(|&x| self.loosened(x, with)));
            let it = self.app(head, &args);
            if let Some(ty) = self.type_of_cases(t, &args, with) {
                self.typed.entry(it).or_insert(Typed::Written(ty));
            }
            it
        })
    }

    /// For an eliminator at its methods, with no index and into a constant type: its type, so that it may be bound.
    fn type_of_cases(&mut self, t: Tm, args: &[Tm], with: &[Tm]) -> Option<Tm> {
        let terms = self.s.tc.m.terms;
        let (m, (f, written)) = (&mut *self.s.tc.m, terms.app(t)?);
        let Node::Elim(d, sort, levels, shared, 0) = terms.node(f) else {
            return None;
        };
        let params = m.data(d).params.len();
        let Node::Lam(_, end) = terms.node(*written.get(params + sort as usize)?) else {
            return None;
        };
        (written.len() == shared as usize && !terms.mentions(end, 0, 1)).then_some(())?;
        let levels = m.levels(terms.levels(levels).split_last()?.1);
        let former = m.reference(Node::Data(d, sort, levels));
        let end = m.substitute(end, &|m, ix| m.out().var(ix - 1));
        let (dom, end) = (
            self.s.tc.app(former, &args[..params]),
            self.loosened(end, with),
        );
        Some(self.arrow(dom, end))
    }

    /// A blank that shares the variables around it cannot stand beside a slot, so it is written out.
    fn unrooted(&mut self, t: Tm) -> Tm {
        match self.s.tc.m.terms.rooted(t) {
            true => self.s.tc.m.rewrite(t, &mut |_, _, _| None),
            false => t,
        }
    }

    /// Notes the text and its parts, since a type may depend on what they are.
    fn stands_in_a_value(&mut self, t: Tm) {
        let (mut todo, terms) = (vec![t], self.s.tc.m.terms);
        while let Some(t) = todo.pop() {
            if terms.weight(t) > 4 && self.in_values.insert(t) {
                todo.extend(terms.kids(t).filter(|it| it.1 == 0).map(|it| it.0));
                self.s.toil(1);
            }
        }
    }

    fn marked(&mut self, mark: u32, parts: &[Tm]) -> Tm {
        self.mk(Node::Prim(mark, &[parts, &self.often[4..]].concat()))
    }

    fn here(&mut self, body: Tm, of: Typed) -> Tm {
        let own = self.s.tc.m.nat_node(self.goals.len() as u64);
        let it = self.marked(HERE, &[body, own]);
        self.goals.insert(it, (self.goals.len(), of));
        it
    }

    /// The term without a mark `AS`.
    fn bare(&self, t: Tm) -> Tm {
        match self.node(t) {
            Node::Prim(AS, &[_, it, _]) => it,
            _ => t,
        }
    }

    /// Its parts are few enough for a text of that weight, and all are read, so that writing its head form computes nothing more;
    /// and it shows no private field.
    fn may_be_under(&mut self, n: N, weight: u8) -> bool {
        let (mut todo, mut left) = (vec![n], 2 * usize::from(weight));
        while let Some(it) = todo.pop() {
            let parts = self.s.fields(it);
            if parts.len() > left || matches!(self.s.head(it), Head::Unread(_)) {
                return false;
            }
            left -= parts.len();
            todo.extend(parts);
            if let Head::Rec(_) = self.s.head(it) {
                let ty = self.s.type_head(it);
                if self.s.has_a_private_field(ty) {
                    return false;
                }
            }
        }
        true
    }

    /// The term's value as it was met, or the shortest call that computed to it, unless its head form is shorter (for a number: not
    /// much longer) or is a field of a variable. Such a form meets each spelling of the term with no search.
    fn shortest(&mut self, n: N) -> Val {
        let mut root = n;
        while let Head::Proj(_) = self.s.head(root) {
            root = self.s.kid(root, 0);
        }
        if let Head::Var(..) = self.s.head(root) {
            return self.s.node(n).val;
        }
        let (mut shown, val, terms) = (self.s.shown(n), self.s.node(n).val, self.s.tc.m.terms);
        let weight = |w: &mut Self, v| w.value(v, Val::NONE).map_or(0, |t| terms.weight(t));
        // (a short value fits each type at which it stands, and a call to it has just one)
        let built = matches!(self.s.head(n), Head::Rec(_) | Head::Con(_));
        if built
            && shown != val
            && self.may_be_under(n, HEAVY)
            && (1..HEAVY).contains(&weight(self, val))
        {
            return val;
        }
        let calls = self.s.terms.calls.get(&n).cloned().unwrap_or_default();
        let mut long = if shown == val && calls.is_empty() {
            0
        } else {
            weight(self, shown)
        };
        if long >= HEAVY {
            let own = self.s.bound_in(shown);
            for call in calls {
                let fits = self.s.bound_in(call).iter().all(|x| own.contains(x));
                let its = if fits { weight(self, call) } else { 0 };
                if (1..long).contains(&its) {
                    (shown, long) = (call, its);
                }
            }
        }
        let most = if self.s.is_a_number(n) {
            4 * long.min(32)
        } else {
            long
        };
        let short = long >= HEAVY
            && (!built || shown != val && self.may_be_under(n, most))
            && (1..most).contains(&weight(self, val));
        if short { val } else { shown }
    }

    fn term(&mut self, n: N) -> Try<Tm> {
        let shown = self.shortest(n);
        let tells = self.s.fields(n).len() == self.s.kids(n).len()
            && !matches!(self.s.head(n), Head::Con(_));
        let t = tells.then(|| self.value(shown, Val::NONE).ok()).flatten();
        let t = match t {
            Some(t) => t,
            None => {
                let ty = self.s.type_of(n);
                self.value(shown, ty)?
            }
        };
        let call = (self.shows_cases(t)).then(|| self.calls_of(n).first().copied());
        let t = (call.flatten()).map_or(Ok(t), |it| self.value(it, Val::NONE))?;
        if self.infers(t) {
            self.typed.insert(t, Typed::Term(n));
        }
        Ok(t)
    }

    fn type_of_term(&mut self, n: N) -> Try<Tm> {
        if self.s.is_a_number(n) {
            return Ok(self.s.kit.nat.1);
        }
        let ty = self.s.type_of(n).some().ok_or_else(untold)?;
        self.a_type(ty)
    }

    /// The type of a path's ends, from the one that is stuck if the other is not.
    fn type_of_ends(&mut self, a: N, b: N) -> Try<Tm> {
        let stuck = |n| self.s.node(n).val.stuck();
        self.type_of_term(if !stuck(a) && stuck(b) { b } else { a })
    }

    /// The type by its name, unless what that stands for is seen to be shorter.
    fn a_type(&mut self, ty: Val) -> Try<Tm> {
        let (named, terms) = (self.value(ty, Val::NONE)?, self.s.tc.m.terms);
        let a_call = terms.weight(named) > 4 && terms.def(terms.head_of(named)).is_some();
        let head = (a_call.then(|| self.s.tc.a_look(100, |tc| tc.m.force(ty)))).flatten();
        let open = head.and_then(|it| self.value(it, Val::NONE).ok());
        Ok((open.filter(|&it| terms.weight(it) < terms.weight(named))).unwrap_or(named))
    }

    fn type_of(&mut self, it: Typed) -> Try<Tm> {
        self.s.probe();
        let p = match it {
            Typed::Term(n) => return self.type_of_term(n),
            Typed::Of(ty) => return self.value(ty, Val::NONE),
            Typed::Beside(ty) => return self.universe_of(ty),
            Typed::Written(ty) => return Ok(ty),
            Typed::In(at, t) => {
                let v = self.s.tc.m.eval_in(at, t);
                let ty = self.s.tc.own_type(v);
                return match ty {
                    Some(ty) => self.a_type(ty),
                    None => self.universe_of(v),
                };
            }
            Typed::Proof(p) => p,
        };
        let row = self.s.proofs.row(p);
        match (row.of, &row.is) {
            (Of::Path(a, b), _) => {
                let [of, a, b] = [self.type_of_ends(a, b)?, self.term(a)?, self.term(b)?];
                Ok(self.path_type(of, a, b))
            }
            (of, Pf::Lam(_, vars, body))
                if of == Of::Untold || self.s.proofs.row(*body).of != Of::Untold =>
            {
                let (vars, end) = (vars.clone(), self.type_of(Typed::Proof(*body))?);
                (vars.iter().rev()).try_fold(end, |cod, &x| {
                    let (x, dom) = (
                        self.variable(x)?,
                        self.value(self.s.proofs.var(x).ty, Val::NONE)?,
                    );
                    let cod = self.under(Some(x), cod);
                    Ok(self.mk(Node::Pi(dom, cod)))
                })
            }
            (Of::Type(ty), _) => self.value(ty, Val::NONE),
            (_, &Pf::Term(n)) => self.type_of_term(n),
            (_, Pf::Apart(_) | Pf::Refuted(..)) => Ok(self.s.kit.bottom.1),
            _ => Err(untold()),
        }
    }

    /// What tells the type of its type.
    fn as_a_type(&mut self, it: Typed) -> Option<Typed> {
        match it {
            Typed::Of(ty) => Some(Typed::Beside(ty)),
            Typed::Proof(p) => match self.s.proofs.row(p).of {
                Of::Path(a, _) => self.s.type_of(a).some().map(Typed::Beside),
                Of::Type(ty) => Some(Typed::Beside(ty)),
                Of::Untold => None,
            },
            _ => None,
        }
    }

    fn infers(&self, t: Tm) -> bool {
        match self.node(t) {
            Node::Prim(mark, _) => mark == PATH,
            Node::Let(..) => false,
            _ => self.s.tc.m.infers(t),
        }
    }

    /// The term in a form whose type the kernel infers.
    fn stated(&mut self, t: Tm, it: Typed) -> Try<Tm> {
        if self.infers(t) {
            return Ok(t);
        }
        let ty = self.type_of(it)?;
        Ok(self.mk(Node::The(ty, t)))
    }

    fn stated_row(&mut self, p: P) -> Try<Tm> {
        let t = self.row(p)?;
        self.stated(t, Typed::Proof(p))
    }

    fn all(&mut self, rows: &[P]) -> Try<Vec<Tm>> {
        rows.iter().map(|&p| self.row(p)).collect()
    }

    fn row(&mut self, p: P) -> Try<Tm> {
        self.s.probe();
        if let Some(&known) = self.rows.get(&p) {
            return Ok(known);
        }
        self.s.tc.m.meter.enters();
        let t = self.row_anew(p);
        self.s.tc.m.meter.leaves();
        let t = t?;
        self.rows.insert(p, t);
        let a_value = match self.is(p) {
            Pf::Term(_) | Pf::Val(..) | Pf::Rec(..) | Pf::Con(..) | Pf::At(..) | Pf::Proj(..) => {
                true
            }
            Pf::Moved(_, it) => self.rows.get(&it) == Some(&t),
            _ => false,
        };
        if !a_value || self.infers(t) {
            self.typed.entry(t).or_insert(Typed::Proof(p));
        }
        Ok(t)
    }

    fn row_anew(&mut self, p: P) -> Try<Tm> {
        Ok(match self.is(p) {
            Pf::Term(n) => self.term(n)?,
            Pf::Val(v, ty) => self.value(v, ty)?,
            Pf::Tm(t) => self.unrooted(t),
            Pf::App(f, args) => self.applied(f, &args)?,
            Pf::Proj(r, label) => {
                let t = self.row(r)?;
                if let Node::Rec(labels, fields) = self.node(self.bare(t)) {
                    let k = (self.s.tc.m.terms.labels(labels).iter()).position(|&it| it == label);
                    return k.map(|k| fields[k]).ok_or_else(untold);
                }
                let t = self.stated(t, Typed::Proof(r))?;
                self.mk(Node::Proj(t, label))
            }
            Pf::Rec(labels, all) => {
                let all = self.all(&all)?;
                self.mk(Node::Rec(labels, &all))
            }
            Pf::Con(c, all) => {
                let all = self.all(&all)?;
                self.mk(Node::Con(c, &all))
            }
            Pf::Lam(_, vars, body) => {
                let vars = (vars.iter().map(|&x| self.variable(x))).collect::<Try<Vec<_>>>()?;
                let t = self.row(body)?;
                let body = self.here(t, Typed::Proof(body));
                (vars.iter().rev()).fold(body, |t, &x| self.lam(Some(x), t))
            }
            Pf::At(q, ..) => self.row(q)?,
            Pf::Refl(_) | Pf::Sym(_) | Pf::Along(..) | Pf::Line(..) | Pf::Field(..) => {
                self.chain(&[p])?
            }
            Pf::Trans(all) => self.chain(&all)?,
            Pf::Apart(q) => self.apart(q)?,
            Pf::Moved(path, it) => {
                let it = self.row(it)?;
                self.moved(path, it, &|_, t| Ok(t))?
            }
            Pf::Absurd(q, empty, goal) => {
                let no = self.row(q)?;
                let level = self.level_of(goal)?;
                let goal = self.value(goal, Val::NONE)?;
                self.by_cases((empty, no), (goal, level), (0, 0), &|_, _, _| None)?
            }
            Pf::Cases(it) => self.cases(&it)?,
            Pf::Refuted(which, all) => {
                let (f, all) = (self.s.refutation(which), self.all(&all)?);
                self.app(f, &all)
            }
            Pf::Same(a, b) => {
                let s = &mut *self.s;
                let it = write::equal(s.tc, &mut s.kit, &s.of_numbers.exs, a, b);
                let atoms = (it.atoms.iter().map(|&x| self.term(N(x)))).collect::<Try<Vec<_>>>()?;
                self.app(it.term, &atoms)
            }
        })
    }

    /// A λ that nothing else names is not applied: a `let` binds each of its variables that is not given itself.
    fn applied(&mut self, f: P, args: &[P]) -> Try<Tm> {
        let (args, mut vars, mut body) = (self.all(args)?, Vec::new(), f);
        while let Pf::Lam(_, more, inner) = &self.s.proofs.row(body).is
            && self.uses[&body] == 1
            && vars.len() + more.len() <= args.len()
        {
            vars.extend(more.iter().copied());
            body = *inner;
        }
        let slots = (vars.iter().map(|&x| self.variable(x))).collect::<Try<Vec<_>>>()?;
        let anew = |k: &usize| slots[*k] != args[*k];
        let captures = |k: usize| args[k + 1..].iter().any(|&it| self.names(it, slots[k]));
        if (0..vars.len()).filter(anew).any(captures) {
            (vars, body) = (Vec::new(), f);
        }
        let (given, rest) = args.split_at(vars.len());
        let t = match rest.is_empty() {
            true => self.row(body)?,
            false => self.stated_row(body)?,
        };
        let mut t = self.app(t, rest);
        if rest.is_empty() {
            t = self.here(t, Typed::Proof(body));
        }
        for (&x, &it) in vars.iter().zip(given).rev() {
            let slot = self.variable(x)?;
            if slot != it {
                let ty = self.value(self.s.proofs.var(x).ty, Val::NONE)?;
                let body = self.under(Some(slot), t);
                t = self.mk(Node::Let(ty, it, body));
            }
        }
        Ok(t)
    }
}
