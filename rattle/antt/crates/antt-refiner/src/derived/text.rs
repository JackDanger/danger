// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closed terms written with named variables.

use crate::El;
use antt_values::{Binder, ConId, Level, Name, Node, Tm};
use std::rc::Rc;

pub type E = Rc<X>;

#[derive(Clone, Copy)]
pub struct V(usize, Name);

pub type Tele = Vec<(V, E)>;

pub enum X {
    Var(V),
    Closed(Tm),
    /// a term, with what stands for its variables, the outermost first: so many of these
    At(Tm, Rc<[E]>, usize),
    App(E, Vec<E>),
    Pi(V, E, E),
    Lam(V, E),
    Let(V, E, E, E),
    Con(ConId, Vec<E>),
    /// records and their types, labeled by position
    Tuple(Vec<E>),
    Times(Tele),
    Proj(E, usize),
    Cube(Vec<V>, E),
    On(E, Vec<E>),
    Path(E, E, E),
}

impl X {
    /// Its parts that have parts go onto the list, and `leaf` stands in their places.
    fn let_go(&mut self, todo: &mut Vec<E>, leaf: &mut Option<E>) {
        let take = |e: &mut E| {
            if !matches!(**e, X::Var(_) | X::Closed(_)) {
                let leaf = leaf.get_or_insert_with(|| closed(Tm(0))).clone();
                todo.push(std::mem::replace(e, leaf));
            }
        };
        match self {
            X::Var(_) | X::Closed(_) => {}
            X::At(_, with, _) => Rc::get_mut(with).into_iter().flatten().for_each(take),
            X::App(f, all) | X::On(f, all) => [f].into_iter().chain(all).for_each(take),
            X::Pi(_, a, b) => [a, b].into_iter().for_each(take),
            X::Lam(_, a) | X::Proj(a, _) | X::Cube(_, a) => [a].into_iter().for_each(take),
            X::Let(_, a, b, c) | X::Path(a, b, c) => [a, b, c].into_iter().for_each(take),
            X::Con(_, all) | X::Tuple(all) => all.iter_mut().for_each(take),
            X::Times(tele) => tele.iter_mut().map(|it| &mut it.1).for_each(take),
        }
    }
}

/// Frees by a loop, since a telescope nests as deep as it is long.
impl Drop for X {
    fn drop(&mut self) {
        let (mut todo, mut leaf) = (Vec::new(), None);
        self.let_go(&mut todo, &mut leaf);
        while let Some(mut it) = todo.pop() {
            if let Some(it) = Rc::get_mut(&mut it) {
                it.let_go(&mut todo, &mut leaf);
            }
        }
    }
}

pub fn var(x: V) -> E {
    Rc::new(X::Var(x))
}

pub fn vars(all: &[V]) -> Vec<E> {
    all.iter().map(|&x| var(x)).collect()
}

pub fn bound(tele: &[(V, E)]) -> Vec<V> {
    tele.iter().map(|it| it.0).collect()
}

pub fn closed(t: Tm) -> E {
    Rc::new(X::Closed(t))
}

pub fn app(f: &E, args: impl IntoIterator<Item = E>) -> E {
    Rc::new(X::App(f.clone(), args.into_iter().collect()))
}

pub fn pis(tele: &[(V, E)], end: E) -> E {
    (tele.iter().rev()).fold(end, |b, (x, a)| Rc::new(X::Pi(*x, a.clone(), b)))
}

pub fn lams(all: &[V], body: E) -> E {
    all.iter().rev().fold(body, |b, &x| Rc::new(X::Lam(x, b)))
}

pub fn lets(all: &[(V, E, E)], body: E) -> E {
    (all.iter().rev()).fold(body, |b, (x, a, t)| {
        Rc::new(X::Let(*x, a.clone(), t.clone(), b))
    })
}

pub fn proj(r: &E, k: usize) -> E {
    Rc::new(X::Proj(r.clone(), k))
}

pub fn tuple(all: impl IntoIterator<Item = E>) -> E {
    Rc::new(X::Tuple(all.into_iter().collect()))
}

/// Variables, and where each is bound in the term that is being written.
#[derive(Default)]
pub struct Pad {
    levels: Vec<u32>,
    depth: u32,
    /// the levels that binders hide; terms that wait for their nodes
    outer: Vec<u32>,
    stack: Vec<Tm>,
}

impl Pad {
    pub fn fresh(&mut self, name: Name) -> V {
        self.levels.push(0);
        V(self.levels.len() - 1, name)
    }

    fn under<T>(&mut self, all: &[V], f: impl FnOnce(&mut Pad) -> T) -> T {
        let (depth, from) = (self.depth, self.outer.len());
        for (x, l) in all.iter().zip(depth..) {
            let outer = std::mem::replace(&mut self.levels[x.0], l);
            self.outer.push(outer);
        }
        self.depth += all.len() as u32;
        let found = f(self);
        self.depth = depth;
        (all.iter().zip(self.outer.drain(from..))).for_each(|(x, l)| self.levels[x.0] = l);
        found
    }
}

impl El<'_, '_> {
    pub fn universe_text(&mut self, l: Level) -> E {
        closed(self.mk(Node::Type(l)))
    }

    /// The node that `make` makes of them.
    fn over_all(
        &mut self,
        pad: &mut Pad,
        all: &[E],
        make: impl FnOnce(&mut Self, &[Tm]) -> Tm,
    ) -> Tm {
        let from = pad.stack.len();
        for e in all {
            let t = self.written_out(pad, e);
            pad.stack.push(t);
        }
        let t = make(self, &pad.stack[from..]);
        pad.stack.truncate(from);
        t
    }

    pub fn written_out(&mut self, pad: &mut Pad, e: &E) -> Tm {
        self.m.deeper();
        match &**e {
            X::Var(x) => self.m.out().var(pad.depth - 1 - pad.levels[x.0]),
            X::Closed(t) => *t,
            X::At(t, ..) if self.m.terms.loose(*t) == 0 => *t,
            X::At(t, with, len) if let Some(x) = self.m.terms.var(*t) => {
                self.written_out(pad, &with[len - 1 - x as usize])
            }
            X::At(t, with, len) => {
                let mut put = vec![Tm(0); self.m.terms.loose(*t) as usize];
                for x in self.m.free(*t, false) {
                    put[x as usize] = self.written_out(pad, &with[len - 1 - x as usize]);
                }
                let (len, depth) = (*len as u32, pad.depth);
                let given =
                    |_: &mut antt_values::Machine, l: u32| Some(put[(len - 1 - l) as usize]);
                (self.m.moved_by(*t, [len, depth, 0], &given))
                    .expect("a variable of the term was given no value")
            }
            X::App(f, args) => {
                let f = self.written_out(pad, f);
                self.over_all(pad, args, |el, args| el.m.out().app(f, args))
            }
            X::Pi(x, a, b) => {
                let (a, b) = (
                    self.written_out(pad, a),
                    pad.under(&[*x], |pad| self.written_out(pad, b)),
                );
                self.m.out().pi(x.1, a, b)
            }
            X::Lam(x, b) => {
                let b = pad.under(&[*x], |pad| self.written_out(pad, b));
                self.m.out().lam(x.1, Binder::Term, b)
            }
            X::Let(x, a, t, b) => {
                let (a, t) = (self.written_out(pad, a), self.written_out(pad, t));
                let b = pad.under(&[*x], |pad| self.written_out(pad, b));
                self.m.out().let_in(x.1, a, t, b)
            }
            X::Con(c, fields) => {
                self.over_all(pad, fields, |el, fields| el.mk(Node::Con(*c, fields)))
            }
            X::Tuple(parts) => {
                let labels = self.positions(parts.len());
                self.over_all(pad, parts, |el, parts| el.mk(Node::Rec(labels, parts)))
            }
            X::Times(tele) => {
                let (mut parts, depth) = (Vec::new(), pad.depth);
                for (x, a) in tele {
                    parts.push(self.written_out(pad, a));
                    (pad.levels[x.0], pad.depth) = (pad.depth, pad.depth + 1);
                }
                pad.depth = depth;
                let labels = self.positions(parts.len());
                self.mk(Node::RecTy(labels, &parts))
            }
            X::Proj(r, k) => {
                let (r, label) = (self.written_out(pad, r), self.m.out().position(*k));
                self.mk(Node::Proj(r, label))
            }
            X::Cube(dims, body) => {
                let body = pad.under(dims, |pad| self.written_out(pad, body));
                (dims.iter().rev()).fold(body, |t, i| self.m.out().named(Node::ExtLam(t), &[i.1]))
            }
            X::On(p, dims) => {
                let p = self.written_out(pad, p);
                self.over_all(pad, dims, |el, dims| el.mk(Node::ExtApp(p, dims)))
            }
            X::Path(a, x, y) => {
                let i = pad.fresh(self.m.name("x"));
                let [a, x, y] = pad.under(&[i], |pad| [a, x, y].map(|e| self.written_out(pad, e)));
                let [it, zero, one] = [Node::Var(0), Node::Zero, Node::One].map(|n| self.mk(n));
                let faces = [
                    [self.mk(Node::Eq(it, zero)), x],
                    [self.mk(Node::Eq(it, one)), y],
                ];
                self.m.out().named(Node::Ext(1, a, &faces), &[i.1])
            }
        }
    }
}
