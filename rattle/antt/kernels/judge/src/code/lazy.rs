// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code that makes values of what is not forced here: as close.rs `later` does.

use super::*;
use crate::close::LIGHT;

impl Lowering<'_, '_> {
    /// An argument of a recursion that applies a hypothesis would, as a thunk, be a new key at each call.
    pub(super) fn unroll(&mut self, b: B, on: B) {
        self.m.meter.probe();
        if let Bind::Term(t, scope) = self.get(b)
            && self.at.fuel > 0
            && let Some((f, args)) = self.m.terms.app(t)
            && args.len() <= MOST
            && let Some(x) = self.m.terms.var(f)
            && let f = self.var(scope, x)
            && let Bind::Hyp {
                cases, con, field, ..
            } = self.get(f)
            && let row = self.m.con_row(con)
            && row.plain.is_some()
        {
            let args = self.of_terms(args, scope);
            args.iter().for_each(|&arg| self.unroll(arg, on));
            let xs = self.values([vec![cases.0, field], args].concat());
            let word = u64::from(row.sort) | u64::from(self.value(on)) << 32;
            let x = self.make(UNROLL, xs.len() as u32, &[word], &xs);
            self.set(b, at(x, Is::Lazy));
            self.sure = false;
        }
    }

    /// As parts of objects and keys.
    pub(super) fn values(&mut self, all: Vec<B>) -> Vec<X> {
        let part = |b| match (self.value(b), self.get(b)) {
            (_, Bind::At(.., came)) => self.taken(came),
            (x, _) => x,
        };
        all.into_iter().map(part).collect()
    }

    /// An operand of this path.
    fn taken(&self, x: X) -> X {
        assert!(x & 1 == 0 || x / 4 % MOST_SLOTS < self.at.depth);
        x
    }

    /// Code that makes the variable's value, if it is not made yet.
    pub(super) fn value(&mut self, b: B) -> X {
        self.m.meter.probe();
        let known = self.get(b);
        let (x, is) = match known {
            Bind::At(x, ..) | Bind::Hyp { made: x @ 1.., .. } => return self.taken(x),
            Bind::Const(v) => return self.constant(v),
            Bind::Term(t, scope) => (
                self.delay(t, scope),
                if is_closure(self.m.terms, t) {
                    Is::Head
                } else {
                    Is::Lazy
                },
            ),
            Bind::Con(c, fields) => {
                let xs = self.values(self.listed(fields));
                let x = if let Some(fields) = self.all_constant(&xs) {
                    let v = self.m.con(c, fields);
                    self.constant(v)
                } else if c.0 == self.m.zero.0 + 1 {
                    self.make(SUC, xs[0], &[c.0.into()], &[])
                } else {
                    self.object(Kind::Con, c.0, 0, &xs)
                };
                (x, Is::Head)
            }
            Bind::Rec(labels, fields) => {
                let xs = self.values(self.listed(fields));
                (self.object(Kind::Rec, labels.0, 0, &xs), Is::Head)
            }
            Bind::Hyp {
                cases,
                whole,
                con,
                field,
                k,
                ..
            } => {
                let (rec, own, cases) = (self.rec(con, k), cases, u64::from(self.value(cases.0)));
                let made = if rec.doms == 0 && rec.indices.is_empty() {
                    let field = self.values(vec![field])[0];
                    self.make(HYP, field, &[cases | u64::from(rec.sort) << 32], &[])
                } else {
                    let whole = self.value(whole);
                    self.make(HYP_OF, whole, &[cases | u64::from(k) << 32], &[])
                };
                let cases = own;
                self.set(
                    b,
                    Bind::Hyp {
                        cases,
                        whole,
                        con,
                        field,
                        k,
                        made,
                    },
                );
                return made;
            }
        };
        let made = match x & 1 {
            0 => Bind::Const(self.named(x)),
            _ => at(x, is),
        };
        self.set(b, made);
        x
    }

    pub(super) fn free_values(&mut self, t: Tm, scope: Scope) -> (Lenv, Vec<X>) {
        let vars = Vec::from_iter(self.m.free(t, false).map(|x| self.var(scope, x)));
        (
            Machine::trim(scope.lv, self.m.terms.flags(t)),
            self.values(vars),
        )
    }

    pub(super) fn close(&mut self, kind: Kind, t: Tm, scope: Scope) -> X {
        let (lv, xs) = self.free_values(t, scope);
        let own = if self.m.terms.flags(t) & READS != 0 {
            SYM
        } else {
            0
        };
        let xs = [vec![self.constant(lv.word())], xs].concat();
        self.object(kind, t.0, own, &xs)
    }

    pub(super) fn tree(&mut self, t: Tm, scope: Scope, how: u64) -> X {
        let (lv, xs) = self.free_values(t, scope);
        self.make(
            TREE,
            xs.len() as u32,
            &[u64::from(t.0) | how << 32, lv.word().0],
            &xs,
        )
    }

    pub(super) fn fold(&mut self, d: DefId, lv: Lenv, args: Vec<B>) -> X {
        self.fold_as(d, lv, args, d)
    }

    /// `known`: if that is an operation, the call comes to it at its last two arguments.
    fn fold_as(&mut self, d: DefId, lv: Lenv, args: Vec<B>, known: DefId) -> X {
        let (xs, op) = (self.values(args.clone()), self.m.def_row(known).op);
        if let Some(args) = self.all_constant(&xs) {
            let from = self.m.sp;
            self.m.raise_sp(from + args.len());
            let v = self.m.call(d, lv, args);
            self.m.sp = from;
            return self.constant(v);
        }
        if let (1..LOG2, &[.., x, y]) = (op, &args[..])
            && self.m.reads.has(Read::Native, known.0)
        {
            let (x, y) = (self.value(x), self.value(y));
            let (to, past) = (self.at.depth.into(), 5 + xs.len().div_ceil(2) as u64);
            let word = u64::from(y) | (SOON | past << 8) << 32;
            self.emit(NATIVE + u64::from(op), to, x, &[word], &[]);
        }
        self.make(FOLD, xs.len() as u32, &[d.0.into(), lv.word().0], &xs)
    }

    /// As `later`.
    pub(super) fn delay(&mut self, t: Tm, scope: Scope) -> X {
        self.m.meter.probe();
        let terms = self.m.terms;
        let light = terms.weight(t) <= LIGHT && self.at.depth <= MANY_SLOTS && self.at.fuel > 0;
        self.at.fuel = self.at.fuel.saturating_sub(1);
        match terms.node(t) {
            Node::Var(x) => {
                let b = self.var(scope, x);
                self.values(vec![b])[0]
            }
            _ if terms.closed(t) && terms.flags(t) & DIM == 0 => {
                let v = self.m.later(
                    Env {
                        top: self.m.sp,
                        lv: scope.lv,
                    },
                    t,
                );
                self.constant(v)
            }
            Node::Lam(..) => self.close(Kind::Clo, t, scope),
            Node::Pi(..) => self.close(Kind::Pi, t, scope),
            Node::RecTy(..) => self.close(Kind::RecTy, t, scope),
            Node::App(..) if is_closure(terms, t) => self.close(Kind::Cases, t, scope),
            Node::Con(c, xs) if light => {
                let fields = self.of_terms(xs, scope);
                let fields = self.list(fields);
                let b = self.fresh(Bind::Con(c, fields));
                self.value(b)
            }
            Node::Rec(labels, xs) if light => {
                let fields = self.of_terms(xs, scope);
                let fields = self.list(fields);
                let b = self.fresh(Bind::Rec(labels, fields));
                self.value(b)
            }
            Node::The(_, x) => self.delay(x, scope),
            Node::App(f, _) if let Some(x) = terms.var(f) => {
                let f = self.var(scope, x);
                match self.get(f) {
                    Bind::Term(u, _) if is_closure(terms, u) => self.close(Kind::Thunk, t, scope),
                    Bind::Hyp { .. } => self.close(Kind::Thunk, t, scope),
                    _ => {
                        let k = self.m.place(t, x);
                        self.tree(t, scope, LATER + 1 + u64::from(k))
                    }
                }
            }
            Node::App(f, xs) if light => match terms.node(f) {
                Node::Def(d, ls) => {
                    let (lv, args) = (self.m.lenv_of(scope.lv, f, ls), self.of_terms(xs, scope));
                    let (takes, mut known) = (self.m.def_row(d).takes.into(), d);
                    // a call that is known to give an operation, as a method of an instance does
                    if self.m.reads.has(Read::Body, d.0)
                        && args.len() == takes + 2
                        && args[..takes].iter().all(|&b| self.is_closed(b))
                    {
                        let f = self.fold(d, lv, args[..takes].to_vec());
                        if let Some(f) = self.m.at_hand(self.named(f))
                            && f.tag() == Tag::Ne
                            && self.m.header(f) == Header::new(Kind::Rigid, 1, self.m.aux(f))
                        {
                            known = DefId(self.m.aux(f));
                        }
                    }
                    self.fold_as(d, lv, args, known)
                }
                Node::Data(..) | Node::Record(..) | Node::Elim(..) => self.tree(t, scope, EVAL),
                _ => self.close(Kind::Thunk, t, scope),
            },
            Node::Proj(r, label) if let Some(x) = terms.var(r) => {
                let r = self.var(scope, x);
                if let Bind::Term(..) = self.get(r) {
                    self.value(r);
                }
                if let Some(field) = self.field(r, label) {
                    return self.values(vec![field])[0];
                }
                let x = self.value(r);
                self.make(PICK, x, &[label.0.into(), 0], &[])
            }
            Node::App(f, _) if matches!(terms.node(f), Node::Elim(..)) => {
                self.tree(t, scope, LATER)
            }
            Node::Let(..) | Node::Proj(..) => self.close(Kind::Thunk, t, scope),
            node if runs(node) && terms.weight(t) > LIGHT => self.close(Kind::Thunk, t, scope),
            _ => self.tree(t, scope, LATER),
        }
    }
}
