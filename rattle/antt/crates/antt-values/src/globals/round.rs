// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The round trip: what the source has kept of an item that this task has put is held to the terms that were put.

use super::need::Late;
use super::*;
use crate::hash::Set;
use crate::limit::want;
use crate::load::CUT;
use crate::machine::Machine;
use crate::term::{Levels, Name, Node, Tm};
use crate::write::{ConOf, FieldOf, Named};

type Seen = Set<(Tm, Tm)>;

impl Machine<'_> {
    /// `stated`: how many levels, the rank, the kind on the wire and the type, if they are to be held.
    pub fn definition_is_kept(
        &mut self,
        outer: u32,
        stated: Option<(u32, u128, u8, Tm)>,
        mut body: Option<Tm>,
    ) -> bool {
        self.at_no_charge(|m, _| {
            let kept = m.asking(|m, s| {
                if let Some((levels, rank, kind, ty)) = stated {
                    m.holds_read(s.item(0, outer), |m, nodes, r| {
                        let its = (r.parameters()?, r.wide()?, r.u8()?);
                        // (a long body comes late)
                        want((its.0, its.1, its.2 % 5) == (levels, rank, kind), CUT.0)?;
                        want(nodes.is(m, nodes.root(r)?, ty, false), CUT.0)?;
                        match body.take_if(|_| its.2 == 0) {
                            Some(put) => want(nodes.is(m, nodes.root(r)?, put, false), CUT.0),
                            None => Ok(()),
                        }
                    })?;
                }
                match body.map(|put| (put, s.late(outer))) {
                    None => Ok(()),
                    Some((put, Late::Given(part))) => m.holds_read(part, |m, nodes, r| {
                        want(nodes.is(m, nodes.root(r)?, put, false), CUT.0)
                    }),
                    Some(_) => Err(CUT),
                }
            });
            kept.is_ok()
        })
    }

    /// As far as the texts show. Nothing but the round trip goes by it, so no read is noted.
    pub fn ends_in_a_path(&mut self, mut ty: Tm) -> bool {
        let mut names = 0..4;
        loop {
            ty = match self.node(ty) {
                Node::Ext(..) => return true,
                Node::Pi(_, it) | Node::Let(_, _, it) | Node::Lam(_, it) | Node::The(_, it) => it,
                Node::App(it, _) => it,
                Node::Def(d, _) if names.next().is_some() => match self.def(d).body {
                    Body::Defined(it) => it,
                    _ => return false,
                },
                _ => return false,
            }
        }
    }

    pub fn symbol_is_kept(&mut self, outer: u32, rank: u128, bound: Tm) -> bool {
        self.definition_is_kept(outer, Some((0, rank, 3, bound)), None)
    }

    pub fn data_is_kept(
        &mut self,
        outer: u32,
        (levels, universe): (u32, Level),
        params: &Named,
        sorts: &[Named],
        cons: &[ConOf],
    ) -> bool {
        let d = self.data_id(outer);
        let it = self.data(d);
        self.at_no_charge(|m, seen| {
            let con = |m: &mut Self, seen: &mut Seen, (put, kept): (&ConOf, &Con)| {
                let field = |m: &mut Self, seen: &mut Seen, both| match both {
                    (&FieldOf::Ext(_, put), &Field::Ext(kept)) => m.is_written_so(put, kept, seen),
                    (
                        FieldOf::Rec(_, over, of, at),
                        Field::Rec {
                            doms,
                            names,
                            sort,
                            indices,
                        },
                    ) => {
                        of == sort
                            && m.is_that_telescope(over, (names, doms), seen)
                            && m.are_written_so(at, indices, seen)
                    }
                    _ => false,
                };
                let name = |it: &FieldOf| match *it {
                    FieldOf::Ext(x, _) | FieldOf::Rec(x, ..) => x,
                };
                let names = put.fields.iter().map(name).chain(put.dims.iter().copied());
                (put.sort, put.fields.len()) == (kept.sort, kept.fields.len())
                    && m.are_named_so(&Vec::from_iter(names), &kept.names)
                    && (put.fields.iter().zip(&kept.fields)).all(|both| field(m, seen, both))
                    && m.are_written_so(&put.indices, &kept.indices, seen)
                    && m.are_written_so(
                        put.boundary.as_flattened(),
                        kept.boundary.as_flattened(),
                        seen,
                    )
            };
            (levels, universe) == (it.levels, it.universe)
                && (sorts.len(), cons.len()) == (it.sorts.len(), it.cons.len())
                && m.is_that_telescope(params, (&it.names, &it.params), seen)
                && (sorts.iter().zip(&it.sorts))
                    .all(|(put, kept)| m.is_that_telescope(put, (&kept.names, &kept.indices), seen))
                && cons.iter().zip(&it.cons).all(|both| con(m, seen, both))
        })
    }

    pub fn record_is_kept(
        &mut self,
        outer: u32,
        (levels, universe): (u32, Level),
        params: &Named,
        fields: &Named,
    ) -> bool {
        let r = self.record_id(outer);
        let it = self.record(r);
        let labels = self.terms.labels(it.labels);
        self.at_no_charge(|m, seen| {
            (levels, universe) == (it.levels, it.universe)
                && m.is_that_telescope(params, (&it.names, &it.params), seen)
                && m.is_that_telescope(fields, (labels, &it.fields), seen)
        })
    }

    fn at_no_charge(&mut self, work: impl FnOnce(&mut Self, &mut Seen) -> bool) -> bool {
        let (beside, asked) = (self.meter.for_nothing(), self.pen.asked_so_far());
        let meter = std::mem::replace(&mut self.meter, beside);
        let done = self.catch(|m| work(m, &mut Seen::default()));
        self.meter = meter;
        self.pen.asked_no_more(asked);
        done.unwrap_or_else(|stopped| stopped.go_on())
    }

    fn is_that_telescope(
        &mut self,
        put: &Named,
        (names, types): (&[Name], &[Tm]),
        seen: &mut Seen,
    ) -> bool {
        let (xs, ts): (Vec<_>, Vec<_>) = put.iter().copied().unzip();
        self.are_named_so(&xs, names) && self.are_written_so(&ts, types, seen)
    }

    fn are_named_so(&self, put: &[Name], kept: &[Name]) -> bool {
        let unnamed = |x: Name| x == Name(0) || self.terms.spelling(x).eq(*b"_");
        put.len() == kept.len()
            && (put.iter().zip(kept)).all(|(&x, &y)| x == y || unnamed(x) && unnamed(y))
    }

    fn are_written_so(&mut self, put: &[Tm], kept: &[Tm], seen: &mut Seen) -> bool {
        put.len() == kept.len()
            && (put.iter().zip(kept)).all(|(&a, &b)| self.is_written_so(a, b, seen))
    }

    /// Without what the wire has no form for at its root, and with no introduction under an elimination there.
    pub(super) fn as_on_the_wire(&mut self, t: Tm, plain: bool) -> Tm {
        self.meter.probe();
        let next = match self.node(t) {
            Node::Both(first, _) => first,
            Node::Moved(inner, with) => self.instantiate(inner, with),
            Node::App(f, args) if let Node::Both(..) | Node::Moved(..) = self.node(f) => {
                let f = self.as_on_the_wire(f, false);
                self.out().app(f, args)
            }
            _ if plain || self.terms.eliminated(t).is_none() => t,
            _ => self.without_redex(t),
        };
        if next == t {
            t
        } else {
            self.as_on_the_wire(next, false)
        }
    }

    fn is_written_so(&mut self, put: Tm, kept: Tm, seen: &mut Seen) -> bool {
        self.meter.probe();
        if put == kept || !seen.insert((put, kept)) {
            return true;
        }
        let (put, terms) = (self.as_on_the_wire(put, false), self.terms);
        let levels = |l: Levels, m: Levels| terms.levels(l) == terms.levels(m);
        let item = |id: u32| self.outer_id(id).1;
        let con = |c| (item(self.con_place(c).0.0), self.con_place(c).1);
        let alike = match (terms.node(put), terms.node(kept)) {
            (Node::Var(x), Node::Var(y)) => x == y,
            (Node::Type(l), Node::Type(m)) => l == m,
            (Node::Def(d, l), Node::Def(e, m)) => item(d.0) == item(e.0) && levels(l, m),
            (Node::Record(d, l), Node::Record(e, m)) => d == e && levels(l, m),
            (Node::Data(d, s, l), Node::Data(e, r, m))
            | (Node::Elim(d, s, l, ..), Node::Elim(e, r, m, ..)) => {
                (item(d.0), s) == (item(e.0), r) && levels(l, m)
            }
            (Node::PathCon(c, l), Node::PathCon(d, m)) => con(c) == con(d) && levels(l, m),
            (Node::Con(c, _), Node::Con(d, _)) => con(c) == con(d),
            (Node::Sym(p), Node::Sym(q)) => item(p.0) == item(q.0),
            (Node::Proj(_, f), Node::Proj(_, g)) | (Node::Str(f), Node::Str(g)) => f == g,
            (Node::RecTy(l, _), Node::RecTy(m, _)) | (Node::Rec(l, _), Node::Rec(m, _)) => {
                terms.labels(l) == terms.labels(m)
            }
            (Node::Nat(n), Node::Nat(m)) => n == m,
            (Node::Big(n), Node::Big(m)) => n == m,
            (Node::Char(c), Node::Char(d)) => c == d,
            (Node::Ext(n, ..), Node::Ext(m, ..)) => n == m,
            (Node::Lam(crate::term::Binder::Proof(_), _), _) => terms.tag(put) == terms.tag(kept),
            _ => {
                terms.tag(put) == terms.tag(kept)
                    && self.are_named_so(&[terms.binder(put)], &[terms.binder(kept)])
            }
        };
        let [xs, ys] = [put, kept].map(|t| terms.dimensions(t));
        alike
            && (xs.is_empty() || self.are_named_so(xs, ys))
            && self.are_written_so(terms.children(put), terms.children(kept), seen)
    }
}
