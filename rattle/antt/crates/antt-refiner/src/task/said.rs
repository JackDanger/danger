// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a tactic's refusal or note shows, as the group tells it.

use super::hand::Closed;
use super::{Handed, Met};
use crate::told::sym;
use crate::wait::Role;
use crate::{Called, El};
use antt_tree::call::{Datum, Parts};
use antt_tree::finding::{BlankOrigin, Thing};
use antt_values::{Binder, Map, Name, Node, Tm};

use std::cell::RefCell;

type Fields = [(String, Datum)];

fn field<'a>(all: &'a Fields, name: &str) -> Option<&'a Datum> {
    all.iter().find(|it| it.0 == name).map(|it| &it.1)
}

/// Each datum that holds a term, the inner ones first.
fn each(it: &mut Datum, f: &mut dyn FnMut(&mut Datum)) {
    let mut todo = vec![it];
    while let Some(it) = todo.pop() {
        match it {
            Datum::List(all) => todo.extend(all.iter_mut().rev()),
            Datum::Row(all) | Datum::Form(_, all) | Datum::No(_, _, all) => {
                todo.extend(all.iter_mut().rev().map(|it| &mut it.1))
            }
            Datum::Clipped(it, _) | Datum::Open(it, _) => todo.push(it),
            _ => f(it),
        }
    }
}

struct Showing<'p> {
    met: &'p Met,
    handed: &'p Handed,
    terms: Map<u32, Tm>,
    /// what is shown for each of the task's own blanks
    blanks: Vec<Tm>,
    levels: Vec<u32>,
    /// the binders beneath which a term was last shown, each with the context inside it
    bound: RefCell<Vec<((String, u32), crate::Cx)>>,
}

impl El<'_, '_> {
    /// `root` under the binders, in the call's context with those bound.
    fn beneath_its_binders(
        &mut self,
        s: &Showing,
        root: u32,
        binders: &[(String, u32)],
    ) -> (crate::Cx, Tm) {
        let (first, star) = (s.handed.open.len() as u32, self.mk(Node::Star));
        let t = (binders.iter()).fold(s.terms[&root], |t, _| {
            self.m.out().lam(Name(0), Binder::Term, t)
        });
        let tele =
            (binders.iter().rev()).fold(star, |t, it| self.m.out().pi(Name(0), s.terms[&it.1], t));
        let [mut t, mut tele] = [t, tele].map(|t| {
            let count = s.blanks.len() as u32;
            let t = self.m.shift(t, count);
            let t = self.m.rewrite(t, &mut |m, t, under| match m.node(t) {
                Node::Blank(id) if id.0 >= first => {
                    Some(m.out().var(under + count - 1 - (id.0 - first)))
                }
                _ => (!m.terms.hole(t)).then_some(t),
            });
            self.back_in_context(s.handed, &s.levels, &s.blanks, t)
        });
        let (mut cx, mut bound) = (s.met.cx, s.bound.borrow_mut());
        for (k, it) in binders.iter().enumerate() {
            let (Node::Lam(_, body), Node::Pi(ty, rest)) = (self.m.node(t), self.m.node(tele))
            else {
                unreachable!("as it was built")
            };
            if bound.get(k).is_none_or(|had| had.0 != *it) {
                let (name, ty) = (self.m.name(&it.0), self.eval(cx, ty));
                bound.truncate(k);
                bound.push((it.clone(), self.bind(cx, Called::Hint(name), ty).0));
            }
            (cx, t, tele) = (bound[k].1, body, rest);
        }
        (cx, t)
    }

    fn a_blank_to_show(&mut self, s: &Showing, row: &Fields) -> Tm {
        let Some(Datum::Term(ty, _)) = field(row, "ty") else {
            unreachable!("its type")
        };
        let (cx, ty) = self.beneath_its_binders(s, *ty, &[]);
        let (ty, at) = (self.eval(cx, ty), self.tree.at(s.met.e));
        let (at, what) = match (
            field(row, "own"),
            field(row, "at"),
            field(row, "head"),
            field(row, "binder"),
        ) {
            (Some(Datum::Number(_, k)), ..) => {
                let its = self.origin(s.handed.numbered(*k as u32).blank());
                (its.at, its.what)
            }
            (_, Some(Datum::Place(at)), Some(Datum::Item(head)), Some(Datum::Word(binder))) => {
                let (head, binder, by_result) =
                    (Thing::Item(*head), sym(self.m.name(binder)), false);
                let binder = match field(row, "instance") {
                    Some(Datum::Flag(true)) => Thing::Instance(binder),
                    _ => Thing::Implicit(binder),
                };
                (
                    *at,
                    BlankOrigin::Implicit {
                        head,
                        binder,
                        by_result,
                    },
                )
            }
            (_, Some(Datum::Place(at)), ..) => (*at, BlankOrigin::Written),
            _ => (at, BlankOrigin::Written),
        };
        self.blank(cx, ty, at, what, Role::Unknown).1.tm
    }

    pub(super) fn as_told(&mut self, met: &Met, handed: &Handed, parts: &mut Parts) {
        let mut roots = Vec::new();
        let mut note = |it: &mut Datum| {
            if let Datum::Term(root, binders) | Datum::Written(root, binders) = it {
                roots.extend([*root].into_iter().chain(binders.iter().map(|it| it.1)));
            }
        };
        for (_, it) in &mut parts.fields {
            each(it, &mut |it| match it {
                Datum::Kernel(t, ty) => {
                    note(t);
                    ty.iter()
                        .for_each(|&ty| note(&mut Datum::Term(ty, Vec::new())));
                }
                it => note(it),
            });
        }
        let nodes = std::mem::take(&mut parts.nodes);
        let terms = self.m.terms_from(&nodes, &roots).unwrap_or_default();
        let (terms, blanks) = (roots.into_iter().zip(terms).collect(), Vec::new());
        let mut s = Showing {
            met,
            handed,
            terms,
            blanks,
            levels: Vec::new(),
            bound: RefCell::default(),
        };
        if let Some(k) = parts.fields.iter().position(|it| it.0 == "@levels")
            && let Datum::List(rows) = parts.fields.remove(k).1
        {
            for row in rows {
                if let Datum::Row(row) = row
                    && let [
                        (_, Datum::Item(head)),
                        (_, Datum::Place(at)),
                        (_, Datum::Number(_, k)),
                    ] = row[..]
                {
                    let it = self.level_left_out(Thing::Item(head), k as usize, at);
                    s.levels.extend(self.m.terms.atom(it).map(|it| it.0));
                }
            }
        }
        if let Some(k) = parts.fields.iter().position(|it| it.0 == "@blanks")
            && let Datum::List(rows) = parts.fields.remove(k).1
        {
            for row in rows {
                let Datum::Row(row) = row else {
                    unreachable!("a row")
                };
                let it = self.unless_it_stops(|el| el.a_blank_to_show(&s, &row));
                let it = it.unwrap_or_else(|| self.mk(Node::Star));
                s.blanks.push(it);
            }
        }
        let shown = |el: &mut Self, it: &mut Datum| match it {
            Datum::Term(root, binders) | Datum::Written(root, binders) => {
                let (t, binders) = (*root, std::mem::take(binders));
                let find = |el: &mut Self| el.beneath_its_binders(&s, t, &binders);
                *root = el.show_found(met.cx, find).0;
            }
            Datum::Level(k) => match handed.levels.get(*k as usize) {
                Some(p) => *k = p - antt_values::FIRST_BLANK,
                None => *it = Datum::Absent,
            },
            Datum::Entry(l) => {
                let x =
                    el.m.out()
                        .var(met.cx.depth() + handed.entries_past() as u32 - 1 - *l);
                let x = el.in_context(handed, &[], x);
                *it = Datum::Written(el.show_tm(met.cx, x).0, Vec::new());
            }
            _ => {}
        };
        for (_, it) in &mut parts.fields {
            each(it, &mut |it| match it {
                Datum::Kernel(t, ty) => {
                    if let (Datum::Term(_, binders), Some(ty)) = (&**t, ty) {
                        let find = |el: &mut Self| el.beneath_its_binders(&s, *ty, binders);
                        *ty = self.show_found(met.cx, find).0;
                    }
                    shown(self, t);
                }
                it => shown(self, it),
            });
        }
        let (star, term) = (self.mk(Node::Star), |it: antt_tree::finding::Shown| {
            Datum::Term(it.0, Vec::new())
        });
        let read = [
            met.stands.signature,
            met.stands.abbrev || met.stands.unfoldable,
        ];
        (parts.fields).push(("@read".into(), Datum::List(read.map(Datum::Flag).into())));
        let split =
            |it: &Closed| matches!(self.origin(it.blank()).what, BlankOrigin::Component { .. });
        let in_part = handed.own.iter().filter(|it| it.1.blanks.iter().any(split));
        let in_part = in_part.map(|it| Datum::Text(it.0)).collect();
        parts.fields.push(("@in-part".into(), Datum::List(in_part)));
        parts.fields.push(("@call".into(), Datum::Text(met.e)));
        parts
            .fields
            .push(("@here".into(), term(self.show_tm(met.cx, star))));
        (parts.fields).extend(
            met.goal
                .map(|goal| ("@goal".into(), term(self.show(met.cx, goal.ty)))),
        );
    }
}
