// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! When a call meets its expected type: before the first argument that needs it (s4 §4.5).

use crate::call::Infers;
use crate::fit::{At, Call};
use crate::{Cx, El};
use antt_tree::syntax::{ArgKind, LamBinder, List, Tm as Text, TmId};
use antt_values::cube::FIELDS;
use antt_values::{BitSet, Kind, Node, Open, Tm, Val, View};

/// Whether an argument asks for the expected type before it is checked.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Needs {
    No,
    /// it asks, and bars no later argument if the telescope cannot be gone through
    Early,
    Yes,
}

/// A text, the first free level there, and its type.
type Part = (u32, TmId, Val);

fn later(work: &mut Vec<Part>, it: Part) -> Needs {
    work.push(it);
    Needs::No
}

fn needs(it: bool) -> Needs {
    if it { Needs::Yes } else { Needs::No }
}

impl El<'_, '_> {
    /// How much the argument `e` at place `p` asks for the expected type.
    pub fn asks(&mut self, cx: Cx, c: &mut Call, p: usize, e: TmId) -> Needs {
        let dom = self.slot(c, p).dom;
        let lacks = self.lacks_a_place(c, p, dom);
        let entered = self.is_plain(dom) || matches!(self.m.node(dom), Node::Sub(..));
        if !lacks && self.nothing_open() || !entered {
            return Needs::No;
        }
        match self.tree[self.head_and_args(e).0] {
            _ if self.holds_a_call(e) => {}
            Text::Var(_) | Text::Proj(..) | Text::ProjN(..) | Text::Blank => return Needs::No,
            Text::Where(_) | Text::Sibling(_) | Text::Derived { .. } => return Needs::No,
            Text::Con(cons) if self.is_plain_con(cons) => return Needs::No,
            Text::Global(..) | Text::FromOutside(_) if !self.will_look_ahead(e) => {
                return Needs::No;
            }
            Text::Global(..) | Text::FromOutside(_) if lacks => return Needs::Early,
            _ => {}
        }
        self.with_unknowns(cx, c, p, |el, ty| el.needs_its_type(cx.depth(), e, ty))
    }

    /// Where a walk from this place on needs the value of an explicit argument, or meets a dimension or a face.
    pub fn stop_of_walk(&mut self, c: &mut Call, from: usize) -> Option<usize> {
        let (mut named, mut walked) = c
            .walked
            .take()
            .unwrap_or_else(|| (self.m.variables_below(c.cod, c.len), BitSet::NONE));
        let explicit = |el: &Self, p| {
            let slot = el.slot(c, p);
            !slot.by_name && matches!(slot.is, At::Text(_) | At::Blank(_) | At::Have(..))
        };
        for p in from..c.len {
            if !walked.has(p) && !explicit(self, p) {
                self.note_places([p, c.len], self.slot(c, p).dom, &mut named);
                walked.add(p);
            }
        }
        let stop = (from..c.len).find(|&p| {
            !self.is_a_term(self.slot(c, p).dom) || explicit(self, p) && named.has(c.index(p))
        });
        c.walked = Some((named, walked));
        stop
    }

    fn needs_its_type(&mut self, depth: u32, e: TmId, ty: Val) -> Needs {
        let (mut work, mut asks) = (vec![(depth, e, ty)], Needs::No);
        while let Some(next) = work.pop().filter(|_| asks < Needs::Yes) {
            asks = asks.max(self.needs_here(next, &mut work));
        }
        asks
    }

    /// What its own form asks; its parts go to `work`.
    fn needs_here(&mut self, (depth, e, ty): Part, work: &mut Vec<Part>) -> Needs {
        if self.m.open_in(ty) != Open::Terms {
            return Needs::No;
        }
        self.m.meter.walk(1);
        let ty = self.m.former(ty);
        let open = self.m.blocker(ty).is_some();
        match self.tree[e] {
            _ if let View::Sub(base, ..) = self.m.view(ty) => later(work, (depth, e, base)),
            _ if self.partial(ty).is_some() => Needs::No,
            Text::Let { body, .. } | Text::RecordUpdate(body, _) => later(work, (depth, body, ty)),
            Text::Lam(binders, body) => self.lambda_needs(binders, (depth, body, ty), work),
            Text::Tuple(_) | Text::RecordLit(_) if open => Needs::Yes,
            Text::Tuple(parts) => {
                let parts = Vec::from_iter(self.tree[parts].iter().map(|&part| Some(part)));
                self.parts_need(depth, &parts, (ty, FIELDS), work)
            }
            Text::RecordLit(fields) if self.m.record_fields(ty).is_some() => {
                let labels = self.m.terms.labels(self.m.labels(ty));
                let written = |&l| {
                    let found = self.tree[fields].iter().find(|f| self.name(f.0.name) == l);
                    found.map(|f| f.1)
                };
                let parts = Vec::from_iter(labels.iter().map(written));
                self.parts_need(depth, &parts, (ty, FIELDS), work)
            }
            Text::Hole { .. } | Text::End(_) | Text::Numeral(_) | Text::Text(_) => needs(open),
            Text::Elim { .. }
            | Text::Sys(_)
            | Text::Hcom { .. }
            | Text::Vin(_)
            | Text::Call(_)
            | Text::Unfold(..) => Needs::Yes,
            Text::Section(h, _) if let Text::Con(cons) = self.tree[h] => {
                needs(!self.is_plain_con(cons) && self.ends_open(depth, ty))
            }
            _ => match self.head_and_args(e) {
                (h, _) if matches!(self.tree[h], Text::Con(cons) if self.is_plain_con(cons)) => {
                    Needs::No
                }
                (h, args) if let Text::Con(cons) = self.tree[h] => {
                    match self.fields_written(cons, args, ty) {
                        Some((at, parts)) => self.parts_need(depth, &parts, (ty, at), work),
                        None => needs(self.ends_open(depth, ty)),
                    }
                }
                _ if self.will_look_ahead(e) || self.holds_a_call(e) => Needs::Early,
                _ => Needs::No,
            },
        }
    }

    fn ends_open(&mut self, mut depth: u32, mut ty: Val) -> bool {
        while let View::Pi(..) = self.m.view(ty) {
            let dom = self.m.pi_dom(ty);
            let x = self.m.fresh_variable(depth, dom).1;
            let cod = self.m.pi_cod(ty, x);
            (ty, depth) = (self.m.former(cod), depth + 1);
        }
        self.m.blocker(ty).is_some()
    }

    fn lambda_needs(
        &mut self,
        binders: List<LamBinder>,
        (mut depth, body, mut ty): Part,
        work: &mut Vec<Part>,
    ) -> Needs {
        let count = |b: &LamBinder| {
            if let LamBinder::Typed(xs, _) = b {
                xs.len()
            } else {
                1
            }
        };
        let each = |b| std::iter::repeat_n(b, count(b));
        let (mut all, mut asks) = (self.tree[binders].iter().flat_map(each), Needs::No);
        while let Some(binder) = all.next() {
            let next = match self.m.view(ty) {
                View::Pi(dom, _) if !matches!(self.m.node(dom), Node::PrfSort(_)) => {
                    let dom = self.m.pi_dom(ty);
                    let form = self.m.former(dom);
                    if self.m.blocker(form).is_some() {
                        match binder {
                            LamBinder::Pattern(..) => return Needs::Yes,
                            _ if self.m.kind(form) == Kind::Elim => asks = Needs::Early,
                            _ => {}
                        }
                    }
                    let x = self.m.fresh_variable(depth, dom).1;
                    depth += 1;
                    self.m.pi_cod(ty, x)
                }
                View::Ext(n, ..) => {
                    let dims = self.m.new_dims(depth, ty);
                    (1..n).for_each(|_| _ = all.next());
                    depth += n;
                    self.m.family(ty, dims)
                }
                _ => return asks.max(needs(self.m.blocker(ty).is_some())),
            };
            ty = self.m.former(next);
        }
        work.push((depth, body, ty));
        asks
    }

    /// The written parts at the entries of a telescope of the type, the earlier entries being variables.
    fn parts_need(
        &mut self,
        depth: u32,
        parts: &[Option<TmId>],
        (ty, which): (Val, u32),
        work: &mut Vec<Part>,
    ) -> Needs {
        if which == FIELDS && self.m.record_fields(ty).is_none() {
            return Needs::No;
        }
        let (len, mut earlier, from) = (self.m.tele(ty, which).len(), Vec::new(), work.len());
        for (k, part) in parts.iter().enumerate().take(len) {
            let entry = self.m.entry_type(ty, which, k, |_, j| earlier[j]);
            earlier.push(self.m.fresh_variable(depth + k as u32, entry).1);
            work.extend(part.map(|part| (depth + len as u32, part, entry)));
        }
        work[from..].reverse();
        Needs::No
    }

    /// Whether a tactic is called in the text.
    pub fn holds_a_call(&mut self, e: TmId) -> bool {
        let tree = self.tree;
        if tree.calls() == 0 {
            return false;
        }
        self.calls.holds_a_call.resize(tree.tms(), None);
        if let Some(known) = self.calls.holds_a_call[e.ix()] {
            return known;
        }
        self.m.meter.probe();
        let mut found = matches!(tree[e], Text::Call(_));
        tree.kids(e, |k| found = found || self.holds_a_call(k));
        *self.calls.holds_a_call[e.ix()].insert(found)
    }

    /// Whether the application meets its expected type before its arguments, by the text and the declared type of its head.
    fn will_look_ahead(&mut self, e: TmId) -> bool {
        self.calls.ahead.resize(self.tree.tms(), None);
        if let Some(known) = self.calls.ahead[e.ix()] {
            return known;
        }
        self.m.meter.probe();
        let found = self.looks_ahead_as_declared(e);
        *self.calls.ahead[e.ix()].insert(found)
    }

    fn looks_ahead_as_declared(&mut self, e: TmId) -> bool {
        let (h, args) = self.head_and_args(e);
        let Some((mut ty, mut skeleton)) = self.declared_type(h) else {
            return false;
        };
        // the omitted implicit arguments that nothing has settled, as indices
        let (mut open, mut args) = (BitSet::NONE, self.tree[args].iter().peekable());
        args.next_if(|a| matches!(a.kind, ArgKind::Levels(_)));
        while let Node::Pi(dom, cod) = self.m.node(ty) {
            let (place, next) = self.place(skeleton);
            let mut omitted = false;
            match (place, args.peek().map(|a| a.kind)) {
                (Some(it), Some(ArgKind::Named(label, _)))
                    if self.name(label.label.name) == it.name =>
                {
                    args.next();
                }
                (Some(_), _) => omitted = true,
                (None, Some(ArgKind::Explicit(a))) => {
                    if self.needs_as_written(a, (dom, 0), &open) {
                        return true;
                    }
                    if self.infers(a) == Infers::Yes {
                        open = open.less(&self.m.variables_among(dom, 0, &open));
                    }
                    args.next();
                }
                _ => return false,
            }
            (ty, skeleton, open) = (cod, next, open.up(1));
            if omitted {
                open.add(0);
            }
        }
        false
    }

    /// The type stands under so many binders more than `open` counts.
    fn needs_as_written(&mut self, e: TmId, (ty, under): (Tm, u32), open: &BitSet) -> bool {
        self.m.meter.probe();
        let terms = self.m.terms;
        if !self.m.names_among_from(ty, under, open, 0) {
            return false;
        }
        let headed = |t, under| {
            let head = terms.var(terms.head_of(t));
            (head.and_then(|x| x.checked_sub(under))).is_some_and(|x| open.has(x as usize))
        };
        let ends_open = || {
            let (mut ty, mut under) = (ty, under);
            while let Node::Pi(_, cod) = terms.node(ty) {
                (ty, under) = (cod, under + 1);
            }
            headed(ty, under)
        };
        match (self.tree[e], terms.node(ty)) {
            (Text::Let { body, .. }, _) => self.needs_as_written(body, (ty, under), open),
            (Text::Lam(binders, body), _) => {
                let (mut ty, mut under) = (ty, under);
                for binder in &self.tree[binders] {
                    let count = if let LamBinder::Typed(xs, _) = binder {
                        xs.len()
                    } else {
                        1
                    };
                    for _ in 0..count {
                        let Node::Pi(dom, cod) = terms.node(ty) else {
                            return headed(ty, under);
                        };
                        if matches!(binder, LamBinder::Pattern(..)) && headed(dom, under) {
                            return true;
                        }
                        (ty, under) = (cod, under + 1);
                    }
                }
                self.needs_as_written(body, (ty, under), open)
            }
            (Text::Section(h, _), _) if let Text::Con(cons) = self.tree[h] => {
                !self.is_plain_con(cons) && ends_open()
            }
            (Text::Tuple(parts), Node::RecTy(_, fields)) => {
                (self.tree[parts].iter().zip(fields).zip(0..)).any(|((&part, &field), k)| {
                    self.needs_as_written(part, (field, under + k), open)
                })
            }
            (
                Text::Tuple(_)
                | Text::RecordLit(_)
                | Text::Hole { .. }
                | Text::End(_)
                | Text::Numeral(_)
                | Text::Text(_),
                _,
            ) => headed(ty, under),
            (
                Text::Elim { .. }
                | Text::Sys(_)
                | Text::Hcom { .. }
                | Text::Vin(_)
                | Text::Call(_)
                | Text::Unfold(..),
                _,
            ) => true,
            _ => match self.tree[self.head_and_args(e).0] {
                Text::Con(cons) => !self.is_plain_con(cons) && ends_open(),
                _ => self.will_look_ahead(e),
            },
        }
    }
}
