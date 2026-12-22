// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether what a call computes to still holds a match of its function: only then is it worth reading the call by a clause.

use super::Made;
use crate::Tc;
use antt_values::{DefId, Kind, Lenv, Map, Set, Tag, Tm, Val, View};
use std::rc::Rc;

#[derive(Default)]
pub(super) struct Left {
    /// by function, all subterms of its body and of the cases of its first match
    own: Map<DefId, Rc<Set<Tm>>>,
    /// by value and function, the answers of `holds_a_match` and, marked `true`, of `captures`
    holds: Map<(Val, DefId, bool), bool>,
    /// whether an eliminator stands in a value
    values: Map<Val, bool>,
}

impl Left {
    /// Drops what goes stale when a blank is solved.
    pub fn forgets(&mut self) {
        self.holds.retain(|it, _| !it.0.meta());
        self.values.retain(|it, _| !it.meta());
    }
}

/// A function, and its entry of `Left::own`.
type Own<'x> = (DefId, &'x Set<Tm>);

impl Tc<'_, '_> {
    /// `end`: the head form of the call with all frames over it. True also if the function recurses through a memo, or has no first match
    /// at variables.
    pub(crate) fn keeps_a_match(&mut self, call: Val, end: Val) -> bool {
        let Some(first) = self.first_match(call) else {
            return true;
        };
        let d = self.def_called(call);
        let own = self.ways.left.own.get(&d).cloned().unwrap_or_else(|| {
            let (holder, lv) = (self.holder(d).unwrap_or(d), Lenv::of(self.m.part(call, 0)));
            let cases = first.as_nat().map(|it| Tm(it as u32));
            let mut todo =
                Vec::from_iter(cases.into_iter().chain(self.m.body_text(holder, lv.held())));
            let mut all = Set::default();
            while let Some(t) = todo.pop() {
                if all.insert(t) {
                    todo.extend(self.m.terms.children(t));
                }
            }
            Rc::new(all)
        });
        self.ways.left.own.insert(d, own.clone());
        self.holds_a_match(end, (d, &own))
    }

    /// Calls that an author wrote are not opened, and nothing under a binder is run.
    fn holds_a_match(&mut self, v: Val, own: Own) -> bool {
        self.m.meter.probe();
        if let Some(&known) = self.ways.left.holds.get(&(v, own.0, false)) {
            return known;
        }
        if !self.has_an_eliminator(v) {
            return false;
        }
        self.m.deeper();
        self.spend(1);
        let form = self.as_written(v).v;
        let it = self.m.kind_of(form).is_some_and(|kind| match kind {
            // (a form of the cube may show one once it computes)
            _ if matches!(self.m.view(form), View::Kan(_) | View::Cube(_)) => true,
            Kind::Var | Kind::Blank | Kind::Big | Kind::Str => false,
            _ if kind.is_closure() || form.tag() == Tag::Lam => self.captures(form, own),
            _ => (self.m.parts(form).iter()).any(|it| self.holds_a_match(it, own)),
        });
        self.m.holds_beside(size_of::<((Val, DefId, bool), bool)>());
        self.ways.left.holds.insert((v, own.0, false), it);
        it
    }

    /// The same of a closure and what it holds, as far as that is computed already; only generated calls are opened.
    fn captures(&mut self, v: Val, own: Own) -> bool {
        self.m.meter.probe();
        let v = self.as_known(v);
        let Some(kind) = self.m.kind_of(v) else {
            return false;
        };
        if let Some(&known) = self.ways.left.holds.get(&(v, own.0, true)) {
            return known;
        }
        self.m.deeper();
        let it = match kind {
            Kind::Cases | Kind::ElimPart if self.stems_from(v, own.1) => true,
            Kind::Var | Kind::Blank | Kind::Big | Kind::Str => false,
            Kind::Call if self.made(self.def_called(v)) != Made::Text => self.holds_a_match(v, own),
            _ => (self.m.parts(v).iter()).any(|it| self.captures(it, own)),
        };
        self.m.holds_beside(size_of::<((Val, DefId, bool), bool)>());
        self.ways.left.holds.insert((v, own.0, true), it);
        it
    }

    /// Whether the text of the cases is among `own`; for an eliminator that lacks arguments, the text of its motive.
    fn stems_from(&mut self, cases: Val, own: &Set<Tm>) -> bool {
        let mut code = self.m.cases_as_written(cases);
        if self.m.kind(code) == Kind::ElimPart {
            let motive = self.m.parts(code).from(2 + self.m.params(code).len());
            code = motive
                .iter()
                .next()
                .map_or(Val::NONE, |it| self.as_known(it));
        }
        let closure = self.m.kind_of(code).is_some_and(Kind::is_closure);
        closure && own.contains(&self.m.text_in(code))
    }

    /// With nothing computed.
    fn has_an_eliminator(&mut self, v: Val) -> bool {
        self.m.meter.probe();
        let Some(kind) = self.m.kind_of(v) else {
            return false;
        };
        if let Some(&known) = self.ways.left.values.get(&v) {
            return known;
        }
        self.m.meter.walk(1);
        let it = match kind {
            Kind::Elim | Kind::Cases | Kind::ElimPart => true,
            Kind::Var | Kind::Big | Kind::Str => false,
            _ => (self.m.parts(v).iter()).any(|it| self.has_an_eliminator(it)),
        };
        self.m.holds_beside(size_of::<(Val, bool)>());
        self.ways.left.values.insert(v, it);
        it
    }
}
