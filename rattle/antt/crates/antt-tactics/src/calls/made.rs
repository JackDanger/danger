// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a definition comes from, which decides whether its calls are shown; and generated definitions as names for an eliminator's cases.

use crate::Tc;
use antt_tree::ids::Sort;
use antt_tree::names::{self, Segment};
use antt_tree::rows::Derived;
use antt_values::{DefId, Lenv, Map, Node, Set, Tm, Val};
use std::rc::Rc;

/// The kinds of definition that a reading tells apart (s4, appendix B, lists the generated ones).
#[derive(Clone, Copy, PartialEq)]
pub enum Made {
    /// bound by `where` in the declaration that is being checked
    Where,
    /// written by an author, or as good as written
    Text,
    /// a generated and numbered part of an earlier declaration, such as shared cases
    Shared,
    /// another part with a body that was made for the declaration being checked, such as a compiled case
    Case,
    /// generated code that stands for no call: a tactic's term, the coercion of `rw`, the parts of a recursion through a memo
    Step,
}

/// The cases of eliminators, each with a call of the generated definition that is just these cases.
#[derive(Default)]
pub(crate) struct Names {
    /// all that this walk has met
    pub known: Map<Val, Val>,
    /// the same in the order met, so that a reading can tell which it has met
    pub met: Vec<(Val, Val)>,
}

impl Names {
    pub fn learns(&mut self, all: &[(Val, Val)]) {
        for &(cases, name) in all {
            self.known.insert(cases, name);
            self.met.push((cases, name));
        }
    }

    /// The entries of `met` from position `from` on, each once.
    pub fn since(&mut self, from: usize) -> Rc<[(Val, Val)]> {
        let (mut seen, all) = (Set::default(), self.met.split_off(from));
        self.met
            .extend(all.into_iter().filter(|it| seen.insert(it.0)));
        self.met[from..].into()
    }
}

impl Tc<'_, '_> {
    /// The kind of `d`.
    pub fn made(&mut self, d: DefId) -> Made {
        if let Some(&known) = self.made.get(&d) {
            return known;
        }
        let it = self.made_anew(d);
        self.made.insert(d, it);
        it
    }

    fn made_anew(&mut self, d: DefId) -> Made {
        let local = self.locals.iter().position(|&it| it == d);
        let row = local.map(|k| &self.local_rows[k]);
        if row.is_some_and(|it| it.of.is_some() && it.body.is_some()) {
            return Made::Where;
        }
        let name = self.local_name(d).unwrap_or_else(|| self.name_of(d.0));
        let coerces = (self.looks.prim()).is_some_and(|it| it.coerced == self.m.outer_id(d.0).1);
        if names::names_a_calls_term(name) || coerces && row.is_none() {
            return Made::Step;
        }
        let part = match (row, names::numbered_by_antt(name)) {
            (Some(row), _) if row.body.is_some() => Made::Case,
            (None, true) => Made::Shared,
            _ if self.is_derived(d, |it| it.rec) => return Made::Step,
            _ => return Made::Text,
        };
        match self.takes_a_memo(d) || part == Made::Shared && self.runs_on_a_memo(d) {
            true => Made::Step,
            false => part,
        }
    }

    /// Whether `d` is what `which` picks among the definitions derived for a data type that the type of `d` names. The test of the name only
    /// saves the search: those asked for all have `below` in theirs.
    pub(super) fn is_derived(&mut self, d: DefId, which: fn(&Derived) -> Option<u32>) -> bool {
        let below = |it| matches!(it, Segment::User(it) if it.to_lowercase().contains("below"));
        if self.locals.contains(&d)
            || !names::segments(self.name_of(d.0))
                .next_back()
                .is_some_and(below)
        {
            return false;
        }
        let (mut todo, mut seen) = (vec![self.m.type_text(d)], Set::default());
        let own = self.m.outer_id(d.0).1;
        while let Some(t) = todo.pop() {
            if let Node::Data(data, sort, _) = self.m.node(t) {
                let data = self.m.outer_id(data.0).1;
                let derived = self.looks.derived(Sort { data, sort });
                if derived.and_then(which) == Some(own) {
                    return true;
                }
            }
            let kids = self.m.terms.children(t).iter();
            todo.extend(kids.filter(|&&it| seen.insert(it)));
        }
        false
    }

    fn is_headed_by(&mut self, t: Tm, which: fn(&Derived) -> Option<u32>) -> bool {
        let head = self.m.terms.def(self.m.terms.head_of(t));
        head.is_some_and(|it| self.is_derived(it.0, which))
    }

    /// Whether an argument's type is a derived `Below`, the results of a recursion so far.
    fn takes_a_memo(&mut self, d: DefId) -> bool {
        let mut ty = self.m.type_text(d);
        while let Node::Pi(dom, cod) = self.m.node(ty) {
            if self.is_headed_by(dom, |it| it.below_ty) {
                return true;
            }
            ty = cod;
        }
        false
    }

    /// Whether the body of the call's function begins with an elimination, under binders, `let`s, annotations and applications.
    pub(super) fn is_by_cases(&mut self, call: Val) -> bool {
        let (d, held) = (self.def_called(call), Lenv::of(self.m.part(call, 0)).held());
        if let Some(&known) = self.ways.by_cases.get(&(d, held)) {
            return known;
        }
        let (holder, unfolds) = (self.holder(d).unwrap_or(d), self.m.unfolds(d, held));
        let body = (unfolds && self.made(d) != Made::Case).then(|| self.m.body_text(holder, held));
        let it = body.flatten().is_some_and(|t| self.begins_by_cases(t));
        self.ways.by_cases.insert((d, held), it);
        it
    }

    fn begins_by_cases(&mut self, mut t: Tm) -> bool {
        let mut bound = Vec::new();
        loop {
            t = match self.m.node(t) {
                Node::Lam(_, body) | Node::ExtLam(body) => {
                    bound.push(None);
                    body
                }
                Node::Let(_, value, body) => {
                    bound.push(Some(value));
                    body
                }
                Node::The(_, it) | Node::App(it, _) => it,
                Node::Var(x) => {
                    bound.truncate(bound.len().saturating_sub(x as usize));
                    let Some(Some(value)) = bound.pop() else {
                        return false;
                    };
                    value
                }
                // (functions that are declared together reach their memo through a shared part)
                Node::Def(d, _) => {
                    return self.is_derived(d, |it| it.rec)
                        || self.made(d) == Made::Step && self.runs_on_a_memo(d);
                }
                Node::Elim(..) | Node::Proj(..) | Node::ExtApp(..) => return true,
                node => return matches!(node, Node::OutS(_) | Node::Coe(_)),
            };
        }
    }

    /// If the call has chosen no case and its function is just an eliminator's cases under parameters, the function at these parameters becomes their name.
    pub(super) fn may_name_cases(&mut self, call: Val) {
        let (d, parts) = (self.def_called(call), self.m.parts(call));
        let lv = Lenv::of(parts.get(0));
        let Some(body) = self.m.body_text(d, lv.held()) else {
            return;
        };
        let (params, mut inner) = self.m.terms.lams(body);
        if let Node::Let(_, cases, it) = self.m.node(inner)
            && self.m.terms.var(it) == Some(0)
        {
            inner = cases;
        }
        let Some((_, indices, _)) = self.m.terms.cases(inner) else {
            return;
        };
        let Some(on) = parts.iter().nth(1 + params as usize + indices) else {
            return;
        };
        if self.m.force(on).stuck() {
            let name = (self.m).call_value(d, lv, &parts.from(1).to(params as usize).to_vec());
            let cases = self.m.force(name);
            self.ways.names.learns(&[(cases, name)]);
        }
    }

    /// The name of the cases in an eliminator's frame, if they have one: a function of the frame's indices and of what it takes apart.
    pub(crate) fn cases_by_name(&mut self, frame: Val) -> Option<Val> {
        let cases = self.m.open(self.m.part(frame, 1));
        let cases = self.m.cases_as_written(cases);
        let name = *self.ways.names.known.get(&cases)?;
        let sort = self.m.terms.cases(self.m.text_in(cases))?.0;
        (sort == self.m.aux(frame)).then_some(name)
    }

    /// Whether the body, under its λs, is a call of a derived `rec_below`.
    fn runs_on_a_memo(&mut self, d: DefId) -> bool {
        let body = self.m.body_text(d, self.cx.held());
        body.is_some_and(|t| self.is_headed_by(self.m.terms.lams(t).1, |it| it.rec))
    }
}
