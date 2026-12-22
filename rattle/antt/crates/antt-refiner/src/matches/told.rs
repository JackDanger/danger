// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal of the compiler's, handed on whole to whoever words it.

use super::{At, Judge, K, SortId, V, X};
use crate::Cx;
use crate::wait::On;
use antt_matches::judge::map::{Map, Taken};
use antt_matches::sem::Leaf;
use antt_matches::state::{CubeOrigin, Label, Nodes, Parts, Slot};
use antt_matches::text::{Clause, Form, Function, Named, Pat, Plicity};
use antt_matches::why::Why;
use antt_tree::Finding;
use antt_tree::finding::of_match::{self, Case, Handed, Refused};
use antt_tree::finding::{Aside, Held, Kind, Matter, Meta, Shown, ShownLevel, Sym};
use antt_tree::ids::{Con, Sort};
use antt_tree::syntax::Tm as Text;
use antt_values::{ConId, Level, Name, RecId, Val};

/// Past this weight of their terms a refusal tells its first few missing cases alone, as far as these are light.
const MOST_SHOWN: usize = 1 << 25;
const A_FEW: usize = 16;

#[derive(Default)]
pub struct State {
    pub in_a_trial: bool,
    /// the function whose call is being served
    pub serving: Option<u32>,
    /// the nodes above the refusal, and the levels of the hypotheses there
    pub above: Option<(Nodes<K>, Vec<u32>)>,
    pub in_a_copy: bool,
    missing: Vec<Case>,
    unlisted: Option<u32>,
    light: usize,
    weight: usize,
    empty: Vec<X>,
    holds: Vec<Held>,
}

struct Handing<'x, 'j, 'a, 'h> {
    j: &'x mut Judge<'j, 'a, 'h>,
    here: Cx,
}

impl Handing<'_, '_, '_, '_> {
    fn shown(&mut self, v: Val) -> Shown {
        let (top, v) = (self.j.el.matches.store.top, self.j.as_a_value(v));
        let it = self.j.el.show_below(self.here, v, top);
        self.j.told.holds.push(Held::Shown(it));
        it
    }
}

impl Map<K, Handed> for Handing<'_, '_, '_, '_> {
    fn v(&mut self, it: &V) -> Shown {
        self.shown(it.val)
    }
    fn cof(&mut self, it: &Val) -> Shown {
        self.shown(*it)
    }
    fn sort(&mut self, &(data, sort): &SortId) -> Sort {
        let data = self.j.el.m.outer_id(data.0).1;
        Sort { data, sort }
    }
    fn con(&mut self, it: &ConId) -> Con {
        let it = self.j.el.m.con_ref(*it);
        let (data, con) = (self.j.el.m.outer_id(it.data.0).1, it.at);
        Con { data, con }
    }
    fn record(&mut self, it: &RecId) -> u32 {
        self.j.el.m.outer_id(it.0).1
    }
    fn field(&mut self, it: &Name) -> Sym {
        let it = crate::told::sym(*it);
        self.j.told.holds.push(Held::Sym(it));
        it
    }
    fn meta(&mut self, it: &On) -> Meta {
        crate::told::meta(*it)
    }
    fn at(&mut self, it: &At) -> At {
        *it
    }
    fn lv(&mut self, it: &Level) -> ShownLevel {
        self.j.el.show_level(*it)
    }
    fn var(&mut self, it: &X) -> u32 {
        self.j.bound(*it).level
    }
    fn limit(&mut self, _: &()) {}
    fn kernel(&mut self, _: &()) {}
}

impl Judge<'_, '_, '_> {
    fn case(&mut self, taken: &Taken<K>, here: Cx) -> Case {
        let empty = std::mem::take(&mut self.told.empty);
        let above = self
            .told
            .above
            .take()
            .filter(|_| self.el.tells_without_hovers());
        let calls = above.and_then(|(nodes, all)| self.given_as_calls(here, &nodes, taken.at, all));
        let calls = calls.map(|it| it.map(|t| self.el.show_tm(here, t)));
        let pairs = calls.iter().flat_map(|it| &it.pairs).flat_map(|it| it.0);
        self.told.holds.extend(pairs.map(Held::Shown));
        let mut by = Handing { j: self, here };
        Case {
            calls,
            taken: taken.mapped(&mut by),
            here: by.shown(Val::STAR),
            empty: empty.iter().map(|x| by.var(x)).collect(),
        }
    }

    pub fn out_of_a_leaf(&mut self, no: Finding, leaf: &Leaf<K>) -> Finding {
        if no.is_declined() || no.kind() == Kind::Scope {
            return no;
        }
        self.told.in_a_copy = !leaf.covers.is_empty();
        let subject = self.text.subject.map(|it| it.0);
        let Some((x, crate::Named::Level(level))) =
            subject.and_then(|x| Some((x, self.el.named(self.text.outer, x)?)))
        else {
            return no;
        };
        let (goal, index) = (
            self.el.quote(self.cx, leaf.against.val),
            self.cx.index(level),
        );
        match self.el.m.terms.mentions(goal, index, index + 1) {
            true => no.aside(Aside::GoalNamesTheSubject(x)),
            false => no,
        }
    }

    pub fn in_its_case(&mut self, no: Finding, taken: &Taken<K>, here: Cx) -> Finding {
        if std::mem::take(&mut self.told.in_a_copy)
            && let Matter::OfAMatch {
                whole: Some(case), ..
            } = &self.handed_on(taken, here).matter
        {
            return no.aside(Aside::InACopy(case.clone()));
        }
        no
    }

    pub fn a_case_is_missing(&mut self, taken: &Taken<K>, here: Cx) {
        let (before, case) = (self.told.holds.len(), self.case(taken, here));
        self.told.missing.push(case);
        // (the terms of a case are as deep as they are many)
        self.told.weight += (self.told.holds.len() - before).pow(2);
        if self.told.weight <= MOST_SHOWN >> 8 {
            self.told.light = self.told.missing.len();
        }
        if self.told.weight > MOST_SHOWN {
            self.stopped = true;
            let kept = self.told.light.clamp(1, A_FEW).min(self.told.missing.len());
            let rest = self.told.missing.split_off(kept);
            *self.told.unlisted.get_or_insert(0) += rest.len() as u32;
        }
    }

    pub fn a_split_is_empty(&mut self, y: X) {
        self.told.empty.push(y);
    }

    /// Where a refusal of the compiler of matches is told.
    fn place_of(&self, taken: &Taken<K>) -> Option<At> {
        let (label, at) = (&taken.label, taken.at);
        let within = |outer: At| outer.start <= at.start && at.end <= outer.end;
        let its = |f: &&Function<K>| within(f.at) || f.clauses.iter().any(|c| within(c.at));
        let f = self.functions.iter().find(its)?;
        let body = |c: &Clause<K>| self.text.clauses[c.id.0 as usize].body;
        let case_of = |con| {
            f.clauses.iter().find_map(|c| match &c.explicit[0] {
                Pat::Con { cons, at, .. } if cons.contains(&con) => Some((c, *at)),
                _ => None,
            })
        };
        let motive = self.text.under_a_motive.is_some();
        let rows = || f.clauses.iter().map(|c| (c, against(label, f, c)));
        match &taken.why {
            _ if label.form == Form::Statement => None,
            Why::FaceNotMet { at: face, .. } => {
                let clause = match face.cube {
                    CubeOrigin::Constructor(con) if motive => case_of(con)?.0,
                    _ if motive => return None,
                    _ => match Vec::from_iter(rows().filter(|it| it.1.0))[..] {
                        [(one, _)] => one,
                        _ => return None,
                    },
                };
                Some(self.el.tree.at(body(clause)))
            }
            Why::RestsOn { .. } if self.functions.len() > 1 => Some(self.text.at),
            Why::Stuck(stuck) if motive => Some(case_of(stuck.constructor?)?.1),
            Why::Stuck(stuck) => {
                let holds = |slot| matches!(label.row(slot).parts, Parts::Con(c, _) if Some(c) == stuck.constructor);
                let mut written = rows().flat_map(|it| it.1.1);
                let split = written.find(|it| it.1 == stuck.split && holds(it.0))?.0;
                let mut making = rows().filter(|it| it.1.0).flat_map(|it| it.1.1);
                Some(making.find(|it| it.0 == split)?.1)
            }
            Why::NotData { .. } if label.form == Form::Clauses => {
                let body = body(f.clauses.iter().find(|c| c.at == at)?);
                matches!(self.el.tree[body], Text::Elim { cases, .. } if cases.is_empty())
                    .then(|| self.el.tree.at(body))
            }
            _ => None,
        }
    }

    pub fn handed_on(&mut self, taken: &Taken<K>, here: Cx) -> Finding {
        let at = self.place_of(taken).unwrap_or(taken.at);
        let (case, text, cases_of) = (self.case(taken, here), self.text, self.drive.cases_of);
        let here = text.outer;
        let mut by = Handing { j: self, here };
        let members = (text.members.iter()).map(|&(d, ty)| (d, by.shown(ty)));
        let whole = Refused {
            case,
            members: members.collect(),
            at: text.at,
            outer: by.shown(Val::STAR),
            cases_of: cases_of.map(|c| by.con(&c)),
            base: self.base,
            serving: self.told.serving,
            missing: std::mem::take(&mut self.told.missing),
            unlisted: self.told.unlisted.take(),
            holds: std::mem::take(&mut self.told.holds),
        };
        of_match::whole(whole, at)
    }
}

/// Whether the clause makes the label's case; and where it writes a constructor at a slot of the label.
fn against(label: &Label<K>, f: &Function<K>, clause: &Clause<K>) -> (bool, Vec<(Slot, At)>) {
    let binders = (f.binders.iter().copied()).chain(std::iter::repeat(Plicity::Explicit));
    let columns = (binders.enumerate()).filter(|it| it.1 != Plicity::Constraint);
    let mut explicit = clause.explicit.iter();
    let written = columns.map(|(k, how)| match how {
        Plicity::Explicit => explicit.next(),
        _ => named(&clause.named, 0, k),
    });
    let mut todo = Vec::from_iter(label.columns.iter().copied().zip(written));
    let (mut makes, mut found) = (true, Vec::new());
    while let Some((slot, pattern)) = todo.pop() {
        if let Some(&Pat::Con { at, .. }) = pattern {
            found.push((slot, at));
        }
        match (&label.row(slot).parts, pattern) {
            (
                Parts::Con(con, slots),
                Some(Pat::Con {
                    cons,
                    explicit,
                    named: by_name,
                    ..
                }),
            ) => match cons.iter().position(|it| it == con) {
                Some(which) => {
                    let mut explicit = explicit.iter();
                    let each = |(k, &part): (usize, &Slot)| match label.row(part).implicit {
                        true => (part, named(by_name, which, k)),
                        false => (part, explicit.next()),
                    };
                    todo.extend(slots.iter().enumerate().map(each));
                }
                None => makes = false,
            },
            (
                Parts::Tuple(slots, labels),
                Some(Pat::Tuple {
                    parts, labels: its, ..
                }),
            ) => {
                let each = |(k, &part)| (part, its.part(parts, labels.step(k)));
                todo.extend(slots.iter().enumerate().map(each));
            }
            (Parts::Con(..), Some(Pat::Tuple { .. })) => makes = false,
            (Parts::Tuple(..), Some(Pat::Con { .. })) => makes = false,
            _ => {}
        }
    }
    (makes, found)
}

fn named(all: &[Named<K>], which: usize, position: usize) -> Option<&Pat<K>> {
    let it = all.iter().find(|it| it.positions[which] == Some(position));
    it.map(|it| &it.pat)
}
