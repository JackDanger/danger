// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! η at functions and records.

use super::Costly;
use super::fit::{At, Fit};
use crate::tc::Tc;
use antt_tree::call::For;
use antt_values::{Cx, FIRST_BLANK, Tag, Val, View};

impl Fit<'_> {
    /// `λ x̄. f x̄` is `f`. A pattern in which nothing is sought fits a function that has its type and converts with it.
    pub fn stuck_at_a_function(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        if let Some(f) = tc.eta_short(t) {
            return self.fit(tc, cx, (p, f), At::Unknown);
        }
        // (`meta` covers the levels that are sought as blanks)
        let closed = self.vars.levels.iter().all(|&it| it >= FIRST_BLANK)
            && !p.meta()
            && !tc.names_a_rigid(p);
        let ty = (closed.then(|| tc.own_type(p))).flatten();
        ty.is_some_and(|ty| tc.is_of(cx, t, ty) && tc.m.conv(cx.depth as usize, ty, p, t))
    }

    /// `λ x̄. f x̄` is `f`. A λ into which a blank was split fits where the blank would: as a pair of binders with the expansion of the
    /// place, and with η at records inside.
    pub fn function_at_a_stuck(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
        if let Some(f) = tc.eta_short(p) {
            return self.fit(tc, cx, (f, t), at);
        }
        let may = matches!(tc.m.view(p), View::Lam(..)) && p.meta();
        may && tc.own_type(t).and_then(|ty| tc.term_pi(ty)).is_some() && is_split(tc, cx, p) && {
            let eta = std::mem::replace(&mut self.eta, true);
            let yes = self.apart(tc, |fit, tc| fit.binders(tc, cx, (p, t), at));
            self.eta = eta;
            yes
        }
    }

    fn reads_by_eta(&self, tc: &mut Tc) -> bool {
        self.eta && !self.b.without_eta && !self.vars.sides && tc.is_still_paid(Costly::ByEta)
    }

    /// Of a stuck value whose type is a record type with the labels of this record: its projections.
    fn projections(&mut self, tc: &mut Tc, whole: Val, record: Val) -> Option<Vec<Val>> {
        let View::Rec(labels, _) = tc.m.view(record) else {
            return None;
        };
        let ty = tc.own_type(whole)?;
        let ty = tc.m.force(ty);
        (tc.m.record_fields(ty)?.2 == labels).then_some(())?;
        let labels = tc.m.terms.labels(labels).iter();
        Some(labels.map(|&f| tc.m.proj(whole, f)).collect())
    }

    /// The fields are read against the projections, if that may give a note; else the record fits unread. A field that does not fit is
    /// passed over where η may still make it equal: it is no record value, and, outside types, its type is neither data nor a variable's.
    pub fn record_at_a_stuck(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        if !(self.reads_by_eta(tc) && self.shows_something(tc, p)) {
            return true;
        }
        let Some(its) = self.projections(tc, t, p) else {
            return true;
        };
        let before = self.b.terms.len();
        for (x, y) in tc.m.parts(p).iter().zip(its) {
            let (mark, missed) = (self.mark(), std::mem::take(&mut self.b.missed));
            let yes = self.fit(tc, cx, (x, y), At::Unknown);
            self.missed_in_a_record(tc, missed);
            if yes {
                continue;
            }
            self.back_to(mark);
            let x = tc.m.force(x);
            if x.tag() == Tag::Rec || !self.b.in_a_type && tc.has_no_eta(y) {
                return false;
            }
        }
        self.b.shown_by_eta |= self.b.terms.len() > before && !is_split(tc, cx, p);
        true
    }

    /// The record names a variable that has no note yet.
    fn shows_something(&mut self, tc: &mut Tc, p: Val) -> bool {
        let open = self
            .vars
            .terms
            .iter()
            .filter(|it| self.b.of(it.key).is_none());
        let open = Vec::from_iter(open.map(|it| it.key));
        tc.names_one_of(p, &open)
    }

    /// It is tried only at a record that may be an expansion.
    pub fn stuck_at_a_record(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        let its = tc.m.parts(t);
        if !(self.reads_by_eta(tc) && begins_as_an_expansion(tc, t)) {
            return false;
        }
        let Some(ours) = self.projections(tc, p, t) else {
            return false;
        };
        let yes = self.all(tc, cx, ours.into_iter().zip(its.iter()));
        self.b.shown_by_eta |= yes;
        yes
    }
}

/// The first field, through records that stand there, is a projection by its own label.
fn begins_as_an_expansion(tc: &mut Tc, mut record: Val) -> bool {
    while let View::Rec(labels, fields) = tc.m.view(record)
        && let Some(&label) = tc.m.terms.labels(labels).first()
    {
        record = tc.m.force(fields.get(0));
        if let View::Proj(_, by) = tc.m.view(record) {
            return by == label;
        }
    }
    false
}

/// A record or λ that a comparison has made of an entry's blank: all that is open in it are parts of that whole.
fn is_split(tc: &mut Tc, cx: Cx, v: Val) -> bool {
    let Some(t) = v.meta().then(|| tc.reading(cx, v)).flatten() else {
        return false;
    };
    let mut open = Vec::new();
    tc.m.open_blanks_of(t, &mut open);
    let blanks = tc.opened.iter().flat_map(|it| &it.1.blanks);
    !open.is_empty() && (open.iter()).all(|&b| blanks.clone().any(|&it| it == (b, For::Inner)))
}
