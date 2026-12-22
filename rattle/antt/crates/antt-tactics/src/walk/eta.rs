// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields of a stuck record, which η shows.

use super::Ty;
use super::told::Step;
use super::visit::{Is, Place, Role, Seeker, Walk};
use crate::matcher::Ends;
use crate::{Res, Tc};
use antt_values::{Cx, Kind, Name, Node, Tm, Val};

impl<S: Seeker> Walk<'_, S> {
    /// Of a neutral at a record type, if a field has changed: the record. Its other fields project from a variable just outside the
    /// context, for which [`around`] puts what the neutral has become.
    #[inline(never)]
    pub(super) fn by_eta(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        if p.role == Role::Waited || !matches!(p.ty, Ty::Of(_)) {
            return Ok(None);
        }
        let Some(ends) = S::ends(self, tc) else {
            return Ok(None);
        };
        let Ends::Fields { fields, frames } = &*ends else {
            return self.fields(tc, p, v, None);
        };
        let ty = Self::former(tc, p);
        if fields.is_empty() || !is_a_record(tc, ty) {
            return Ok(None);
        }
        let form = tc.m.force(v);
        let Some(form) = tc.spine(form) else {
            return Ok(None);
        };
        if tc.m.kind(form.head) == Kind::Blank {
            return self.fields(tc, p, v, None);
        }
        let tail = |n: usize| &fields[fields.len() - n..];
        let fits = |n: &usize| frames.is_none_or(|all| all as usize == n + form.frames.len());
        let paths = Vec::from_iter((1..=fields.len()).filter(fits).map(tail));
        self.fields(tc, p, v, Some(&paths))
    }

    /// A field is tested, and entered only as a record. `paths`: the ways through fields at whose ends to test; none: at each field.
    fn fields<'n>(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        v: Val,
        paths: Option<&[&'n [Name]]>,
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let ty = Self::former(tc, p);
        if !is_a_record(tc, ty) || paths.is_some_and(|it| it.is_empty()) {
            return Ok(None);
        }
        let (labels, mut all) = (tc.m.labels(ty), Vec::new());
        for (k, &label) in tc.m.terms.labels(labels).iter().enumerate() {
            let on = |all: &[&'n [Name]]| {
                Vec::from_iter(all.iter().filter_map(|it| it.strip_prefix(&[label])))
            };
            let rests = paths.map(on);
            all.push(None);
            tc.spend(1);
            if self.stop || rests.as_ref().is_some_and(Vec::is_empty) {
                continue;
            }
            let field = tc.m.proj(v, label);
            if S::passes_a_front_by(self, tc, p.cx, field) {
                continue;
            }
            let of = Ty::Of(tc.m.field_type(ty, v, k));
            let here = p.part(usize::MAX - 1 - k, field, of);
            self.trail.push(Step::Field("projection", label));
            let ends_here = rests
                .as_ref()
                .is_none_or(|it| it.iter().any(|it| it.is_empty()));
            let new = match ends_here {
                true => self.asks(tc, &here, field, Is::Field)?,
                false => None,
            };
            let further =
                rests.map(|it| Vec::from_iter(it.into_iter().filter(|it| !it.is_empty())));
            all[k] = match new {
                Some(t) => Some((t, false)),
                None => (self.fields(tc, &here, field, further.as_deref())?).map(|t| (t, true)),
            };
            self.trail.pop();
        }
        if all.iter().all(Option::is_none) {
            return Ok(None);
        }
        let (terms, whole) = (tc.m.terms, tc.m.out().var(p.cx.depth));
        let one = |(&label, new): (_, Option<(Tm, bool)>)| match new {
            Some((t, false)) => t,
            _ => {
                let field = tc.mk(Node::Proj(whole, label));
                new.map_or(field, |it| around(tc, p.cx, it.0, field))
            }
        };
        let all = Vec::from_iter(terms.labels(labels).iter().zip(all).map(one));
        Ok(Some(tc.mk(Node::Rec(labels, &all))))
    }
}

fn is_a_record(tc: &Tc, ty: Val) -> bool {
    matches!(tc.m.kind_of(ty), Some(Kind::RecTy | Kind::Record))
}

/// The record that `by_eta` gave, now that the neutral has become `whole`.
pub(super) fn around(tc: &mut Tc, cx: Cx, record: Tm, whole: Tm) -> Tm {
    let mark = tc.m.out().var(cx.depth);
    tc.m.rewrite(record, &mut |_, t, _| (t == mark).then_some(whole))
}
