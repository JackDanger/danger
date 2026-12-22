// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words for a declaration that the kernel has refused: the walk over what it states, typed on values.

use super::read::Reader;
use crate::pvec::PVec;
use antt_terms::data::{ConSig, DataSig, Typing};
use antt_terms::error::Part;
use antt_terms::globals::ItemRef;
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{DataId, Name, TmId};
use antt_terms::{Error, ErrorKind};
use antt_values::limit::No;
use antt_values::{self as new, Lenv, Val};
use std::sync::Arc;

#[derive(Clone, Copy)]
pub(crate) enum Declared<'a> {
    Data(DataId, &'a DataSig),
    Record(&'a RecordSig),
}

struct OnValues<'x, 'a, 'h> {
    r: &'x mut Reader<'a, 'h>,
    levels: Vec<Arc<str>>,
    /// the data declaration, until the machine has taken it in
    own: Option<(DataId, &'x DataSig)>,
    /// the rules said no, and the place was not found
    lost: bool,
    passed: bool,
}

type Cx = (new::Cx, PVec<Name>);

fn listed(names: &PVec<Name>) -> Vec<Name> {
    names.iter().copied().collect()
}

impl OnValues<'_, '_, '_> {
    fn lost(&mut self) -> Error {
        self.lost = true;
        Error::new(ErrorKind::Internal, "")
    }

    fn check(
        &mut self,
        (cx, names): (new::Cx, &PVec<Name>),
        t: TmId,
        ty: Val,
    ) -> Result<(), Error> {
        let its = super::taken(self.r.g, self.r.m, &[t])[0];
        (self.r.m.check_in(cx, its, ty)).map_err(|no| {
            (self.r.refused(&listed(names), &self.levels, t, no)).unwrap_or_else(|| self.lost())
        })
    }

    /// The context and the type under each clause of the face.
    fn under(&mut self, [cx, base]: [&Cx; 2], [face, sort]: [TmId; 2]) -> Vec<(new::Cx, Val)> {
        let (face, sort) = (self.r.eval(cx.0.env, face), self.r.eval(base.0.env, sort));
        let m = &mut *self.r.m;
        let all = Vec::from_iter(m.clauses(face));
        Vec::from_iter((all.into_iter()).map(|s| (m.under(cx.0, s), m.subst(sort, s))))
    }
}

impl Typing for OnValues<'_, '_, '_> {
    type Cx = Cx;

    fn empty(&mut self) -> Cx {
        (new::Cx::empty(Lenv::NONE), PVec::new())
    }

    fn sees_itself(&mut self) -> bool {
        let Some((id, sig)) = self.own.take() else {
            return true;
        };
        self.r.so_far.2.set(Some(ItemRef::Data(id)));
        let names = |c: &ConSig| [&c.name, &sig.sorts[c.sort as usize].name].map(String::clone);
        self.r.own_names = sig.cons.iter().map(names).collect();
        // (it stays in the copy, where nothing meets it again: an id is issued once)
        #[expect(clippy::disallowed_methods, reason = "it writes what it is handed")]
        let part = antt_text::door::data_part(self.r.g.showing(), id, sig);
        self.r.m.install(&part).is_ok()
    }

    fn found_nothing(&mut self) {
        self.passed = true;
    }

    fn universe(&mut self, cx: &Cx, a: TmId) -> Result<Option<Level>, Error> {
        let its = super::taken(self.r.g, self.r.m, &[a])[0];
        let no = match self.r.m.sort_in(cx.0, its) {
            Ok(new::Sort::Kan(l)) => {
                let l = self.r.level(l);
                return Ok(Some(self.r.ts.with_level(l, Level::clone)));
            }
            Ok(_) => {
                self.r.m.refused = (its, cx.0.depth, [Val::STAR, Val::NONE]);
                No("ExpectedType")
            }
            Err(no) => no,
        };
        Err((self.r.refused(&listed(&cx.1), &self.levels, a, no)).unwrap_or_else(|| self.lost()))
    }

    fn bind(&mut self, cx: &Cx, x: Name, a: Option<TmId>) -> Cx {
        let ty = a.map_or(Val::INTERVAL, |a| self.r.eval(cx.0.env, a));
        let mut names = cx.1.clone();
        names.push(x);
        (self.r.m.assume(cx.0, ty).0, names)
    }

    fn instance(
        &mut self,
        [cx, base]: [&Cx; 2],
        tys: &[TmId],
        terms: &[TmId],
    ) -> Result<(), Error> {
        let mut env = base.0.env;
        for (&a, &t) in tys.iter().zip(terms) {
            let ty = self.r.eval(env, a);
            self.check((cx.0, &cx.1), t, ty)?;
            let v = self.r.later(cx.0.env, t);
            env = self.r.m.push_on(env, v);
        }
        Ok(())
    }

    fn face(&mut self, at: [&Cx; 2], its: [TmId; 3]) -> Result<(), Error> {
        let [face, sort, m] = its;
        let all = self.under(at, [face, sort]);
        (all.into_iter()).try_for_each(|(cx, sort)| self.check((cx, &at[0].1), m, sort))
    }

    fn differ(&mut self, at: [&Cx; 2], face_sort: [TmId; 2], both: [TmId; 2]) -> Option<[Part; 2]> {
        let all = self.under(at, face_sort);
        all.into_iter().find_map(|(cx, sort)| {
            let [a, b] = both.map(|t| self.r.eval(cx.env, t));
            let differ = !self.r.m.conv(cx.depth as usize, sort, a, b);
            differ.then(|| [a, b].map(|v| self.r.part_for(&listed(&at[0].1), &self.levels, v)))
        })
    }
}

impl Reader<'_, '_> {
    /// Whether the rules on values take `it`. If not: what is wrong, if that is found.
    pub(crate) fn fault_of(
        &mut self,
        limits: Limits,
        it: Declared<'_>,
    ) -> Result<(), Option<Error>> {
        let (g, (levels, own)) = (
            self.g,
            match it {
                Declared::Data(id, sig) => (&sig.level_names, Some((id, sig))),
                Declared::Record(sig) => (&sig.level_names, None),
            },
        );
        let typing = &mut OnValues {
            r: self,
            levels: Vec::from_iter(levels.iter().map(|it| Arc::from(it.as_str()))),
            own,
            lost: false,
            passed: false,
        };
        let found = match it {
            Declared::Data(id, sig) => g.fault_of_data(limits, (id, sig), typing),
            Declared::Record(sig) => g.fault_of_record(limits, sig, typing),
        };
        match typing.passed && !typing.lost {
            true => Ok(()),
            false => Err(found.filter(|_| !typing.lost)),
        }
    }
}
