// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The context of a goal or a refusal, made again, and the forms that are computed in it.

use super::calls::WrittenCalls;
use super::lets::{Lets, LetsShown};
use super::read::{How, METAS, Q, Reader, Unfolding};
use crate::elab::seen::Seen;
use crate::elab::{LevelKind, NfSpec};
use crate::hash::Set;
use antt_terms::syntax::{Ix, RecordId, Tm, TmId};
use antt_text::readback::{Stands, WrittenCall};
use antt_values::{Lenv, Scope, Val, View};
use std::cell::Cell;

/// The values of the variables, and the types of those that are bound or opened, as far as the job has them.
pub(crate) struct Context {
    pub(crate) env: Scope,
    pub(crate) types: Vec<Val>,
}

/// A term that was read back, and the calls that stand for parts of it.
pub(crate) type ReadWithCalls = (TmId, Vec<WrittenCall>);

const NOT_REESTABLISHED: &str = "antt could not re-establish the faces this stands under, so it was not normalized (an internal limitation, not a problem with the file)";

impl<'h> Reader<'_, 'h> {
    /// Level by level, each face put in at its depth.
    pub(crate) fn rebuilt(&mut self, spec: &NfSpec) -> Result<Context, &'static str> {
        let unopened = self.rebuilt_over(spec, None)?;
        match spec.opened.is_empty() {
            true => Ok(unopened),
            false => self.rebuilt_over(spec, Some(&unopened)),
        }
    }

    /// With `unopened`, the same context in which the names of `NfSpec::opened` are variables, those names are defined, and every other term variable stays as it is there.
    fn rebuilt_over(
        &mut self,
        spec: &NfSpec,
        unopened: Option<&Context>,
    ) -> Result<Context, &'static str> {
        let (mut env, mut types) = (Scope::empty(Lenv::NONE), Vec::new());
        let mut faces = spec.assumed.iter().peekable();
        let some_type = self.m.var(METAS as usize - 1, Val::NONE);
        for level in 0..=spec.depth {
            while let Some(&(face, _)) = faces.next_if(|it| it.1 == level) {
                let face = self.eval(env, face);
                let mut clauses = self.m.is_cof(face).then(|| self.m.clauses(face));
                let one = clauses
                    .as_mut()
                    .filter(|it| it.len() == 1)
                    .and_then(Iterator::next);
                let s = one.ok_or(NOT_REESTABLISHED)?;
                env = self.m.subst_scope(env, s);
                types.iter_mut().for_each(|ty| *ty = self.m.subst(*ty, s));
            }
            if level == spec.depth {
                break;
            }
            let at = |all: &[(TmId, u32)]| all.iter().find(|it| it.1 == level).map(|it| it.0);
            let (v, ty) = match (at(&spec.lets), spec.kinds[level as usize], unopened) {
                (Some(definition), ..) => (self.put_off(env, definition), Val::NONE),
                (_, LevelKind::Term, Some(unopened)) => {
                    let v = match at(&spec.opened) {
                        Some(t) => self.eval(unopened.env, t),
                        None => self.m.at_level(unopened.env, level),
                    };
                    (v, unopened.types[level as usize])
                }
                (_, LevelKind::Term, None) => {
                    let ty = at(&spec.types).map_or(some_type, |ty| self.eval(env, ty));
                    (self.m.var(level as usize, ty), ty)
                }
                (_, LevelKind::Dim, _) => (Val::dim(level), Val::NONE),
                (_, LevelKind::Cof, _) => (Val::cof_var(level), Val::NONE),
                (_, LevelKind::Prf, _) => (Val::STAR, Val::NONE),
            };
            env = self.m.push_on(env, v);
            types.push(ty);
        }
        match faces.peek() {
            Some(_) => Err(NOT_REESTABLISHED),
            None => Ok(Context { env, types }),
        }
    }

    /// A cell of its own for the value of a `let`, but for a variable or its field.
    pub(crate) fn put_off(&mut self, env: Scope, t: TmId) -> Val {
        let of = match self.ts.get(t) {
            Tm::Proj(of, _) => of,
            _ => t,
        };
        if let Tm::Var(Ix(x)) = self.ts.get(of)
            && let View::Var(_) = self.m.view(self.m.at_index(env, x))
        {
            return self.eval(env, t);
        }
        self.thunk(env, t)
    }

    /// What `read` makes of a value. If that shows a variable which no text can write and which a value of `NfSpec::opened` holds, it is read again with `NfSpec::wholes` written for
    /// their values, and taken so if no such variable is left. (An equal value at another type is not taken for it.) The second reading is made only if as many steps as the first took are left.
    fn by_name_if_that_reads_back(
        &mut self,
        cx: &Context,
        (spec, until): (&NfSpec, u64),
        read: &dyn Fn(&mut Self, Option<&Lets>) -> ReadWithCalls,
    ) -> ReadWithCalls {
        use crate::elab::derived::free_levels;
        let (ts, began) = (self.ts, self.steps());
        let plain = read(self, None);
        let unwritable = |l: u32| spec.names.unwritable.get(l as usize) == Some(&true);
        let mut held: Set<u32> = Set::default();
        for &(value, _) in &spec.opened {
            free_levels(ts, value, spec.depth, &mut |l| {
                held.extend(unwritable(l).then_some(l))
            });
        }
        let shows_one = |(t, calls): &ReadWithCalls| {
            let mut any = false;
            for (t, over) in (calls.iter().map(|c| (c.call, c.depth))).chain([(*t, spec.depth)]) {
                free_levels(ts, t, over, &mut |l| any |= held.contains(&l));
            }
            any
        };
        if held.is_empty() || 2 * self.steps() - began > until || !shows_one(&plain) {
            return plain;
        }
        let mut names = Lets::default();
        for &written in &spec.wholes {
            if let Some((index, fields)) = crate::elab::path_from_a_variable(ts, written)
                && let level = spec.depth - 1 - index.0
                && !unwritable(level)
            {
                // (a variable that no text can write may stand in the form as a part of a name)
                let mut told = spec.types.iter().find(|it| it.1 == level);
                told.inspect(|it| {
                    free_levels(ts, it.0, level, &mut |l| {
                        told = told.filter(|_| !unwritable(l))
                    })
                });
                let (mut value, mut ty) = (
                    self.m.at_level(cx.env, level),
                    told.map(|_| cx.types[level as usize]),
                );
                for field in &fields {
                    let field = self.m.name(&ts.name_str(*field));
                    ty = ty
                        .map(|ty| self.m.force(ty))
                        .and_then(|ty| self.m.field_by_name(ty, value, field));
                    value = self.m.proj(value, field);
                }
                names.list_at(self.force(value).v, ty, (level, fields));
            }
        }
        let named = read(self, Some(&names));
        if shows_one(&named) { plain } else { named }
    }

    /// `v` computed where something fires or a long call shrinks, as far as `until` steps go.
    pub(crate) fn computed(
        &mut self,
        (cx, seen, spec): (&Context, Seen<'_>, &NfSpec),
        (v, stands): (Val, Stands),
        (until, [statements, shortens]): (u64, [Option<&Cell<bool>>; 2]),
        room: Option<&Cell<u32>>,
    ) -> ReadWithCalls {
        // (taken before the reading, so the match can miss a call here that the closure tells: it is the same call)
        let read = spec.place.read.and(&self.reads());
        let lets = self.lets_at(cx.env, &spec.named);
        self.by_name_if_that_reads_back(cx, (spec, until), &|r, names| {
            let calls = WrittenCalls {
                room,
                statements,
                shortens,
                names,
                lets: (lets.as_ref()).map(|it| LetsShown::new(it, stands != Stands::AsAGoal)),
                ..WrittenCalls::at(seen, spec, &read)
            };
            let how = How {
                eliminators_as_written: true,
                written_calls: Some(&calls),
                calls: Some(stands),
                ..Unfolding::Everything.into()
            };
            let t = r.quote_how(Q::new(spec.depth).until(until), v, how);
            (t, calls.kept.into_inner())
        })
    }

    /// What is shown of the normal form of `v`. `room`: how many values a reading may read, and afterward how many were left. With it the arguments of the calls that are shown are computed too.
    pub(crate) fn normal_as_shown(
        &mut self,
        (cx, seen, spec): (&Context, Seen<'_>, &NfSpec),
        v: (Option<Val>, Val),
        until: u64,
        (room, proofs): (Option<&Cell<u32>>, Option<&super::proofs::Proofs<'_>>),
    ) -> ReadWithCalls {
        let read = spec.place.read.and(&self.reads());
        let all = room.map(|room| (room, room.get()));
        self.by_name_if_that_reads_back(cx, (spec, until), &|r, names| {
            all.inspect(|(room, all)| room.set(*all));
            let calls = WrittenCalls {
                room,
                computes_arguments: room.is_some(),
                names,
                ..WrittenCalls::at(seen, spec, &read)
            };
            let shown = r.quote_computed(Q::new(spec.depth), v, &calls, proofs);
            (shown, calls.kept.into_inner())
        })
    }

    /// Appends to `to` the label paths of the fields of `v : ty`, each behind `way`. False if more than `until` steps were spent.
    pub(crate) fn paths_from(
        &mut self,
        seen: Seen<'_>,
        (mut v, mut ty): (Val, Val),
        until: u64,
        way: &mut Vec<String>,
        to: &mut Vec<Vec<String>>,
    ) -> bool {
        const DEEPEST: usize = 3;
        // (and so on behind the parent, whose fields are written as its own; of parents with one name the nearest is meant)
        let (mut passed, mut to_come) = (Vec::new(), Vec::new());
        loop {
            let declared = loop {
                ty = self.m.force(ty);
                match self.m.view(ty) {
                    View::RecTy(labels, _) => {
                        let mut labels = self.m.terms.labels(labels).iter().enumerate();
                        if labels.all(|(k, &it)| self.m.text_of(it) == k.to_string()) {
                            return true;
                        }
                        break None;
                    }
                    View::Record(id, ..) => {
                        let id = RecordId(self.m.outer_id(id.0).1);
                        seen.record_read(id);
                        break Some(id);
                    }
                    View::Sub(of, ..) => ty = of,
                    _ => return true,
                }
            };
            let mut fields = Vec::new();
            for (k, &label) in self.m.terms.labels(self.m.labels(ty)).iter().enumerate() {
                if declared.is_some_and(|id| seen.field_is_hidden(id, k)) {
                    continue;
                }
                let field = (self.m.proj(v, label), self.m.field_type(ty, v, k));
                let is_parent = declared.is_some_and(|id| seen.looks_through(id, k, None));
                if !passed.contains(&label) {
                    fields.push((label, (!is_parent).then_some(field)));
                }
                if is_parent {
                    passed.push(label);
                    to_come.push(field);
                }
            }
            if way.is_empty() {
                fields.reverse();
            }
            let ended = fields.into_iter().all(|(label, below)| {
                way.push(self.m.text_of(label));
                to.push(way.clone());
                let ended = self.steps() <= until
                    && (below.filter(|_| way.len() < DEEPEST))
                        .is_none_or(|below| self.paths_from(seen, below, until, way, to));
                way.pop();
                ended
            });
            match to_come.pop() {
                Some(next) if ended && self.steps() <= until => (v, ty) = next,
                Some(_) => return false,
                None => return ended,
            }
        }
    }
}
