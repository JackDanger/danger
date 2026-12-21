// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A metavariable is a variable from the level [`METAS`] on. One that is solved stays folded in values, as a definition does, until it is read through.

use super::read::{METAS, Reader, Whnf};
use crate::hash::Map;
use antt_terms::syntax::{MetaId, TmId};
use antt_values::{self as new, Lenv, Puts, Reach, Scope, Tag, Val, View};

struct Meta {
    id: MetaId,
    variable: Val,
    solution: Option<TmId>,
    /// its value, with other solutions folded and with all put in; `NONE` until it is asked for
    values: [Val; 2],
}

#[derive(Default)]
pub(super) struct Metas {
    all: Vec<Meta>,
    by_id: Map<MetaId, usize>,
    solved: usize,
    open_levels: Option<u32>,
    /// until the next solution: what a call came to, and all solutions as one substitution
    through: Map<Val, Whnf>,
    puts: Option<(Puts, Reach)>,
}

impl Metas {
    pub(super) fn any_is_solved(&self) -> bool {
        self.solved > 0
    }
}

const CLOSED: Scope = Scope::empty(Lenv::NONE);

impl Reader<'_, '_> {
    fn number(&mut self, id: MetaId, ty: Val) -> usize {
        let all = &mut self.metas.all;
        *self.metas.by_id.entry(id).or_insert_with(|| {
            let variable = self.m.var(METAS as usize + all.len(), ty);
            let (solution, values) = (None, [Val::NONE; 2]);
            all.push(Meta {
                id,
                variable,
                solution,
                values,
            });
            all.len() - 1
        })
    }

    /// Its type, a closed term. It is to be told before the first mention, which else finds none.
    pub(crate) fn declare(&mut self, id: MetaId, ty: TmId) {
        let ty = self.thunk(CLOSED, ty);
        self.number(id, ty);
    }

    /// Its solution, a closed term.
    pub(crate) fn solve(&mut self, id: MetaId, solution: TmId) {
        let k = self.number(id, Val::NONE);
        let metas = &mut self.metas;
        if metas.puts.take().is_some() {
            metas.all.iter_mut().for_each(|it| it.values[1] = Val::NONE);
        }
        metas.through.clear();
        metas.solved += 1;
        (metas.all[k].solution, metas.all[k].values) = (Some(solution), [Val::NONE; 2]);
    }

    pub(crate) fn meta(&mut self, id: MetaId) -> Val {
        let k = self.number(id, Val::NONE);
        self.metas.all[k].variable
    }

    pub(crate) fn meta_at(&self, level: u32) -> Option<MetaId> {
        Some(self.metas.all.get(level.checked_sub(METAS)? as usize)?.id)
    }

    /// What stands for it: `full`: its solution with all others put in, if it has one.
    pub(super) fn meta_as(&mut self, id: MetaId, full: bool) -> Val {
        let solution = full.then(|| self.solution(id, true)).flatten();
        solution.unwrap_or_else(|| self.meta(id))
    }

    fn solution(&mut self, id: MetaId, full: bool) -> Option<Val> {
        let k = *self.metas.by_id.get(&id)?;
        let (t, way) = (self.metas.all[k].solution?, usize::from(full));
        if self.metas.all[k].values[way] == Val::NONE {
            self.m.deeper();
            let (t, more) = self.taken(t, full);
            self.metas.all[k].values[way] = self.m.later_with(CLOSED, &more, t);
        }
        Some(self.metas.all[k].values[way])
    }

    /// The metavariable, solved or not, on which the frames of a stuck value stand.
    pub(crate) fn meta_at_the_head(&mut self, v: Val) -> Option<MetaId> {
        let head = (v.stuck() && !self.metas.all.is_empty()).then(|| self.m.stuck_head(v))?;
        match self.m.view(head) {
            View::Var(level) => self.meta_at(level),
            _ => None,
        }
    }

    /// The levels from this one on are metavariables.
    pub(crate) fn levels_are_open_from(&mut self, first: u32) {
        self.metas.open_levels = Some(first);
    }

    /// Of a universe or a constant.
    pub(crate) fn has_an_open_level(&mut self, v: Val) -> bool {
        let head = if v.neutral() { self.spine(v).head } else { v };
        let levels = match self.m.view(head) {
            View::Type(l) => vec![l],
            View::Data(_, _, lv, _)
            | View::Record(_, lv, _)
            | View::Rigid(_, lv, _)
            | View::Call(_, lv, _) => self.m.terms.levels(lv.levels()).to_vec(),
            _ => return false,
        };
        let open = |(p, _)| self.metas.open_levels.is_some_and(|first| p >= first);
        levels
            .into_iter()
            .any(|l| self.m.terms.level_pairs(l).any(open))
    }

    /// The open metavariable on which a head form is stuck. `seen`: of the arguments of native operations, what keeps each from being a literal, if anything can make it one.
    pub(crate) fn blocker(
        &mut self,
        v: Val,
        seen: &mut Map<Val, Option<Option<MetaId>>>,
    ) -> Option<MetaId> {
        use new::Kind::*;
        (v.stuck() && !self.metas.all.is_empty()).then_some(())?;
        self.step();
        let s = self.spine(v);
        let p = self.m.parts(s.head);
        let on = match self.m.kind(s.head) {
            Var => return self.meta_at(self.m.aux(s.head)),
            Rigid if self.m.is_op(new::DefId(self.m.aux(s.head))) => {
                let mut all = s.frames.iter().map_while(super::read::Frame::argument);
                return all.try_fold(None, |waits, x| Some(waits.or(self.but_for(x, seen)?)))?;
            }
            OutS | VProj | Cap => p.get(0),
            StuckTCoe => p.get(3),
            StuckCoe => {
                let i = Val::dim(self.m.fresh_for(s.head));
                let line = self.m.app(p.get(2), i);
                let line = self.head_form(line);
                if line.tag() == Tag::Data {
                    p.get(3)
                } else {
                    line
                }
            }
            StuckHCom => match (self.head_form(p.get(2)), self.head_form(p.get(3))) {
                (ty, _) if ty.tag() != Tag::Data => ty,
                (_, cap) if cap.stuck() => cap,
                _ => {
                    let i = Val::dim(self.m.fresh_for(s.head));
                    return (4..p.len()).step_by(2).find_map(|k| {
                        Vec::from_iter(self.m.clauses(p.get(k)))
                            .into_iter()
                            .find_map(|s| {
                                let tube = self.m.subst(p.get(k + 1), s);
                                let tube = self.m.app(tube, i);
                                let tube = self.head_form(tube);
                                self.blocker(tube, seen)
                            })
                    });
                }
            },
            _ => return None,
        };
        let on = self.head_form(on);
        self.blocker(on, seen)
    }

    fn but_for(
        &mut self,
        v: Val,
        seen: &mut Map<Val, Option<Option<MetaId>>>,
    ) -> Option<Option<MetaId>> {
        self.m.meter.probe();
        if let Some(&known) = seen.get(&v) {
            return known;
        }
        let w = self.head_form(v);
        let waits = match self.m.view(w) {
            _ if new::Machine::is_literal(w) => Some(None),
            // (a proof field)
            View::Rec(..) => Some(None),
            View::Con(_, fields) => fields
                .iter()
                .try_fold(None, |waits, x| Some(waits.or(self.but_for(x, seen)?))),
            _ => self.blocker(w, seen).map(Some),
        };
        seen.insert(v, waits);
        waits
    }

    /// The last frame of a stuck value on what the rest comes to, if a solved metavariable heads it that is not `kept`.
    fn by_its_solution(&mut self, v: Val, kept: &[MetaId]) -> Option<Val> {
        let id = self
            .meta_at_the_head(v)
            .filter(|id| self.metas.solved > 0 && !kept.contains(id))?;
        let solution = self.solution(id, false)?;
        if v.tag() == Tag::Var {
            return Some(solution);
        }
        let on = self.through_these(self.m.part(v, 0), kept).v;
        Some(self.m.replay(v, on))
    }

    /// Up to a folded definition, or a solved metavariable that is `kept`.
    pub(crate) fn through_these(&mut self, v: Val, kept: &[MetaId]) -> Whnf {
        self.m.meter.probe();
        let first = self.force(v);
        let mut w = first;
        loop {
            if let Some(&known) = self.metas.through.get(&w.v).filter(|_| kept.is_empty()) {
                w = known;
                break;
            }
            let Some(next) = self.by_its_solution(w.v, kept) else {
                break;
            };
            self.step();
            w = self.force(next);
        }
        if w != first && kept.is_empty() {
            self.metas.through.insert(first.v, w);
        }
        w
    }

    pub(crate) fn through_solutions(&mut self, v: Val) -> Whnf {
        self.through_these(v, &[])
    }

    /// Through definitions and solutions.
    pub(crate) fn head_form(&mut self, v: Val) -> Val {
        let mut v = self.m.force(v);
        while v.stuck() && self.metas.solved > 0 {
            let head = self.m.stuck_head(v);
            // (a form of the cube or an operation may wait for one anywhere in it)
            let next = match head.tag() {
                Tag::Var => self.through_solutions(v).v,
                _ => self.solved(v),
            };
            if next == v {
                break;
            }
            v = self.m.force(next);
        }
        v
    }

    /// With all solutions put in, for conversion and the kernel's rules.
    pub(crate) fn solved(&mut self, v: Val) -> Val {
        if self.metas.solved == 0 {
            return v;
        }
        let (mut puts, mut reach) = self.metas.puts.take().unwrap_or_else(|| {
            let mut puts = Puts::default();
            for k in 0..self.metas.all.len() {
                let Meta { id, variable, .. } = self.metas.all[k];
                self.solution(id, true)
                    .inspect(|&to| puts.add(self.m, variable, to));
            }
            (puts, Reach::default())
        });
        let v = self.m.put(v, &mut puts, &mut reach);
        self.metas.puts = Some((puts, reach));
        v
    }

    /// The term, and the context in which the kernel's rules can be asked of it: all solutions are put in, and its metavariables are further entries.
    pub(crate) fn taken_in(&mut self, cx: new::Cx, t: TmId) -> (new::Cx, new::Tm) {
        let mut cx = match self.metas.solved {
            0 => cx,
            _ => {
                self.solved(Val::NONE);
                let (mut puts, mut reach) = self.metas.puts.take().expect("just made");
                let put = &mut |m: &mut new::Machine<'_>, v| m.put(v, &mut puts, &mut reach);
                let cx = self.m.map_cx(cx, new::value::OPEN, put);
                self.metas.puts = Some((puts, reach));
                cx
            }
        };
        let (t, more) = self.taken(t, false);
        for x in more {
            let (ty, v) = (self.solved(self.m.part(x, 0)), self.solved(x));
            cx = self.m.define(cx, ty, v);
        }
        (cx, t)
    }
}
