// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls that are rules of the core (s4 §4.13, §4.8): `first_of`, `cap`, and a term that is tried before one in reserve.
//! A *row* is a `first_of` with the rows in its list written out. *Lists* are the arguments of a call in a row, the *outer* call, and
//! an *inner* call is written in them.

mod dropped;
mod inner;
mod reserve;
mod row;

use super::{Arg, Heard, Met, is_a_statement_at_sight};
use crate::wait::{Mark, Trial};
use crate::{Cx, El, Goal, Out, Res};
use antt_tree::Finding;
use antt_tree::call::{No, Tactic};
use antt_tree::finding::{Matter, TypeMismatch};
use antt_tree::syntax::{CallId, Tm as Text, TmId};
use antt_values::{Kind, Val};
use std::rc::Rc;

/// Lists, each time that they are read.
pub struct Lists {
    /// they go into no term
    pub dropped: bool,
    /// the notes of inner calls, which are told only if the lists matter
    pub notes: Vec<u32>,
    /// entries that a tactic which reads on demand has had checked, or that are passed over
    pub checked: Vec<TmId>,
    /// entries with no type of their own that it asked for, and that were read to their end but for a call that gave no term
    asked: Vec<TmId>,
    /// the outer call, where its row stands, and the row's goal, if that was closed and the call is tried
    call: TmId,
    cx: Cx,
    goal: Option<Val>,
    /// the call was to be made; it is written in a row inside the row
    tried: bool,
    nested: bool,
    begun: Before,
    /// the number under which the text is watched, if it may decide something that was open before it
    watched: Option<usize>,
    /// each entry, after how many others of the group and how many blanks; where the one began that is being read
    entries: Vec<(TmId, u32, u32)>,
    reading: Option<Mark>,
    /// what was open in the entries' types when the lists were dropped
    shown: Vec<crate::wait::On>,
    /// term 4 of R4.13.8 fails for an inner call
    unsettled: bool,
}

/// How much there was when a reading of lists began.
#[derive(Clone, Copy)]
struct Before {
    mark: Mark,
    read: [usize; 2],
    entries: u32,
    forms: usize,
    given_up: usize,
    not_read: usize,
    passed: usize,
    /// recursive calls with a blank
    calls: usize,
}

impl Lists {
    /// The whole call's text, if it is read for the kernel alone.
    pub fn of_an_unmade_call(&self) -> Option<TmId> {
        (!self.tried).then_some(self.call)
    }

    fn tactic<'a>(&self, el: &El<'a, '_>) -> &'a Tactic {
        match el.tree[self.call] {
            Text::Call(call) => el.tactic_of(call).expect("it was met"),
            _ => unreachable!("a call"),
        }
    }
}

/// An inner no that a row has passed, with the terms on which it has.
#[derive(Clone)]
pub struct Passed {
    lists: usize,
    /// the number of the entry of those lists
    entry: u32,
    met: Rc<Met>,
    heard: Heard,
    /// a form had been lifted before it
    lifted: bool,
    /// all text of the lists has to be read
    whole: bool,
    /// it might turn, but the row is in a proof
    in_a_proof: bool,
}

impl El<'_, '_> {
    pub(super) fn check_cap(&mut self, cx: Cx, e: TmId, call: CallId, goal: Goal) -> Res<Out> {
        let (out, ty) = self.synth_cap(cx, e, call)?;
        self.meet(cx, e, out, ty, goal)
    }

    pub(super) fn synth_cap(&mut self, cx: Cx, e: TmId, call: CallId) -> Res<(Out, Val)> {
        let u = self.tree[self.tree[call].args][0];
        let (v, ty) = self.taken_apart(cx, u)?;
        self.at_the_head_of(cx, e, ty, move |el| {
            let (v, ty) = el.unwrapped(cx, el.tree.at(u), v, ty)?;
            let head = el.m.former(ty);
            if el.m.kind_of(head) == Some(Kind::HComType) {
                return Ok(el.cap_of(cx, v.tm, head));
            }
            Err(match el.open_or_shown(cx, ty) {
                Ok(undetermined) => TypeMismatch::CapOfWhatHasAnUnknownType { undetermined },
                Err(its_type) => TypeMismatch::CapOfWhatIsOfNoCompositeType { its_type },
            }
            .at(el.tree.at(e)))
        })
    }

    /// Keeps the trial, which takes up what waited in it. Of two refusals the first is told, unless a term in reserve could have replaced it.
    pub fn keep_with<T>(&mut self, trial: Trial, found: Res<T>) -> Res<T> {
        match (self.keep_trial(trial), found) {
            (Err(late), Ok(_)) => Err(late),
            (Err(late), Err(no)) if self.has_looked_in_vain(&no) => Err(late),
            (_, found) => found,
        }
    }

    /// The place in `State::lists` of the nearest lists around.
    pub(super) fn lists_around(&self, cx: Cx) -> Option<usize> {
        (self.standing(cx).lists as usize).checked_sub(1)
    }

    /// Where the call's arguments are read.
    pub(super) fn in_its_lists(&mut self, met: &Met) -> Cx {
        match met.lists {
            0 => met.cx,
            lists => self.with_standing(met.cx, |it| {
                (it.lists, it.tried, it.proves) = (lists, true, false)
            }),
        }
    }

    /// The texts that are not read before the task: the last terms, and the entries of a tactic that asks for them.
    pub(super) fn read_on_demand(&self, met: &Met) -> Vec<TmId> {
        let written = self.tree[self.tree[met.call].args].iter().zip(&met.args);
        let last = written.filter(|it| matches!(it.1, Arg::Rest));
        let on_demand = met.tactic(self).reads == antt_tree::call::Reads::OnDemand;
        let entries = met.listed().filter(|_| on_demand).map(|it| it.text);
        (last.map(|it| *it.0))
            .chain(entries.filter(|&t| !self.is_a_bare_name(t)))
            .collect()
    }

    fn is_a_bare_name(&self, t: TmId) -> bool {
        matches!(
            self.tree[t],
            Text::Global(..) | Text::FromOutside(_) | Text::Con(_)
        )
    }

    fn holds_text(&self, whole: TmId, part: TmId) -> bool {
        self.find_text(whole, |t| t == part).is_some()
    }

    /// The texts from `whole` down to `part`, if that stands in it.
    fn way_down(&self, whole: TmId, part: TmId) -> Vec<TmId> {
        let (mut way, mut work) = (Vec::new(), vec![(whole, 0)]);
        let mut seen = antt_values::Set::default();
        while let Some((t, depth)) = work.pop() {
            way.truncate(depth);
            way.push(t);
            if t == part {
                return way;
            }
            (self.tree).kids(t, |kid| {
                work.extend(seen.insert(kid).then_some((kid, depth + 1)))
            });
        }
        Vec::new()
    }

    /// The no may turn, or a row or a try has stopped at it. Only the terms of a proof (R4.13.8) pass it.
    fn is_final(&self, answer: u32) -> bool {
        !self.sketch && self.tasks.for_now.contains_key(&answer)
    }

    fn make_final(&mut self, answer: u32) {
        self.tasks.for_now.entry(answer).or_default();
    }

    /// The refusal, which outside a sketch nothing goes past.
    fn for_good(&mut self, met: &Met, heard: Heard) -> Finding {
        self.make_final(heard.answer);
        self.refused(met, heard)
    }

    /// The refusal is a tactic's no that a row would go past, at a ceiling only if one has.
    fn has_looked_in_vain(&self, found: &Finding) -> bool {
        let Matter::ByATactic { answer, .. } = found.matter else {
            return false;
        };
        let no = &self.tasks.nos[answer as usize].0;
        no.looked
            && no.open.is_none()
            && no.says_little != No::STANDS
            && !self.is_final(answer)
            && (!no.broke_off() || self.tasks.ceilings_passed.contains(&answer))
    }

    /// Which proof is found does not matter: the type, and each that the group declares, is a proposition at sight.
    pub(super) fn no_value_turns_on(&mut self, cx: Cx, ty: Val) -> bool {
        let (m, typed) = (&mut *self.m, &self.decls.typed);
        let all = || {
            typed
                .iter()
                .all(|it| is_a_statement_at_sight(m, it.0.k, it.1))
        };
        !typed.is_empty()
            && *self.decls.proves.get_or_insert_with(all)
            && is_a_statement_at_sight(self.m, cx.k, ty)
    }
}
