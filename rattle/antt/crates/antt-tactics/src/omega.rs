// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `omega` (s4 §4.13): linear arithmetic over the native numbers.

mod atoms;
mod forms;
mod goal;
mod hand;
pub mod kit;
mod lemmas;
mod list;
mod means;
mod proof;
mod read;
mod rules;
mod solve;
mod told;
pub mod write;

use crate::list::Function;
use crate::no::{Class, Part};
use crate::{Given, Made, No, Res, Tc};
use antt_values::{Cx, Limit, Map, Stopped, Tm, Val};
use means::{FUNCTIONS, Later, PAST};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;

/// What search grants for one goal. A goal with many parts has as much.
pub const SHARE: u64 = 3_000_000;
/// The steps that all questions of one search have for lemmas.
const FOR_LEMMAS: u64 = 2_000_000;

/// What one call, or one question of search's, works with.
struct Call<'c, 'a, 'h> {
    tc: &'c mut Tc<'a, 'h>,
    kit: kit::Kit,
    cx: Cx,
    goal: Val,
    for_search: bool,
    /// the count of steps past which a question of search's is given up
    give_up_at: u64,
    known: read::Known,
    proofs: proof::Proofs,
    lemmas: lemmas::Known,
    list: Vec<list::Listed>,
    /// the list's rules and lemmas, once they are read
    listed: Option<Rc<[Rc<rules::Lemma>]>>,
    hand: hand::Hand,
    place: goal::Place,
    plans: goal::Plans,
    later: Later,
    /// a part was not read in which a function at hand may end
    a_function_may_turn: bool,
    /// a field that the look for such a function did not enter
    large: Option<(Cx, Val)>,
    /// By context and statement: the proofs; and by the reading and whether the counts were on, what came of the first means.
    proved: Map<(Val, Val), Tm>,
    bases: Map<(Val, Val, u8, bool), Rc<means::Base>>,
}

impl<'c, 'a, 'h> Call<'c, 'a, 'h> {
    fn new(tc: &'c mut Tc<'a, 'h>, kit: kit::Kit, (cx, goal): (Cx, Val), for_search: bool) -> Self {
        let (known, proofs, lemmas, list, listed, hand) = Default::default();
        let (place, plans, later, a_function_may_turn, large, proved, bases) = Default::default();
        Call {
            tc,
            kit,
            cx,
            goal,
            for_search,
            give_up_at: u64::MAX,
            known,
            proofs,
            lemmas,
            list,
            listed,
            hand,
            place,
            plans,
            later,
            a_function_may_turn,
            large,
            proved,
            bases,
        }
    }

    /// What `work` gives, unless it is seen to have passed these steps. One long computation is left to search, which says so.
    fn on_a_share<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        self.give_up_at = self.tc.steps() + steps;
        let (doing, notes) = (self.tc.doing.clone(), self.tc.notes.len());
        let work = |it: &mut Self| crate::tc::not_too_deep(it, |it| it.tc, work);
        let done = antt_values::view::catch(self, |it| it.tc.m, work);
        match (done, std::mem::replace(&mut self.give_up_at, u64::MAX)) {
            (Ok(None), _) => antt_values::limit::limit(Limit::Nesting),
            (Ok(done), _) => done,
            (Err(Stopped::Broke), 0) => {
                self.tc.doing = doing;
                self.tc.notes.truncate(notes);
                None
            }
            (Err(stopped), _) => stopped.go_on(),
        }
    }

    /// It unwinds as a fault does, with a mark: a limit would be taken for that of an allowance, or end the task.
    fn keeps_to_its_share(&mut self) {
        if self.give_up_at != u64::MAX && self.tc.steps() > self.give_up_at {
            self.give_up_at = 0;
            Stopped::Broke.go_on()
        }
    }

    fn of_search(tc: &'c mut Tc<'a, 'h>, at: (Cx, Val), pieces: &[kit::Piece]) -> Option<Self> {
        let kit = kit::Kit::of(tc, pieces)?;
        Some(Call::new(tc, kit, at, true))
    }
}

/// The tactic. It finds `arith` in its list, or among what the host hands over unlisted.
pub fn omega(tc: &mut Tc, given: Given) -> Res<Made> {
    let (cx, goal) = (tc.cx, tc.goal);
    tc.doing = Part::Form("omega-solving", vec![("way", Part::List(Vec::new()))]);
    let (pieces, others) = kit::apart(tc, given.list.into_iter().flatten().chain(given.own));
    let kit = kit::Kit::of(tc, &pieces);
    let kit = kit.ok_or_else(|| told::no(Class::CallIllFormed, "omega-has-no-kit", tc.at))?;
    if let Some(it) = others.iter().find(|it| it.back) {
        let no = told::no(Class::EntryUnusable, "omega-mark-on-an-entry", it.at);
        return Err(no.with("entry", Part::Text(it.whole)));
    }
    // (a hole behind a `let` has a name)
    let shown = |tc: &mut Tc| {
        let written = tc.first_open(cx, goal).map(|_| tc.m.quote(cx, goal));
        tc.m.first_in_term(written?)
    };
    if let Some(open) = hand::unknown(tc, cx, goal).or_else(|| shown(tc)) {
        return Err(told::not_determined(tc, (goal, "the goal", tc.at), open));
    }
    let mut call = Call::new(tc, kit, (cx, goal), false);
    (call.later.past, call.later.functions) = (PAST, FUNCTIONS);
    (call.later.lemmas, call.later.by_lemmas) = (u64::MAX, true);
    call.take_the_list(others)?;
    let done = catch_unwind(AssertUnwindSafe(|| call.all_passes())).unwrap_or_else(|stop| {
        call.tc.doing = told::doing(&mut call);
        resume_unwind(stop)
    });
    let proof = call.with_what_is_unread(done)?;
    Ok(Made::of(proof))
}

/// What [`closes`] comes to.
pub enum Closed {
    Proof(Tm),
    /// no goal for `omega`
    NotRead,
    Refused(Box<No>),
    /// the share that ran out
    GaveUp(u64),
}

/// Search asks for a proof of a type of a context. The first try goes by what is in reach, by `listed` (values with their types) and by
/// fields; the second adds `lemmas`, which are dear to make, and the functions at hand. `spent` counts what second tries have taken
/// for the one and for the other.
pub fn closes(
    tc: &mut Tc,
    at: (Cx, Val),
    (pieces, fits): (&[kit::Piece], u64),
    listed: &[(Val, Val)],
    lemmas: &mut dyn FnMut(&mut Tc) -> Vec<Function>,
    spent: &mut [u64; 2],
) -> Res<Closed> {
    let share = |n: u64| n * fits.clamp(100, 1000) / 1000;
    let Some(mut call) = Call::of_search(tc, at, pieces) else {
        return Ok(Closed::NotRead);
    };
    let alone = |call: &mut Call| {
        call.take_values(listed);
        call.pass()
    };
    let first = match call.on_a_share(share(SHARE), alone) {
        None => return Ok(Closed::GaveUp(share(SHARE))),
        Some(Ok(proof)) => return Ok(Closed::Proof(proof)),
        Some(Err(no)) if no.code == told::TOO_MANY_PARTS => return Ok(Closed::Refused(no)),
        Some(Err(no)) => no,
    };
    let left =
        [(FOR_LEMMAS, spent[0]), (FUNCTIONS, spent[1])].map(|it| share(it.0).saturating_sub(it.1));
    let with_lemmas = |call: &mut Call| {
        let all = if left[0] > 0 {
            lemmas(call.tc)
        } else {
            Vec::new()
        };
        call.take_functions(all);
        (
            [call.later.lemmas, call.later.functions],
            call.later.by_lemmas,
        ) = (left, true);
        call.all_passes()
    };
    let from = call.tc.steps();
    let second = crate::tc::within(&mut call, |it| it.tc, left[0] + left[1], with_lemmas);
    let functions = left[1] - call.later.functions.min(left[1]);
    spent[0] += (call.tc.steps() - from).saturating_sub(functions);
    spent[1] += functions;
    Ok(match second.unwrap_or(Err(first)) {
        Ok(proof) => Closed::Proof(proof),
        Err(no) if no.code == told::NOT_READ => Closed::NotRead,
        Err(no) => Closed::Refused(no),
    })
}

/// Advice for search's refusal: an equation with a flag at hand, like `t ≡ true`, of which nothing could be made, by its type.
pub fn flag_advice(
    tc: &mut Tc,
    cx: Cx,
    pieces: &[kit::Piece],
    listed: &[(Val, Val)],
    lemmas: Vec<Function>,
) -> Option<Val> {
    let mut call = Call::of_search(tc, (cx, Val::NONE), pieces)?;
    call.take_values(listed);
    call.take_functions(lemmas);
    (call.later.lemmas, call.later.by_lemmas) = (FOR_LEMMAS, true);
    let mut laid = call.laid_out(true);
    call.add_fields(cx, true, &mut laid);
    call.turn(&laid.items);
    call.flag(&laid.items)
}
