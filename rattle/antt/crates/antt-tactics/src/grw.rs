// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `grw` (s4 §4.13): a goal `R a b` is rewritten by the rules of the list in turn. A transitivity splits the goal at a new middle, congruences
//! lead to the place, and the answer is the listed lemmas applied. It knows no relation but those of the list.

mod fit;
mod laws;
mod walk;

use crate::no::{Class, Part};
use crate::rules::quoted;
use crate::{Given, Made, No, Res, Tc};
use antt_tree::call::Remark;
use antt_tree::finding::Kind as Refusal;
use antt_values::Val;
use fit::{Applied, Call, Site, Unfit, Wanted};
use laws::{Kind, Law};
use walk::{SHOWN, Walk};

const LOOKED_UP: &str = "looked-up-or-written";
const AT_A_CALL: &str = "at-the-recursive-call";

/// A step, with the premise that it leaves.
type Split = (Applied, usize);

/// Why an entry gives no step at a goal.
enum NoStep {
    /// it reads the goal's sides, and the rule rewrites neither
    NothingRewritten,
    /// it does not serve as a transitivity here; if none does, that is what the refusal says
    PassedOver,
}

/// The rule's step on the left side of the goal, or else on the right, by the entry of this number.
fn through(tc: &mut Tc, walk: &mut Walk, number: usize, goal: Val) -> Result<Split, NoStep> {
    let (cx, law) = (tc.cx, &walk.call.laws[number]);
    let Kind::Transitivity {
        sides,
        middle,
        premises,
    } = law.kind
    else {
        return Err(NoStep::PassedOver);
    };
    let Some(mut shown) = walk.call.fits_all_of(tc, cx, law, goal) else {
        return Err(NoStep::PassedOver);
    };
    shown.forget(middle);
    if shown.lack_more_than(&[middle, premises[0], premises[1]]) {
        return Err(NoStep::PassedOver);
    }
    for back in [false, true] {
        let (near, premise) = (sides[usize::from(back)], premises[usize::from(back)]);
        let Some(old) = shown.value(near) else {
            return Err(NoStep::PassedOver);
        };
        let mut notes = shown.clone();
        notes.note(middle, old);
        let instance = match walk.call.settled(tc, cx, (number, notes), None) {
            Ok(instance) if tc.m.conv_ty(cx.depth as usize, instance.end, goal) => instance,
            Ok(_) | Err(Unfit::Untold) => return Err(NoStep::PassedOver),
            Err(_) => continue,
        };
        let statement = instance.types[premise];
        if tc.is_open(cx, statement) {
            continue;
        }
        let side = Site {
            cx,
            old,
            ty: instance.types[near],
            back,
            wanted: Wanted {
                of: &instance,
                premise,
                far: middle,
                bound: &[],
                names: &[],
                statement,
            },
        };
        let left = premises[usize::from(!back)];
        let made = walk
            .step(tc, &side, true)
            .and_then(|step| (walk.call).completed(tc, cx, (&side, step), Some(left)));
        if let Some(made) = made {
            return match tc.m.conv_ty(cx.depth as usize, made.0.end, goal) {
                true => Ok((made, left)),
                false => Err(NoStep::PassedOver),
            };
        }
    }
    Err(NoStep::NothingRewritten)
}

/// The refusal of what is open, if something is.
fn determined(tc: &mut Tc, ty: Val, what: &'static str, needs: &'static str) -> Res {
    let Some(open) = tc.first_open(tc.cx, ty) else {
        return Ok(());
    };
    let (kind, class) = (Refusal::RewriteUndetermined, Class::NotDeterminedYet);
    Err(
        No::new(kind, class, "grw-goes-by-what-is-not-determined", tc.at)
            .with("refusal", Part::Open(Part::Val(tc.cx, ty).into(), what))
            .with("needs", Part::Word(needs))
            .about(open),
    )
}

fn advice(bears: bool, code: &'static str) -> Part {
    if bears {
        Part::Word(code)
    } else {
        Part::Absent
    }
}

/// One rule's step, by the first transitivity that gives one.
fn step(
    tc: &mut Tc,
    call: &mut Call,
    (rule, congruences): (usize, &[usize]),
    goal: Val,
) -> Res<Split> {
    let (laws, mut walk, mut fitted) = (call.laws, Walk::new(call, rule, congruences), false);
    for k in 0..laws.len() {
        match through(tc, &mut walk, k, goal) {
            Ok(split) => return Ok(split),
            Err(NoStep::NothingRewritten) => fitted = true,
            Err(NoStep::PassedOver) => {}
        }
    }
    let (cx, told, rule) = (tc.cx, walk.told, &laws[rule]);
    if !fitted {
        determined(tc, goal, "the goal", "TheGoalsTwoSides")?;
        let is_one = |it: &&Law| matches!(it.kind, Kind::Transitivity { .. });
        let listed = laws.iter().find(is_one).map(|it| quoted(it.text));
        let (kind, code) = (Refusal::TacticRefused, "grw-no-transitivity-fits");
        return Err(No::new(kind, Class::NothingFound, code, tc.at)
            .with("goal", Part::Val(cx, goal))
            .with("listed", listed.unwrap_or(Part::Absent)));
    }
    determined(tc, goal, "the goal", "ASideOfTheGoal")?;
    let stopped = (told.stopped_at.iter().take(SHOWN)).map(|it| walk::shown(cx, it.1));
    let (kind, code) = (Refusal::RewriteNoOccurrence, "grw-rule-rewrites-nothing");
    Err(No::new(kind, Class::NothingFound, code, rule.at)
        .with("goal", Part::Val(cx, goal))
        .with("rule", quoted(rule.text))
        .with("back", Part::Flag(rule.back))
        .with(
            "an_instance_leaves_arguments_open",
            Part::Flag(told.leaves_open),
        )
        .with(
            "an_instance_runs_the_other_way",
            Part::Flag(told.runs_the_other_way),
        )
        .with("unfinished", told.unfinished.unwrap_or(Part::Absent))
        .with("stopped_at", Part::List(stopped.collect()))
        .with(
            "and_more_stopped",
            Part::Flag(told.stopped_at.len() > SHOWN),
        )
        .with("@vain", Part::Val(cx, goal))
        .with("@more", advice(call.missed, LOOKED_UP)))
}

/// Runs `grw`.
pub fn grw(tc: &mut Tc, given: Given) -> Res<Made> {
    let (laws, relations) = laws::read(tc, given.list.as_deref().unwrap_or_default())?;
    let (cx, call) = (tc.cx, &mut Call::new(&laws, &relations));
    let those = |kind| Vec::from_iter((0..laws.len()).filter(|&k| laws[k].kind == kind));
    let (rules, mut congruences) = (those(Kind::Rule), those(Kind::Congruence));
    if rules.is_empty() {
        let (kind, code) = (Refusal::TacticRefused, "grw-list-has-no-rule");
        return Err(No::new(kind, Class::CallIllFormed, code, given.list_at));
    }
    congruences.sort_by_key(|&k| laws[k].links.len());
    let (mut goal, mut steps) = (tc.goal, Vec::new());
    for rule in rules {
        let (made, left) = step(tc, call, (rule, &congruences), goal)?;
        goal = made.0.types[left];
        steps.push((made, left));
    }
    let mut term = match given.rests.first() {
        Some(&rest) => {
            if call.fired.wanted.get() {
                (tc.later).push((Remark::Advice, (tc.at, AT_A_CALL, Vec::new())));
            }
            let left = call.write(tc, cx, goal, Val::NONE);
            let left = tc.m.eval_in(cx.env, left);
            tc.rest(rest, Some(left))
        }
        None => {
            let what = "what is left of the goal after the last rule";
            determined(tc, goal, what, "WhatIsLeft")?;
            let code = "grw-no-reflexivity-closes-what-is-left";
            call.reflexivity(tc, cx, goal).ok_or_else(|| {
                No::new(Refusal::TacticRefused, Class::NothingFound, code, tc.at)
                    .with("left", Part::Val(cx, goal))
                    .with("@more", advice(call.missed, LOOKED_UP))
                    .with("@more", advice(call.fired.wanted.get(), AT_A_CALL))
            })?
        }
    };
    let rests = given.rests.len() as u32;
    for ((instance, mut args), left) in steps.into_iter().rev() {
        (args.iter_mut()).for_each(|t| *t = tc.m.shift(*t, rests));
        args[left] = term;
        let head = tc.m.shift(instance.head, rests);
        term = tc.app(head, &args);
    }
    Ok(Made::of(term))
}
