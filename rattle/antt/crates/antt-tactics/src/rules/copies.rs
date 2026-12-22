// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The copies of a lemma: one for each choice of givens that fit its arguments at declared record types.

use super::{Copied, Given, Premise, Unopened, bare_lambda};
use crate::fields::declared_record;
use crate::lemma::{Arg, argument_of, open_of};
use crate::matcher::{Binds, Var, Vars};
use crate::tc::Tc;
use antt_values::{Level, RecId, Set, Val};
use std::rc::Rc;

/// A lemma's arguments, all open, and what its type ends in.
pub type Laid = (Vec<Arg>, Val);

/// The givens whose types are declared records.
pub fn at_records(tc: &mut Tc, givens: &[Given]) -> Vec<(usize, RecId)> {
    let at = |(n, it): (usize, &Given)| {
        let ty = tc.m.force(it.ty);
        Some((n, declared_record(tc.m, ty)?))
    };
    givens.iter().enumerate().filter_map(at).collect()
}

/// Givens for some of the arguments, with what their types show.
#[derive(Clone, Default)]
struct Choice {
    values: Vec<Option<Val>>,
    /// the values that cannot be held to their types yet
    waits: Vec<bool>,
    levels: Vec<(u32, Level)>,
    by: Vec<usize>,
}

/// A given whose type fits an argument's.
struct Fit {
    given: usize,
    /// what the type shows outside binders
    plain: Binds,
    /// and under them; `None`: there it does not fit
    deep: Option<Binds>,
}

fn fit(tc: &mut Tc, vars: Vars, wanted: Val, (given, its): (usize, Val)) -> Option<Fit> {
    let (cx, mut plain) = (tc.cx, Binds::default());
    if !tc.instance(cx, vars, (wanted, its), &mut plain) {
        tc.m.conv_ty(cx.depth as usize, wanted, its).then_some(())?;
        plain = Binds::default();
    }
    let mut deep = plain.clone();
    deep.in_a_type = true;
    let fits = !plain.unread || tc.read_on(cx, vars, (wanted, its), &mut deep).is_some();
    let deep = fits.then_some(deep);
    Some(Fit { given, plain, deep })
}

impl Choice {
    /// With `given` for argument `k`. What its type shows takes the place of what was chosen before.
    fn and(
        &self,
        tc: &mut Tc,
        (of, args): (&Unopened, &[Arg]),
        (k, given, value): (usize, usize, Val),
        shown: &Binds,
    ) -> Option<Choice> {
        let mut it = self.clone();
        for &(p, l) in &shown.levels {
            match it.levels.iter().find(|had| had.0 == p) {
                Some(had) => (had.1 == l).then_some(())?,
                None => it.levels.push((p, l)),
            }
        }
        for &(key, v) in &shown.terms {
            let v = bare_lambda(tc, v);
            it.values[argument_of(args, key)?] = Some(v);
        }
        it.values[k] = Some(value);
        it.by.push(given);
        let lemma = (&of.lemma, of.ty);
        it.waits = tc.looked_over(tc.cx, lemma, &of.levels, &it.values, &it.levels)?;
        Some(it)
    }
}

/// A premise may stay open although a given fits, if matching the conclusion already tells each variable and level of its type.
fn is_left_to_need(tc: &mut Tc, plain: &Copied, (k, var): (usize, Var), end: Val) -> bool {
    plain.premise(tc).get(k) == Some(&true) && {
        let [its, all] = [var.ty, end].map(|it| plain.shown_in(tc, it));
        its.terms.iter().all(|it| all.of(it.0).is_some())
            && (its.levels.iter()).all(|it| all.has_each_of(&[it.0]))
    }
}

fn copy(of: &Unopened, args: Vec<Arg>, chosen: Choice) -> Copied {
    let those = |waiting: bool| {
        let value = |k: usize| {
            let waits = chosen.waits.get(k) == Some(&true);
            chosen.values.get(k)?.filter(|_| waits == waiting)
        };
        Vec::from_iter((0..args.len()).map(value))
    };
    let (settled, proposed) = (those(false), those(true));
    Copied {
        lemma: of.lemma.clone(),
        entry: of.entry,
        whole: of.ty,
        in_brackets: of.in_brackets.clone(),
        levels: of.levels.clone(),
        open: open_of(&args),
        args,
        premise: Rc::new(Premise {
            ty: of.ty,
            settled: settled.clone(),
            known: Default::default(),
        }),
        settled,
        proposed,
        settled_levels: chosen.levels,
        settled_by: chosen.by,
    }
}

/// The copies in their order, each with what its type ends in. `records`: [`at_records`] of the givens.
pub fn copies(
    tc: &mut Tc,
    (of, (args, end)): (&Unopened, Laid),
    (givens, records): (&[Given], &[(usize, RecId)]),
    at_need: bool,
) -> Vec<(Copied, Val)> {
    let plain = copy(of, args, Choice::default());
    if records.is_empty() {
        return vec![(plain, end)];
    }
    let mut fits = Vec::new();
    for (k, arg) in plain.args.iter().enumerate() {
        let Some(var) = arg.open() else { continue };
        let ty = tc.m.force(var.ty);
        let record = declared_record(tc.m, ty);
        let of_it = records.iter().filter(|it| Some(it.1) == record);
        let fit = |it: &(usize, RecId)| fit(tc, plain.vars(false), var.ty, (it.0, givens[it.0].ty));
        let all = Vec::from_iter(of_it.filter_map(fit));
        if !(all.is_empty() || at_need && is_left_to_need(tc, &plain, (k, var), end)) {
            fits.push((k, all));
        }
    }
    if fits.is_empty() {
        return vec![(plain, end)];
    }
    let chosen = |tc: &mut Tc, deep: bool| {
        let values = vec![None; plain.args.len()];
        let mut choices = vec![Choice {
            values,
            ..Choice::default()
        }];
        for (k, all) in &fits {
            let mut more = Vec::new();
            for it in all {
                let shown = it.deep.as_ref().filter(|_| deep).unwrap_or(&it.plain);
                let given = (*k, it.given, givens[it.given].val);
                let and = |was: &Choice| was.and(tc, (of, &plain.args), given, shown);
                more.extend(choices.iter().filter_map(and));
            }
            // (where a part under a binder does not fit, another value may be meant)
            if more.is_empty() || deep && all.iter().any(|it| it.deep.is_none()) {
                more.append(&mut choices);
            }
            choices = more;
        }
        choices
    };
    // first with what shows under binders, then those without it that are new
    let mut choices = chosen(tc, true);
    let shows_more = |it: &Fit| {
        let count = |it: &Binds| it.terms.len() + it.levels.len();
        (it.deep.as_ref()).is_some_and(|deep| count(deep) > count(&it.plain))
    };
    if fits.iter().flat_map(|it| &it.1).any(shows_more) {
        let mut had = Set::from_iter(choices.iter().map(|it| it.values.clone()));
        let plain = chosen(tc, false).into_iter();
        choices.extend(plain.filter(|it| had.insert(it.values.clone())));
    }
    let laid = |it: Choice| {
        if it.by.is_empty() {
            return (plain.clone(), end);
        }
        let held = it.values.iter().zip(&it.waits);
        let settled = Vec::from_iter(held.map(|(v, waits)| v.filter(|_| !waits)));
        let (args, end) = tc.open_some(of.ty, &settled, usize::MAX);
        (copy(of, args, it), end)
    };
    choices.into_iter().map(laid).collect()
}
