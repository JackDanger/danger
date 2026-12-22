// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Congruences, `(X ↔ Y) → (F X ↔ F Y)`: they carry a function through a former that is no function type or product.

use super::Converses;
use super::carry::{Part, Step, pair, tuple};
use super::round::Walk;
use crate::lemma::{Arg, argument_of};
use crate::matcher::{Binds, Last};
use crate::no::Res;
use crate::rules::{Equation, Gives};
use crate::simp::apply::{Applies, Instance, Place, Why};
use crate::tc::Tc;
use crate::walk::Way;
use antt_values::{Binder, Cx, Tm, Val};

/// The premises that lead inside.
pub struct Congruence(Vec<Premise>);

/// A premise `X ↔ Y` between two arguments, of which the side that is found shows just `X`. The numbers count among the arguments.
#[derive(Clone, Copy)]
struct Premise {
    at: usize,
    shown: usize,
    other: usize,
    /// it is `Y ↔ X`
    turned: bool,
}

pub fn of<'e>(tc: &mut Tc, it: &'e Equation) -> Option<&'e Congruence> {
    let look = || {
        // (a side that computes to its variable would lead to the place again)
        (it.gives == Gives::Iff && it.of.open.len() > 2 && it.heads.last != Last::Any)
            .then_some(())?;
        let (args, mut shows) = (&it.of.args, None);
        let mut premise = |(at, arg): (usize, &Arg)| {
            let (a, b) = tc.converse(tc.cx, arg.open()?.ty)?;
            let [a, b] = [a, b].map(|side| {
                let side = tc.fold(side);
                tc.key_of(side)
            });
            let shows = shows.get_or_insert_with(|| it.of.shown_in(tc, it.from));
            let turned = shows.of(b?).is_some();
            let [a, b] = [argument_of(args, a?)?, argument_of(args, b?)?];
            let [shown, other] = if turned { [b, a] } else { [a, b] };
            let is_shown = |j: usize| args[j].open().is_some_and(|it| shows.of(it.key).is_some());
            (is_shown(shown) && !is_shown(other)).then_some(Premise {
                at,
                shown,
                other,
                turned,
            })
        };
        let all = Vec::from_iter(args.iter().enumerate().filter_map(&mut premise));
        (!all.is_empty()).then_some(Congruence(all))
    };
    it.known.congruence.get_or_init(look).as_ref()
}

/// By the first congruence among these equations beneath which something changes, and which is typed at what that leaves.
pub fn through(walk: &mut Walk, tc: &mut Tc, all: &[usize], at: &Place, way: Way) -> Res<Part> {
    let equations = walk.rules.has.equations.clone();
    for &n in all {
        let it = &equations[n];
        let Some(leads) = of(tc, it) else {
            continue;
        };
        let Some(noted) = walk.rules.fit(tc, n, at) else {
            continue;
        };
        let Some(shown) = shown(tc, it, leads, at, &noted) else {
            continue;
        };
        let mut parts = Vec::with_capacity(shown.len());
        for (&x, premise) in shown.iter().zip(&leads.0) {
            parts.push(walk.place(tc, at.cx, x, way.further(premise.at as u32))?);
        }
        if parts.iter().all(Option::is_none) {
            continue;
        }
        let beneath = Vec::from_iter(leads.0.iter().copied().zip(shown).zip(parts));
        match applied(tc, (it, noted), at, &walk.steps, &beneath) {
            Ok(by) => {
                let left = tc.m.quote(at.cx, by.to);
                let beneath = beneath.iter().filter_map(|it| it.1).collect();
                return Ok(Some(walk.made(n, at, way, (by, left), beneath)));
            }
            Err(Some(why)) => walk.rules.told.not_applied(n, why),
            Err(None) => {}
        }
    }
    Ok(None)
}

/// What the place shows for the premises' sides, if these are types.
fn shown(
    tc: &mut Tc,
    it: &Equation,
    leads: &Congruence,
    at: &Place,
    noted: &Binds,
) -> Option<Vec<Val>> {
    let one = |premise: &Premise| {
        let x = noted.of(it.of.args[premise.shown].open()?.key)?;
        let its = tc.type_in(at.cx, x)?;
        tc.m.force(its).as_universe().map(|_| x)
    };
    leads.0.iter().map(one).collect()
}

/// Each premise with the type that its side shows, and what has become of that.
type Beneath = [((Premise, Val), Part)];

fn universe(tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
    let level = tc.m.sort_of(cx.depth, ty).level().ok()?;
    Some(tc.m.universe_at(level))
}

/// The instance at what has become of the premises' sides. Their proofs are not checked here: each is a checked instance, or is
/// checked with the round's function.
fn applied(
    tc: &mut Tc,
    (it, mut noted): (&Equation, Binds),
    at: &Place,
    steps: &[Step],
    beneath: &Beneath,
) -> Result<Instance, Option<Why>> {
    const DOES_NOT_TAKE: Option<Why> = Some(Why::CongruenceDoesNotTake);
    let (of, cx, depth) = (&it.of, at.cx, at.cx.depth as usize);
    let inside = |j| beneath.iter().any(|it| j == it.0.0.at || j == it.0.0.other);
    let unshown = |(j, arg): (usize, &Arg)| {
        (arg.open()).is_some_and(|var| noted.of(var.key).or(of.proposed[j]).is_none()) && !inside(j)
    };
    if of.args.iter().enumerate().any(unshown) {
        return Err(Some(Why::CongruenceNotShown));
    }
    let mut proofs: Vec<Option<Tm>> = vec![None; of.args.len()];
    for &((premise, x), part) in beneath {
        let var = of.args[premise.other].open().ok_or(None)?;
        let y = part.map_or(x, |k| tc.m.later_in(cx.env, steps[k].left));
        if let Some(had) = noted.of(var.key) {
            let same = tc.m.conv_ty(depth, had, y);
            same.then_some(()).ok_or(DOES_NOT_TAKE)?;
        } else {
            let universe = universe(tc, cx, y).ok_or(DOES_NOT_TAKE)?;
            let takes = of.levels.is_empty()
                || tc.instance(cx, of.vars(false), (var.ty, universe), &mut noted);
            takes.then_some(()).ok_or(DOES_NOT_TAKE)?;
            noted.terms.push((var.key, y));
        }
        proofs[premise.at] = Some(match part {
            Some(k) => pair(tc, steps, k, premise.turned),
            None => {
                let (x, body) = (tc.m.name("x"), tc.m.out().var(0));
                let same = tc.m.out().lam(x, Binder::Term, body);
                tuple(tc, &[same; 2])
            }
        });
    }
    let own = (of.levels_by(tc, cx, &noted)).ok_or(Some(Why::LevelNotShown))?;
    let (head, mut ty) = tc.lemma_at(cx, of, &own).ok_or(None)?;
    let ill_typed = || Some(Why::ill_typed(of));
    let mut args = Vec::with_capacity(of.args.len());
    for (j, arg) in of.args.iter().enumerate() {
        let (dom, pi) = tc.term_pi(ty).ok_or(None)?;
        let (x, written) = match (proofs[j], *arg) {
            (Some(proof), _) => (tc.m.later_in(cx.env, proof), proof),
            // (it was held to its type when the list was read, but for the levels)
            (None, Arg::Settled(x)) if own.is_empty() || tc.held(cx, x, dom) => {
                (x, tc.m.quote_at(cx, x, dom))
            }
            (None, Arg::Settled(_)) => return Err(ill_typed()),
            (None, Arg::Open(var)) => {
                let x = noted.of(var.key).or(of.proposed[j]).ok_or(None)?;
                let side = |it: &((Premise, _), _)| j == it.0.0.shown || j == it.0.0.other;
                let held = match beneath.iter().any(side) {
                    true => universe(tc, cx, x).is_some_and(|it| tc.m.conv_ty(depth, it, dom)),
                    false => tc.held(cx, x, dom),
                };
                held.then_some(()).ok_or_else(ill_typed)?;
                (x, tc.m.quote_at(cx, x, dom))
            }
        };
        ty = tc.m.pi_cod(pi, x);
        args.push(written);
    }
    let (a, b) = tc.converse(cx, ty).ok_or(None)?;
    let (from, to) = if it.back { (b, a) } else { (a, b) };
    tc.m.conv_ty(depth, at.v, from).then_some(()).ok_or(None)?;
    Ok(Instance {
        proof: tc.app(head, &args),
        to,
        by_eta: noted.shown_by_eta,
        used: of.settled_by.clone(),
        served: Default::default(),
    })
}
