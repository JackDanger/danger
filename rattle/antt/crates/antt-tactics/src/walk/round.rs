// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A round of `simp`, in which each place is offered after its parts; and the goal with calls written out.

use super::visit::{Is, MAY_HIDE, Order, PASSED_CASES, Place, Role, Seeker, Seen, Walk, folded};
use super::{Here, How, Quiet, Round, Rules, Ty, typed_by_itself};
use crate::calls::{Reading, Shown};
use crate::{Res, Tc};
use antt_values::{Cx, DefId, Subst, Tag, Tm, Val, View};

/// The seeker of a round: it offers each place of known type to the rules.
struct Offers<'r> {
    rules: &'r mut dyn Rules,
    not_inside: Option<u64>,
    apart: bool,
    breaks_off_at: u64,
    /// the round has given up
    cut: bool,
    /// how many places were left alone because they are frozen
    frozen: u64,
    /// what the faces around assume of the call's context
    assumed: Val,
    out: Round,
}

/// The counters before a value is visited.
#[derive(Clone, Copy)]
struct Gauge {
    counts: (u64, u32),
    stirred: u64,
    lacked: u32,
    frozen: u64,
}

/// How the visit moved them, which a reuse has to repeat.
#[derive(Clone)]
struct Moved {
    asked: bool,
    fits: u32,
    /// `LACKED` and `INSIDE`
    lack: u8,
}

/// Bits beside the walk's marks: look-ups were barred somewhere in the value; and the value itself lay inside `⦃ ⦄`.
const LACKED: u8 = 4;
const INSIDE: u8 = 8;

impl Offers<'_> {
    /// Those bits, of the visit since `before`.
    fn lack(w: &Walk<Self>, tc: &Tc, before: Gauge) -> u8 {
        match tc.matcher.lacked != before.lacked {
            true if w.inside => LACKED | INSIDE,
            true => LACKED,
            false => 0,
        }
    }

    /// Look-ups are barred at the place in hand.
    fn bars(w: &Walk<Self>, tc: &mut Tc) -> bool {
        w.inside && w.s.not_inside.is_some_and(|it| tc.steps() >= it) && !tc.gives_a_value()
    }

    /// Whether an earlier result holds here. One for which look-ups were barred holds only where they are barred too, and counts again.
    fn lacks_again(w: &Walk<Self>, tc: &mut Tc, lack: u8) -> bool {
        let barred = w.s.not_inside.is_some() && (lack & INSIDE == 0 || Offers::bars(w, tc));
        tc.matcher.lacked += u32::from(barred && lack & LACKED != 0);
        barred || lack & LACKED == 0
    }

    /// The key of the value's note between rounds. A V type's equivalence has none: its visit turns on its role.
    fn quiet(w: &Walk<Self>, tc: &Tc, p: &Place, v: Val) -> Option<Quiet> {
        let apart = is_a_word(v) || matches!(p.role, Role::Equivalence(_) | Role::Map(_));
        (!apart).then_some(())?;
        let ty = if typed_by_itself(tc, v) {
            Ty::Type
        } else {
            p.ty
        };
        let bits = [
            matches!(p.ty, Ty::Of(_)),
            w.reading.held,
            w.reading.computed,
            w.cases,
        ];
        let bits = (bits.iter()).fold(0, |all, &it| all << 1 | u32::from(it));
        Some((v, ty, w.s.assumed, bits))
    }
}

/// Nothing is remembered of it: to offer it costs no more than to look it up.
fn is_a_word(v: Val) -> bool {
    matches!(v.tag(), Tag::Imm | Tag::Nat | Tag::Dim | Tag::Con0)
}

/// What tells `cx` apart if it assumes more of the call's context than the call does; else `NONE`.
fn assumed(tc: &mut Tc, cx: Cx) -> Val {
    let (call, front) = (tc.of_the_call, tc.m.cut(cx.env.list, tc.of_the_call.depth));
    match front == call.env.list && cx.held() == call.held() {
        true => Val::NONE,
        false => tc.m.mk_tuple([front, cx.env.lv.word()]),
    }
}

impl Seeker for Offers<'_> {
    const ORDER: Order = Order::Round;
    const ANNOTATES: bool = false;
    type Gauge = Gauge;
    type Kept = Moved;

    fn passes_by(w: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val) -> bool {
        w.stop
    }

    fn passes_by_at(w: &mut Walk<Self>, tc: &mut Tc, _: &Place) -> bool {
        if tc.steps() > w.s.breaks_off_at {
            (w.s.cut, w.stop) = (true, true);
        }
        w.stop
    }

    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
        let Ty::Of(ty) = p.ty else { return Ok(None) };
        if w.s.rules.frozen(p.way) {
            w.s.frozen += 1;
            return Ok(None);
        }
        let part = match is {
            Is::Applied => Some(false),
            Is::AtDimensions => Some(true),
            _ => None,
        };
        let head = if is == Is::Whole { v } else { tc.head_of(v) };
        let stuck_call = match tc.m.view(head) {
            head if part.is_some() => matches!(head, View::Call(..) | View::Rigid(..)),
            View::Call(..) => tc.read(head, w.reading).stuck,
            _ => v.neutral() && tc.read(v, w.reading).stuck,
        };
        let here = Here {
            cx: p.cx,
            v,
            ty,
            part,
            stuck_call,
            face: w.face.id,
            under: w.face.under,
            way: p.way,
            inside: Offers::bars(w, tc),
        };
        // (a side condition may walk goals of its own)
        let names = tc.ways.anew();
        let new = w.s.rules.at(tc, &here);
        tc.ways.goes_on(names);
        let new = new?;
        w.count = w.count.saturating_add(new.is_some().into());
        Ok(new)
    }

    fn tries(w: &mut Walk<Self>, _: &mut Tc, is: Is) -> bool {
        matches!(is, Is::Projected | Is::Eliminated)
            || w.s.rules.tries_parts(is == Is::AtDimensions)
    }

    fn gauge(w: &mut Walk<Self>, tc: &mut Tc) -> Gauge {
        Gauge {
            counts: w.s.rules.counts(),
            stirred: w.s.rules.stirred(),
            lacked: tc.matcher.lacked,
            frozen: w.s.frozen,
        }
    }

    fn keeps(
        w: &mut Walk<Self>,
        tc: &mut Tc,
        p: &Place,
        before: Gauge,
        new: Option<Tm>,
    ) -> Option<Moved> {
        let shared = !(is_a_word(folded(tc, p.v)) || w.s.apart && new.is_some());
        (shared && w.s.frozen == before.frozen).then_some(())?;
        let now = w.s.rules.counts();
        Some(Moved {
            asked: now.0 != before.counts.0,
            fits: before.counts.1.saturating_sub(now.1),
            lack: Offers::lack(w, tc, before) * u8::from(w.inside),
        })
    }

    fn holds_there_alone(it: &Moved) -> bool {
        it.asked
    }

    fn again(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, seen: &Seen<Moved>) -> bool {
        let it = &seen.own;
        if !Offers::lacks_again(w, tc, it.lack) {
            return false;
        }
        w.s.rules.again(it.asked, it.fits);
        if let (Some(t), Ty::Of(ty)) = (seen.new, p.ty) {
            w.s.out.shared.push((p.cx, t, ty));
        }
        true
    }

    fn is_quiet(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> bool {
        let note = Offers::quiet(w, tc, p, v).and_then(|it| w.s.rules.quiet(it, None));
        let note = note.filter(|&it| Offers::lacks_again(w, tc, it));
        w.marks |= note.unwrap_or(0) & (PASSED_CASES | MAY_HIDE);
        note.is_some()
    }

    fn anew(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let before = Offers::gauge(w, tc);
        let new = w.anew(tc, p, v)?;
        let still = w.s.rules.stirred() == before.stirred && w.s.frozen == before.frozen;
        if new.is_none()
            && still
            && !w.stop
            && let Some(it) = Offers::quiet(w, tc, p, v)
        {
            let note = w.marks | Offers::lack(w, tc, before);
            w.s.rules.quiet(it, Some(note));
        }
        Ok(new)
    }

    fn under<'x, T>(
        w: &mut Walk<'x, Self>,
        tc: &mut Tc,
        s: Subst,
        work: impl FnOnce(&mut Walk<'x, Self>, &mut Tc) -> T,
    ) -> T {
        let outer = w.s.assumed;
        if tc.assumes_of_the_call(s) {
            w.s.assumed = tc.m.mk_tuple([outer, s.word]);
        }
        let done = work(w, tc);
        w.s.assumed = outer;
        done
    }

    fn writes_cases(w: &mut Walk<Self>, tc: &mut Tc, cx: Cx, t: Tm) -> Res {
        if w.is_too_large(tc, (t, cx.depth), w.start.depth - 1) {
            (w.s.cut, w.stop) = (true, true);
        }
        Ok(())
    }

    fn is_waited_on(w: &mut Walk<Self>, t: Tm) {
        w.s.out.waited_on.insert(t);
    }

    fn goes_inside(w: &mut Walk<Self>, tc: &mut Tc, head: Val, k: usize) -> bool {
        w.s.not_inside.is_some() && tc.in_brackets(head, k)
    }
}

/// Offers the places of the type `goal` to the rules, each after all that lies within it, and rebuilds the goal over their answers. Those are
/// terms over the dimension that stands last in `cx`. For `plain` see [`crate::motive::Target::plain`].
pub fn round(
    tc: &mut Tc,
    (cx, goal): (Cx, Val),
    (how, plain): (How, bool),
    rules: &mut dyn Rules,
) -> Res<Round> {
    let offers = Offers {
        rules,
        not_inside: how.not_inside,
        apart: how.apart,
        breaks_off_at: how.breaks_off_at,
        cut: false,
        frozen: 0,
        assumed: assumed(tc, cx),
        out: Round::default(),
    };
    let reading = Reading {
        opened: how.opened,
        held: how.held,
        computed: how.computed,
        by_clauses: false,
        round: true,
    };
    let mut w = Walk::new(offers, cx, reading, (how.cases, plain));
    let body = w.over(tc, goal)?;
    tc.matcher.cut_short.update(|was| was || w.s.cut);
    Ok(Round {
        body: body.filter(|_| !w.s.cut),
        places: w.count,
        passed_cases: w.marks & PASSED_CASES != 0,
        may_hide: w.marks & MAY_HIDE != 0,
        ..w.s.out
    })
}

/// The seeker of [`settled`]: it replaces calls by what they show, and nothing else.
struct Settles {
    computed: bool,
}

impl Settles {
    /// The form that is shown, and whether it is to be written though no part of it changes.
    fn form(w: &Walk<Self>, tc: &mut Tc, v: Val) -> (Shown, bool) {
        let (mut shown, mut opened) = (tc.shown(v, w.reading), Vec::new());
        if w.s.computed {
            let fired = shown.fired;
            return (shown, fired);
        }
        while let Some(d) = shown.call.map(|it| DefId(tc.m.aux(it)))
            && !opened.contains(&d)
            && tc.waits_on_a_field(shown.v)
        {
            opened.push(d);
            let opened = &opened[..];
            shown = tc.shown(
                shown.v,
                Reading {
                    opened,
                    round: false,
                    ..w.reading
                },
            );
        }
        (shown, !opened.is_empty())
    }
}

impl Seeker for Settles {
    const ORDER: Order = Order::Round;
    const TRIES_UNTYPED: bool = true;
    type Gauge = ();
    type Kept = ();

    fn passes_by(_: &mut Walk<Self>, _: &mut Tc, _: Cx, _: Val) -> bool {
        false
    }

    fn at(w: &mut Walk<Self>, tc: &mut Tc, p: &Place, v: Val, is: Is) -> Res<Option<Tm>> {
        let (shown, gives_way) = Settles::form(w, tc, v);
        Ok((gives_way && is == Is::Whole).then(|| w.keep(tc, p.cx, shown.v, p.ty)))
    }

    fn tries(_: &mut Walk<Self>, _: &mut Tc, _: Is) -> bool {
        false
    }

    fn gauge(_: &mut Walk<Self>, _: &mut Tc) {}

    fn keeps(_: &mut Walk<Self>, _: &mut Tc, _: &Place, _: (), _: Option<Tm>) -> Option<()> {
        Some(())
    }

    fn again(_: &mut Walk<Self>, _: &mut Tc, _: &Place, _: &Seen<()>) -> bool {
        true
    }

    fn shown(w: &mut Walk<Self>, tc: &mut Tc, v: Val) -> Res<Shown> {
        Ok(Settles::form(w, tc, v).0)
    }
}

/// Another spelling of `ty`, on which `simp` may begin again. Under `computed` every call that has taken a step is replaced by the form in
/// which a first round meets it. Otherwise the calls are unfolded that are handed a variable whole and are blocked by one of its fields.
/// `None`: the spelling would be the same, or the walk was refused.
pub fn settled(tc: &mut Tc, cx: Cx, ty: Val, computed: bool) -> Option<Val> {
    let reading = Reading {
        opened: &[],
        held: false,
        computed: false,
        by_clauses: false,
        round: true,
    };
    let mut w = Walk::new(Settles { computed }, cx, reading, (false, false));
    let body = w.over(tc, ty).ok()??;
    Some(tc.m.eval_in(cx.env, body))
}
