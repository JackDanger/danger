// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search of one side of a goal for the first place at which a rule applies.

use super::fit::{Applied, Call, Instance, Notes, Site, Step, Unfit, Wanted, is_of};
use super::laws::{Link, binder};
use crate::no::Part;
use crate::rules::quoted;
use crate::tc::Tc;
use crate::walk::typed_by_itself;
use antt_values::{Cx, Map, Name, Tag, Tm, Val};

/// How many of the places at which the walk stopped a refusal shows.
pub const SHOWN: usize = 3;

/// A place by its writing, its type if it does not tell that, its context and its direction.
type SiteKey = (Tm, Option<Tm>, Val, bool);

/// The same by value, which stays one under binders that it does not name, so that a way back through a binder shows; with what is wanted.
type ValueKey = (Val, Option<Val>, Val, bool);

/// A value in a refusal.
pub fn shown(cx: Cx, v: Val) -> Part {
    Part::Clipped(Part::plain(Part::Val(cx, v)).into(), 60)
}

/// What a refusal tells of the places that were walked. Those under binders are left out of the last two.
#[derive(Default)]
pub struct Told {
    pub leaves_open: bool,
    pub runs_the_other_way: bool,
    pub unfinished: Option<Part>,
    /// each with its writing; at most `SHOWN + 1`
    pub stopped_at: Vec<(Tm, Val)>,
}

pub struct Walk<'c, 'l> {
    pub call: &'c mut Call<'l>,
    rule: usize,
    /// in the order in which they are tried
    congruences: &'c [usize],
    /// the answers at a place, each with the statement that was wanted there if it turns on that
    known: Map<SiteKey, Vec<(Option<Val>, Option<Step>)>>,
    /// the places on the way here, each with its number
    way: (Map<SiteKey, usize>, Map<ValueKey, usize>),
    /// the first of them to which the walk beneath has led back
    led_back: usize,
    pub told: Told,
}

/// A congruence at a place, and its premises that lead to parts.
struct Entered {
    instance: Instance,
    parts: Vec<(Link, bool)>,
}

/// The binders of a premise, and under them what it states and the type of its side.
struct Under {
    cx: Cx,
    names: Vec<Name>,
    bound: Vec<Val>,
    statement: Val,
    ty: Val,
}

#[inline(never)]
fn under(tc: &mut Tc, cx: Cx, n: u32, statement: Val, ty: Val) -> Option<Under> {
    let (names, bound) = Default::default();
    let mut it = Under {
        cx,
        names,
        bound,
        statement,
        ty,
    };
    for _ in 0..n {
        let ((name, dom, pi), (_, its)) = (binder(tc, it.statement)?, tc.term_pi(it.ty)?);
        let (inner, x) = tc.m.assume(it.cx, dom);
        it.names.push(name);
        it.bound.push(x);
        (it.cx, it.statement, it.ty) = (inner, tc.m.pi_cod(pi, x), tc.m.pi_cod(its, x));
    }
    Some(it)
}

// `step` and `inward` call each other as deep as a call may nest, so what they do besides stays out of their frames.
impl<'c, 'l> Walk<'c, 'l> {
    pub fn new(call: &'c mut Call<'l>, rule: usize, congruences: &'c [usize]) -> Self {
        Walk {
            call,
            rule,
            congruences,
            known: Map::default(),
            way: Default::default(),
            led_back: usize::MAX,
            told: Told::default(),
        }
    }

    /// The first step in the place. `whole`: it is a side of the goal.
    pub fn step(&mut self, tc: &mut Tc, at: &Site, whole: bool) -> Option<Step> {
        tc.m.deeper();
        let keys = match self.met(tc, at, whole) {
            Ok(known) => return known,
            Err(keys) => keys,
        };
        let outer = std::mem::replace(&mut self.led_back, usize::MAX);
        let (mut read, mut went) = (false, false);
        tc.m.meter.enters();
        let mut found = self.by_the_rule(tc, at, whole, &mut read);
        for &law in self.congruences {
            if found.is_some() {
                break;
            }
            found = self.inward(tc, at, law, (&mut read, &mut went));
        }
        tc.m.meter.leaves();
        self.leave(tc, (at, keys), found, [whole, read, went]);
        self.led_back = self.led_back.min(outer);
        found
    }

    /// The answer, if the place has been walked or lies on the way here. Else it is put on the way.
    #[inline(never)]
    fn met(
        &mut self,
        tc: &mut Tc,
        at: &Site,
        whole: bool,
    ) -> Result<Option<Step>, (SiteKey, ValueKey)> {
        let (cx, folded) = (at.cx, tc.fold(at.old));
        let ty = (!typed_by_itself(tc, folded)).then_some(at.ty);
        let written = self.call.write(tc, cx, folded, at.ty);
        let of = ty.map(|ty| self.call.write(tc, cx, ty, Val::NONE));
        let key = (written, of, cx.env.list, at.back);
        let value = (folded, ty, tc.fold(at.wanted.statement), at.back);
        if let Some(&earlier) = self.way.0.get(&key).or(self.way.1.get(&value)) {
            self.led_back = self.led_back.min(earlier);
            return Ok(None);
        }
        let known = self.known.get(&key).filter(|_| !whole);
        for &(wanted, answer) in known.into_iter().flatten() {
            let mut write = |it| self.call.write(tc, cx, it, Val::NONE);
            if wanted.is_none_or(|it| write(it) == write(at.wanted.statement)) {
                return Ok(answer);
            }
        }
        let number = self.way.0.len();
        self.way.0.insert(key, number);
        self.way.1.insert(value, number);
        Err((key, value))
    }

    #[inline(never)]
    fn leave(
        &mut self,
        tc: &Tc,
        (at, (key, value)): (&Site, (SiteKey, ValueKey)),
        found: Option<Step>,
        [whole, read, went]: [bool; 3],
    ) {
        let stopped = &mut self.told.stopped_at;
        let stops =
            found.is_none() && !went && at.cx.depth == tc.cx.depth && stopped.len() <= SHOWN;
        if stops && value.0.tag() != Tag::Var && stopped.iter().all(|it| it.0 != key.0) {
            stopped.push((key.0, at.old));
        }
        self.way.0.remove(&key);
        self.way.1.remove(&value);
        // (what was found on a way that led back to a place outside holds on that way alone)
        if self.led_back < self.way.0.len() || whole {
            return;
        }
        self.led_back = usize::MAX;
        let wanted = read.then_some(at.wanted.statement);
        self.known.entry(key).or_default().push((wanted, found));
    }

    /// The step that the entry takes, at all its arguments.
    fn made(&mut self, tc: &mut Tc, at: &Site, (instance, args): Applied) -> Option<Step> {
        let new = self.call.side(tc, &instance, !at.back)?;
        is_of(tc, at.cx, new, at.ty).then_some(())?;
        Some(Step {
            new,
            proof: tc.app(instance.head, &args),
            states: instance.end,
        })
    }

    #[inline(never)]
    fn by_the_rule(
        &mut self,
        tc: &mut Tc,
        at: &Site,
        whole: bool,
        read: &mut bool,
    ) -> Option<Step> {
        let (cx, rule) = (at.cx, &self.call.laws[self.rule]);
        let (sound, asked) = (rule.back == at.back, self.call.fired.wanted.get());
        if !sound && self.told.runs_the_other_way {
            return None;
        }
        let notes = self.call.fits_at(tc, rule, rule.back, at).or_else(|| {
            let side = rule.end.sides[usize::from(rule.back)];
            let converts = whole && rule.is_closed() && self.call.stands_at(tc, side, at);
            converts.then(|| Notes::of(rule))
        });
        let seek = |mut it| (self.call.seek(tc, (&mut it, rule.back), at, read)).map(|()| it);
        let notes = notes.and_then(seek);
        self.call
            .fired
            .wanted
            .update(|now| if sound { now } else { asked });
        let notes = notes?;
        let lacks = notes.lack_more_than(&[]);
        let has_levels = (lacks || !sound) && notes.levels(tc, cx).1;
        if lacks || has_levels {
            self.told.leaves_open |= has_levels && sound;
            self.told.runs_the_other_way |= has_levels && !sound;
            return None;
        }
        let instance = (self.call).settled(tc, cx, (self.rule, notes), Some((at, rule.back)));
        if !sound {
            self.told.runs_the_other_way = instance.is_ok();
            return None;
        }
        self.told.leaves_open |= matches!(instance, Err(Unfit::NotShown(_)));
        let instance = instance.ok()?;
        let side = self.call.side(tc, &instance, at.back)?;
        self.call.stands_at(tc, side, at).then_some(())?;
        let applied = instance.applied(tc, cx);
        self.made(tc, at, applied)
    }

    /// Through the premises of a congruence, in their order, to the first part that is rewritten.
    fn inward(
        &mut self,
        tc: &mut Tc,
        at: &Site,
        law: usize,
        marks: (&mut bool, &mut bool),
    ) -> Option<Step> {
        let entered = self.entered(tc, at, law, marks)?;
        let instance = &entered.instance;
        for &(link, back) in &entered.parts {
            let [near, far] = link.ends_from(back);
            let [statement, ty] = [link.premise, near].map(|k| instance.types[k]);
            let inner = under(tc, at.cx, link.under, statement, ty)?;
            let part = Site {
                cx: inner.cx,
                old: tc
                    .m
                    .apps(instance.values[near], inner.bound.iter().copied()),
                ty: inner.ty,
                back,
                wanted: Wanted {
                    of: instance,
                    premise: link.premise,
                    far,
                    bound: &inner.bound,
                    names: &inner.names,
                    statement: inner.statement,
                },
            };
            if let Some(step) = self.step(tc, &part, false) {
                return self.around(tc, (at, &entered), (&part, step));
            }
        }
        None
    }

    /// `went` is raised if the congruence fits the place and leads to a part.
    #[inline(never)]
    fn entered(
        &mut self,
        tc: &mut Tc,
        at: &Site,
        number: usize,
        (read, went): (&mut bool, &mut bool),
    ) -> Option<Box<Entered>> {
        let law = &self.call.laws[number];
        let mut notes = self.call.fits_at(tc, law, at.back, at)?;
        self.call.seek(tc, (&mut notes, at.back), at, read)?;
        let parts = notes.parts();
        (!parts.is_empty()).then_some(())?;
        let instance = (self.call).settled(tc, at.cx, (number, notes), Some((at, at.back)));
        *went |= !matches!(instance, Err(Unfit::Untold));
        let (how, k) = match instance {
            Ok(instance) => return Some(Box::new(Entered { instance, parts })),
            Err(Unfit::Untold) => return None,
            Err(Unfit::NotShown(k)) => ("ArgumentNotShown", k),
            Err(Unfit::OfAnotherType(k)) => ("ArgumentOfAnotherType", k),
        };
        self.tells_unfinished(tc, at, number, (how, "argument", Part::Name(law.names[k])));
        None
    }

    /// The congruence's step at the place, from that of a part.
    #[inline(never)]
    fn around(
        &mut self,
        tc: &mut Tc,
        (at, entered): (&Site, &Entered),
        beneath: (&Site, Step),
    ) -> Option<Step> {
        let (instance, parts) = (&entered.instance, &entered.parts);
        let no_part = |k: &&usize| parts.iter().all(|it| it.0.premise != **k);
        if let Some(&left) = instance.open.iter().find(no_part) {
            let premise = shown(at.cx, instance.types[left]);
            self.tells_unfinished(tc, at, instance.law, ("APremiseIsLeft", "premise", premise));
            return None;
        }
        let applied = self.call.completed(tc, at.cx, beneath, None)?;
        self.made(tc, at, applied)
    }

    fn tells_unfinished(
        &mut self,
        tc: &Tc,
        at: &Site,
        law: usize,
        how: (&'static str, &'static str, Part),
    ) {
        if at.cx.depth == tc.cx.depth && self.told.unfinished.is_none() {
            self.told.unfinished = Some(Part::Row(vec![
                ("congruence", quoted(self.call.laws[law].text)),
                ("back", Part::Flag(at.back)),
                ("place", shown(at.cx, at.old)),
                ("fell_at", Part::Form(how.0, vec![(how.1, how.2)])),
            ]));
        }
    }
}
