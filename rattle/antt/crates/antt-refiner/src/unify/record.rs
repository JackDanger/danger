// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blanks at record types, and at types with one element (s5 §5.2).

use super::Spine;
use super::solve::{extended, invert};
use super::{A_LOOK, Compared};
use crate::wait::{Mark, On, Role, Stage};
use crate::{El, Res, told};
use antt_tree::Place;
use antt_tree::finding::{BlankOrigin, Thing};
use antt_values::conv::Reads;
use antt_values::cube::FIELDS;
use antt_values::{
    At, Binder, BlankId, Cx, Entry, Kind, Machine, Node, Open, Ren, Set, Tm, Val, View,
};
use std::iter::successors;

/// The term under a λ for each variable of `inner` beyond the first `depth`.
fn abstracted(m: &mut Machine, inner: Cx, depth: u32, mut t: Tm) -> Tm {
    let x = m.name("x");
    for l in (depth..inner.depth).rev() {
        let binder = match m.entry_at(inner, l) {
            Entry::Dim => Binder::Dim,
            Entry::Cof => Binder::Cof,
            _ => Binder::Term,
        };
        t = m.out().lam(x, binder, t);
    }
    t
}

fn part_of(el: &mut El, from: BlankId, cx: Cx, ty: Val, what: BlankOrigin) -> crate::Out {
    let (id, mut out) = el.blank_like(from, cx, ty, what, Role::Free);
    let mut dead = el.m.row(from).dead().to_vec();
    dead.retain(|&l| l < el.m.row(id).cx.depth);
    if !dead.is_empty() {
        el.m.prune(id, &dead);
        out.val = el.m.peek(out.val);
    }
    out
}

/// The blank, under its applications, becomes a record of new blanks.
pub fn split(el: &mut El, spine: &Spine) -> bool {
    let (id, applied) = (spine.id, &spine.frames[..spine.applied]);
    let plain =
        |&f: &Val| el.m.kind(f) == Kind::App && el.m.parts(f).iter().all(|x| x != Val::STAR);
    if el.role(id) != Role::Free || !applied.iter().all(plain) {
        return false;
    }
    let args = applied.iter().map(|&f| el.m.parts(f).len() - 1).sum();
    let (own, Some((cx, ty))) = (el.m.row(id).cx, extended(el.m, id, args)) else {
        return false;
    };
    let ty = el.m.force(ty);
    let Some((_, fields, labels)) = el.m.record_fields(ty) else {
        return false;
    };
    let mut parts = Vec::<crate::Out>::new();
    for k in 0..fields.len() {
        let field = el.m.entry_type(ty, FIELDS, k, |_, j| parts[j].val);
        let (from, name) = (told::blank(id), el.m.terms.labels(labels)[k]);
        let what = BlankOrigin::Component {
            from,
            field: Thing::Bare(told::sym(name)),
        };
        let next = BlankId(el.m.blanks_made()[0]);
        el.unifier.field_of.insert(next, (id, name));
        parts.push(part_of(el, id, cx, field, what));
    }
    let all = Vec::from_iter(parts.iter().map(|it| it.tm));
    let record = el.mk(Node::Rec(labels, &all));
    let tm = abstracted(el.m, cx, own.depth, record);
    // (what takes the record names the blank, so that the way back reaches it)
    let value = el.m.eval_in(own.env, tm);
    let value = el.m.typed(value, el.m.row(id).ty);
    el.m.solve(id, value, Some(At { tm, cx: own }));
    el.unifier.split.push(id);
    true
}

/// With nothing open, a blank that was split is written as the variable whose fields have solved it.
pub fn contract(el: &mut El) {
    for id in std::mem::take(&mut el.unifier.split).into_iter().rev() {
        contract_one(el, id);
    }
}

/// `contract` for what is told, whatever is open.
pub fn contract_to_tell(el: &mut El) {
    for id in std::mem::take(&mut el.unifier.split).into_iter().rev() {
        el.unless_it_stops(|el| contract_one(el, id));
    }
    for id in (0..el.m.blanks_made()[0]).map(BlankId) {
        if let Some(whole) = el.m.solution(id).and_then(|v| el.m.shown_for(v))
            && let cx = el.m.row(id).cx
            && let Ok(tm) = el.m.read(&Ren::own(cx), whole)
        {
            el.m.respell(id, At { tm, cx });
        }
    }
}

fn contract_one(el: &mut El, id: BlankId) {
    let (cx, ty, value) = (
        el.m.row(id).cx,
        el.m.row(id).ty,
        el.m.solution(id)
            .expect("a split blank is solved by a record"),
    );
    // (a field that was given up has no reading)
    if el.role(id) == Role::Free && el.m.read_at(&Ren::own(cx), value, ty, cx.depth).is_ok() {
        let term = el.m.finished_term(id);
        let tm = el.m.as_found(cx, term.tm, ty);
        el.m.respell(id, At { tm, ..term });
        if !matches!(el.m.node(tm), Node::Rec(..) | Node::Lam(..)) {
            let whole = el.m.eval_in(term.cx.env, tm);
            el.m.is_shown_as(value, whole);
        }
    }
}

/// The blank has been solved: so may the last field of a record have been.
pub fn contract_above(el: &mut El, mut id: BlankId) {
    while let Some(&(whole, _)) = el.unifier.field_of.get(&id) {
        id = whole;
        let value =
            el.m.solution(id)
                .expect("a split blank is solved by a record");
        let Some(at) = el.unifier.split.iter().rposition(|&it| it == id) else {
            return;
        };
        if el.m.open_in(value) != Open::Nothing {
            return;
        }
        el.unifier.split.remove(at);
        contract_one(el, id);
    }
}

/// The stuck term of which the record's first field that is read is a field, by η; as folded as it may be.
fn source(m: &mut Machine, mut v: Val, mut ty: Val) -> Option<Val> {
    let (mut depth, mut fields) = (crate::keys::OWN, 0);
    loop {
        (v, ty) = (m.open(v), m.force(ty));
        match (m.view(ty), m.view(v)) {
            (View::Pi(..), _) => {
                let dom = m.pi_dom(ty);
                let x = Some(m.variable(depth, dom).1).filter(|&x| x != Val::STAR)?;
                (v, ty, depth) = (m.app(v, x), m.pi_cod(ty, x), depth + 1);
            }
            (View::Ext(n, ..), _) => {
                let dims = m.new_dims(depth, ty);
                (v, ty, depth) = (m.ext_app(v, dims, ty), m.family(ty, dims), depth + n);
            }
            (View::RecTy(..) | View::Record(..), View::Rec(_, all)) => {
                let read = |k| {
                    let its = m.field_type(ty, v, k);
                    let one = matches!(m.is_read(depth, its), Reads::One | Reads::AtMostOne);
                    (!one).then(|| (all.get(k), its))
                };
                ((v, ty), fields) = ((0..all.len()).find_map(read)?, fields + 1);
            }
            _ => {
                let (mut of, mut left) = (v, fields);
                while left > 0 && m.is_frame(of) {
                    left -= u32::from(m.kind(of) == Kind::Proj);
                    of = m.below(of);
                }
                if left == 0 && m.force(of).stuck() {
                    return (m.open_in(of) == Open::Nothing).then_some(of);
                }
                v = m.step(Some(v).filter(|v| v.waits())?);
            }
        }
    }
}

/// At the end of a text, solves blanks whose types have one element at most, and says whether it did. `again`: in a second reading, only if a first one has gone that way.
pub fn give_laws(el: &mut El, since: Mark, again: bool) -> Res<bool> {
    let mut all = el.unifier.split.clone();
    all.retain(|&id| !el.born_before(since, On::Blank(id)));
    let older = |el: &mut El| el.open_now().iter().any(|&it| el.born_before(since, it));
    let [gave, took] = el.unifier.gave.map(|it| it || !again);
    let [back, beside] = [
        gave && !all.is_empty(),
        took && !el.unifier.calls.is_empty(),
    ];
    if !(back || beside) || older(el) {
        return Ok(false);
    }
    Ok(back && the_way_back(el, since, all)? || beside && what_stood_beside(el, since)?)
}

fn left_to_holes(el: &mut El) -> Set<On> {
    let theirs = (el.sketch).then(|| el.belonging_to_holes(Mark::default()));
    Set::from_iter(theirs.into_iter().flatten().map(|it| it.0))
}

/// A free blank among a call's arguments takes the same argument of the call that it met, once nothing is open in that, if the types convert.
fn what_stood_beside(el: &mut El, since: Mark) -> Res<bool> {
    let (before, mut theirs, mut not) = (el.progress(), None, Set::default());
    for (met, site) in std::mem::take(&mut el.unifier.calls) {
        if el.m.open_in(met.a).max(el.m.open_in(met.b)) != Open::Terms {
            continue;
        }
        let ([xs, ys], mut later) = ([met.a, met.b].map(|v| el.m.parts(v).from(1)), false);
        for (k, [x, y]) in xs.iter().zip(ys.iter()).map(<[Val; 2]>::from).enumerate() {
            for (a, b, of) in [(x, y, met.b), (y, x, met.a)] {
                let a = a.meta().then(|| el.m.within(A_LOOK, |m| m.open(a)));
                let Some((a, View::Blank(id, _))) = a.flatten().map(|a| (a, el.m.view(a))) else {
                    continue;
                };
                let (on, depth, own) = (On::Blank(id), el.m.row(id).cx.depth, el.m.row(id).ty);
                if el.role(id) == Role::Hole && el.is_older(since, on) {
                    continue;
                }
                if el.m.open_in(b) != Open::Nothing {
                    later = true;
                    continue;
                }
                let one = |m: &mut Machine| m.is_read(depth, own) == Reads::AtMostOne;
                if not.contains(&id)
                    || el.role(id) != Role::Free
                    || el.is_older(since, on)
                    || el.m.within(A_LOOK, one) != Some(true)
                    || theirs
                        .get_or_insert_with(|| left_to_holes(el))
                        .contains(&on)
                {
                    not.insert(id);
                    continue;
                }
                let fits = |m: &mut Machine| {
                    let (ty, (of, args)) = (m.type_of(a), m.function(of));
                    let its = m.along(of, args.to(k), true);
                    (its != Val::NONE && m.conv(met.depth as usize, Val::NONE, its, ty))
                        .then_some(ty)
                };
                if let Some(ty @ Some(_)) = el.m.within(A_LOOK, fits) {
                    el.compare_to_solve(super::Pair { ty, a, b, ..met }, site.clone())?;
                    el.unifier.gave[1] |= !el.is_open(id);
                }
            }
        }
        el.unifier.calls.extend(later.then_some((met, site)));
    }
    Ok(el.progress() != before)
}

/// Past open fields: the record is the stuck term whose fields have solved all others. The oldest comes first, after those inside it;
/// then the latest.
fn the_way_back(el: &mut El, since: Mark, mut all: Vec<BlankId>) -> Res<bool> {
    let (before, theirs) = (el.progress(), left_to_holes(el));
    let latest = all.clone().into_iter().rev();
    let outer = |id: &BlankId| Some(el.unifier.field_of.get(id)?.0);
    all.sort_by_cached_key(|&id| (successors(Some(id), outer).last().map(|it| it.0), !id.0));
    for id in all.into_iter().chain(latest) {
        let (cx, ty, mut open) = (el.m.row(id).cx, el.m.row(id).ty, Vec::new());
        let value = el.m.solution(id).expect("it is solved by a record");
        el.m.meter.walk(1);
        el.open_in_value(value, &mut open);
        let law = |&on: &On| match on {
            On::Blank(b) if el.role(b) == Role::Free && !el.is_older(since, on) => {
                let (_, label) = *el.unifier.field_of.get(&b).filter(|it| it.0 == id)?;
                let law = el.m.is_read(el.m.row(b).cx.depth, el.m.row(b).ty) == Reads::AtMostOne;
                (law && !theirs.contains(&on)).then_some((b, label))
            }
            _ => None,
        };
        let laws = Option::<Vec<_>>::from_iter(open.iter().map(law)).unwrap_or_default();
        if !laws.is_empty()
            && el.m.read_at(&Ren::own(cx), value, ty, cx.depth).is_ok()
            && let Some(whole) = source(el.m, value, ty)
            && let Ok(tm) = el.m.read(&Ren::own(cx), whole)
            && let Some(of) = el.m.type_of(whole).some()
            && el.m.conv(cx.depth as usize, Val::NONE, of, ty)
            && el.m.conv(cx.depth as usize, ty, value, whole)
        {
            for (b, label) in laws {
                let tm = el.mk(Node::Proj(tm, label));
                if el.is_open(b) && el.m.at_home(b, At { tm, cx }).is_some() {
                    el.m.solve_by(b, At { tm, cx });
                }
            }
            if el.m.open_in(value) == Open::Nothing {
                el.unifier.gave[0] = true;
                el.unifier.split.retain(|&it| it != id);
                el.m.respell(id, At { tm, cx });
                el.m.is_shown_as(value, whole);
                contract_above(el, id);
            }
        }
    }
    el.settle().map(|()| el.progress() != before)
}

pub fn give_unit(el: &mut El, id: BlankId) {
    let (cx, ty) = (el.m.row(id).cx, el.m.row(id).ty);
    if el.is_open(id)
        && matches!(el.role(id), Role::Free | Role::Instance)
        && let Some(tm) = el.m.only_element(cx.depth, ty)
    {
        el.m.solve_by(id, At { tm, cx });
        contract_above(el, id);
    }
}

pub fn give_units(el: &mut El, from: u32) -> Res {
    (from..el.m.blanks_made()[0]).for_each(|b| give_unit(el, BlankId(b)));
    Ok(())
}

/// The blank at the head of a type becomes a product of new types, each over the components before it.
pub fn refine_to_product(el: &mut El, ty: Val, parts: u32, at: Place) -> Res<bool> {
    el.m.meter.probe();
    let ty = el.m.force(ty);
    let Some(spine) = Spine::of(el.m, ty).filter(|s| el.role(s.id) == Role::Free) else {
        return Ok(false);
    };
    if spine.next(el.m) == Some(Kind::Proj) && split(el, &spine) {
        return refine_to_product(el, ty, parts, at);
    }
    let (id, cx, sort) = (spine.id, el.m.row(spine.id).cx, el.m.row(spine.id).ty);
    if !spine.frames.is_empty() || invert(el.m, &spine, u32::MAX / 2, Stage::Horizon).is_err() {
        return Ok(false);
    }
    let Some(level) = el.m.force(sort).as_universe() else {
        return Ok(false);
    };
    let (mut inner, mut fields, mut labels, mut all) =
        (cx, Vec::new(), Vec::new(), el.m.level_nat(0));
    for k in 0..parts {
        let next = antt_tree::finding::Blank(el.m.blanks_made()[0]);
        let l = el.level_blank(at, antt_tree::finding::LevelOrigin::UniverseOf(next));
        let its = el.m.terms.level_scope(l) - 1;
        el.inherit_age(On::Level(its), On::Blank(id));
        let (from, part) = (told::blank(id), Thing::Position(k));
        let out = part_of(
            el,
            id,
            inner,
            el.m.universe_at(l),
            BlankOrigin::Refined { from, part },
        );
        el.tell_as(BlankId(next.0), at, BlankOrigin::Refined { from, part });
        (inner, all) = (el.m.assume(inner, out.val).0, el.m.level_max(all, l));
        fields.push(out.tm);
        labels.push(el.m.out().position(k as usize));
    }
    let labels = el.m.out().labels(&labels);
    let product = el.mk(Node::RecTy(labels, &fields));
    el.m.solve_by(id, At { tm: product, cx });
    Ok(!matches!(el.levels_equal(level, all), Compared::Differs(_)))
}
