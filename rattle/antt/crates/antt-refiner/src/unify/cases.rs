// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank under an eliminator is what the other side is stuck on, where no constructor fits (s5 §5.3).

use super::solve::{self, at_variables, extended};
use super::{C, Spine, word};
use crate::wait::{Role, Stage};
use antt_tree::finding::Blocked;
use antt_values::conv::{self, Answer, Conv, Judgment, On, Said};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::{ConId, Cx, DataId, Kind, Lenv, Machine, Ren, Scope, Tag, Tm, Val, View};

/// The work that a case's head form may take, and a question twice that; how deep cases inside cases are gone into.
const WORK: u64 = 200_000;
const DEEP: u32 = 16;
/// What an unknown counts for, which is held until the task ends.
const UNKNOWN: u64 = 16;

/// Of a stuck value whose innermost frame that is no application is an eliminator's: what it eliminates, and the
/// frames from there on, the innermost first.
pub fn under_cases(m: &Machine, mut v: Val) -> Option<(Val, Vec<Val>)> {
    let mut frames = Vec::new();
    while m.is_frame(v) {
        frames.push(v);
        v = m.part(v, 0);
    }
    frames.reverse();
    let first = frames
        .iter()
        .position(|&f| !matches!(m.kind(f), Kind::App | Kind::ExtApp))?;
    (m.kind(frames[first]) == Kind::Elim)
        .then(|| (m.part(frames[first], 0), frames.split_off(first)))
}

pub fn is_eliminated(m: &Machine, mut v: Val) -> bool {
    while m.is_frame(v) && m.kind(v) != Kind::Elim {
        v = m.part(v, 0);
    }
    m.is_frame(v)
}

fn data_of(m: &mut Machine, elim: Val) -> (DataId, u32) {
    let part = m.elim_part(m.part(elim, 1), None);
    (DataId(m.aux(part)), m.aux(elim))
}

/// Every value of the sort is a constructor or stuck, as far as these frames can tell.
fn plain(m: &mut Machine, frames: &[Val]) -> bool {
    let (d, sort) = data_of(m, frames[0]);
    let data = m.data(d);
    data.info().plain
        || data.sorts[sort as usize].indices.is_empty()
            && data.cons.iter().all(|c| c.dims == 0)
            && frames[1..].iter().all(|&f| m.kind(f) != Kind::Elim)
}

/// It is stuck on a variable or a name, which it applies, projects or eliminates.
fn is_named(m: &Machine, mut rigid: Val) -> bool {
    while m.is_frame(rigid)
        && matches!(
            m.kind(rigid),
            Kind::App | Kind::ExtApp | Kind::Proj | Kind::Elim
        )
    {
        rigid = m.part(rigid, 0);
    }
    matches!(m.kind_of(rigid), Some(Kind::Var | Kind::Rigid))
}

/// What `rigid` has under frames of these kinds, if it ends in such.
pub fn beneath(m: &mut Machine, mut rigid: Val, frames: &[Val]) -> Option<Val> {
    for &f in frames.iter().rev() {
        let alike = m.is_frame(rigid) && m.header(rigid) == m.header(f);
        (alike && (m.kind(f) != Kind::Elim || data_of(m, f) == data_of(m, rigid))).then_some(())?;
        rigid = m.part(rigid, 0);
    }
    Some(rigid)
}

fn replayed(m: &mut Machine, on: Val, frames: &[Val]) -> Val {
    frames.iter().fold(on, |v, &f| m.replay(f, v))
}

struct Question {
    cx: conv::Cx,
    ty: Val,
    rigid: Val,
    /// blanks from here on are unknowns
    unknowns: u32,
    /// from which blank on they were made how deep in cases, ascending
    made: Vec<(u32, u32)>,
    /// what stands for a stuck value in the case in hand
    taken: Vec<(Val, Val)>,
    waits: Vec<On>,
    /// cases whose head forms alone take more than that
    dear: Set<Tm>,
    /// it has met such a case
    cut: bool,
}

/// The value as it is written, if no blank stands in it.
fn text_of(m: &mut Machine, depth: u32, v: Val) -> Option<Tm> {
    let mut ren = Ren::own(Cx::empty(Lenv::NONE));
    (ren.prefix, ren.src, ren.dst, ren.stamp) = (depth, depth, depth, m.stamp());
    (!v.meta()).then(|| m.read(&ren, v).ok())?
}

impl Question {
    fn differs(&mut self, m: &mut Machine, v: Val) -> bool {
        let Err(met) = Conv::new(m).stand(self.cx, self.ty, v, self.rigid) else {
            return false;
        };
        let known = |on: &&On| !matches!(on, On::Blank(b) if b.0 >= self.unknowns);
        self.waits.extend(met.iter().filter(known));
        met.is_empty()
    }

    /// Unknowns for the entries of a telescope of the type of `t`, a blank at variables or a call: made in its own context.
    fn unknowns(m: &mut Machine, t: Val, (of, which): (Option<DataId>, u32)) -> Option<Vec<Val>> {
        let (cx, ty, at) = match Spine::of(m, t) {
            Some(spine) => {
                let args =
                    Vec::from_iter(spine.frames.iter().flat_map(|&f| m.parts(f).from(1).iter()));
                let (cx, ty) = extended(m, spine.id, args.len())?;
                (cx, ty, m.push_all(m.place_of(spine.head), args))
            }
            None => {
                let cx = Cx::empty(Lenv::NONE);
                (cx, m.type_of(t), Scope::empty(Lenv::NONE))
            }
        };
        let (ty, mut own, mut here) = (m.force(ty), Vec::new(), Vec::new());
        match m.view(ty) {
            View::Data(d, ..) => of == Some(d),
            it => of.is_none() && matches!(it, View::Record(..) | View::RecTy(..)),
        }
        .then_some(())?;
        for k in 0..m.tele(ty, which).len() {
            let field = m.entry_type(ty, which, k, |_, j| own[j]);
            m.meter.walk(UNKNOWN);
            let (id, v) = m.new_blank(cx, field, u32::MAX);
            own.push(v);
            here.push(m.blank(id, at));
        }
        Some(here)
    }

    /// No constructor in the place of `t` makes `t` under these frames equal to the rigid side.
    fn no_case(&mut self, m: &mut Machine, t: Val, frames: &[Val], deep: u32) -> bool {
        let (d, sort) = data_of(m, frames[0]);
        let data = m.data(d);
        (0..data.cons.len() as u32)
            .filter(|&k| data.cons[k as usize].sort == sort)
            .all(|k| {
                self.made.push((m.blanks_made()[0], deep));
                let Some(fields) = Self::unknowns(m, t, (Some(d), k)) else {
                    return false;
                };
                let con = m.con_value(ConId(data.first_con.0 + k), &fields);
                self.taken.push((t, con));
                let case = replayed(m, con, frames);
                let refuted = self.refutes(m, case, deep);
                self.taken.pop();
                refuted
            })
    }

    fn refutes(&mut self, m: &mut Machine, case: Val, deep: u32) -> bool {
        m.meter.probe();
        let case = m.open(case);
        let text = case.waits().then(|| text_of(m, self.cx.depth, case));
        let text = text.flatten();
        let new = !text.is_some_and(|it| self.dear.contains(&it));
        let Some(v) = new.then(|| m.within(WORK, |m| m.force(case))).flatten() else {
            self.dear.extend(text);
            self.cut = true;
            return false;
        };
        // (for the blank in question, only where the case is stuck on it again)
        let again = under_cases(m, v).is_some_and(|it| m.is_like(self.taken[0].0, it.0));
        let put = m.replaced(v, &self.taken[usize::from(!again)..]);
        let Some(on) = m.blocker(v) else {
            return self.differs(m, put);
        };
        let v = m.force(put);
        let taken = |m: &Machine, t| self.taken.iter().any(|it| m.is_like(it.0, t));
        if m.blocker(v) != Some(on) || under_cases(m, v).is_some_and(|it| taken(m, it.0)) {
            return self.refutes(m, v, deep);
        }
        if super::stays_stuck(m, v) {
            return true;
        }
        let below = m.principal_of(v);
        let unknown = on.0 >= self.unknowns;
        // (an operation waits for each of its operands)
        let mut open = vec![Ok(on)];
        if m.kind(below) == Kind::Rigid {
            m.every_open(below, &mut Default::default(), &mut open);
        }
        let known = open.into_iter().flatten().filter(|b| b.0 < self.unknowns);
        self.waits.extend(known.map(On::Blank));
        // (the fields of one constructor lie side by side)
        let after = self.made.partition_point(|it| it.0 <= on.0);
        let deep = if unknown {
            self.made[after - 1].1
        } else {
            deep
        };
        if deep == DEEP {
            return false;
        }
        if unknown
            && Spine::of(m, v).is_some_and(|s| s.applied == 0 && s.next(m) == Some(Kind::Proj))
        {
            self.made.push((m.blanks_made()[0], deep + 1));
            let Some(fields) = Self::unknowns(m, below, (None, FIELDS)) else {
                return false;
            };
            let ty = m.type_of(below);
            let ty = m.force(ty);
            let record = m.record_value(m.labels(ty), &fields);
            self.taken.push((below, record));
            let case = m.replaced(v, &[(below, record)]);
            let refuted = self.refutes(m, case, deep + 1);
            self.taken.pop();
            return refuted;
        }
        let Some((t, frames)) = under_cases(m, v) else {
            return false;
        };
        let stays = |q: &mut Self, m: &mut Machine| {
            beneath(m, q.rigid, &frames).is_some_and(|r| {
                let moved = replayed(m, r, &frames);
                !q.differs(m, moved)
            })
        };
        Spine::of(m, t).is_some_and(|spine| match unknown {
            true => t == below,
            false => solve::invert(m, &spine, self.cx.depth, Stage::Last).is_ok(),
        }) && plain(m, &frames)
            && !stays(self, m)
            && self.no_case(m, t, &frames, deep + 1)
    }
}

/// `share`: if it is less than a question may take, a no is not noted.
pub fn invert(
    c: &mut C,
    j: Judgment,
    stuck: Val,
    [rigid, met]: [Val; 2],
    share: u64,
) -> Option<Said> {
    let (t, frames) = under_cases(c, stuck)?;
    let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
    let read = ty == Val::NONE
        || ty.as_universe().is_some()
        || ty.tag() == Tag::Data
        || ty.stuck() && c.blocker(ty).is_none();
    let (blank, stage) = (Spine::of(c, t), c.host.stage());
    let head = match &blank {
        Some(spine) => {
            matches!(c.host.role(spine.id), Role::Free | Role::Instance)
                && spine.frames.iter().all(|&f| c.kind(f) == Kind::App)
                && solve::invert(c.host.m, spine, j.cx.depth, stage).is_ok()
        }
        None => c.kind(t) == Kind::Rigid,
    };
    (read && head && is_named(c, rigid) && plain(c, &frames)).then_some(())?;
    let scrutinee = beneath(c, rigid, &frames)?;
    // (a question that found nothing is asked again when a blank on which a case waited has been solved)
    let open = |waits: &&Vec<On>| waits.iter().all(|&on| c.is_open(on));
    let mut in_vain = c
        .host
        .unifier
        .in_vain
        .get(&(stuck, rigid, c.frozen_below()))
        .filter(open)
        .cloned();
    // (the run for words computes what the run that decides has left to the kernel, and gets no further for it)
    let lasting = |c: &mut C| text_of(c, j.cx.depth, rigid).map(|t| c.keep_term(t));
    let met_before = in_vain.is_none() && !c.host.unifier.at_the_bound.is_empty();
    let known = met_before.then(|| lasting(c)).flatten();
    let known = known.filter(|it| c.host.unifier.at_the_bound.contains(it));
    if known.is_some() && c.host.wording {
        in_vain = Some(Vec::new());
    }
    let mut dear = false;
    if in_vain.is_none() {
        let made = c.blanks_made();
        let mut question = Question {
            cx: j.cx,
            ty,
            rigid,
            unknowns: made[0],
            made: Vec::new(),
            taken: Vec::new(),
            waits: Vec::new(),
            dear: std::mem::take(&mut c.host.unifier.dear),
            cut: false,
        };
        let (all, began) = (share.min(2 * WORK), c.meter.spent());
        let forced = c.within_its_own(all, |m| question.no_case(m, t, &frames, 0));
        c.give_up(made);
        c.host.unifier.dear = question.dear;
        (forced == Some(true) || all < share).then_some(())?;
        match forced {
            Some(true) => _ = known.map(|it| c.host.unifier.at_the_bound.remove(&it)),
            Some(false) if !question.cut => {}
            _ => {
                let it = lasting(c).filter(|_| !c.host.wording);
                c.host.unifier.at_the_bound.extend(it);
            }
        }
        in_vain = (forced != Some(true)).then_some(question.waits);
        let paid = c.meter.spent() - began;
        if in_vain.is_some() && j.cx.late && paid > super::A_LOOK {
            let whole = super::whole(c.host);
            let in_all = c.host.unifier.paid_in_vain.entry(whole).or_default();
            *in_all += paid;
            dear = *in_all > 8 * WORK;
        }
    }
    if let Some(waits) = in_vain {
        waits.iter().for_each(|&on| c.note(on));
        let choice = c.frozen_below();
        c.host.unifier.in_vain.insert((stuck, rigid, choice), waits);
        // (more such may follow: is the blank forced by a part of the types that are compared?)
        let on = blank.filter(|_| dear)?.id;
        (c.host.unifier.looked.replace(on) != Some(on)).then_some(())?;
        let whole = super::from_its_start(c.host, c.host.unifier.whole?);
        if whole.ty.is_none() {
            c.look(j.cx, whole.depth, [whole.a, whole.b]);
        }
        return (c.is_cut() || !c.is_wanted(on)).then_some(Said::Again(j.met[0], j.met[1]));
    }
    if blank.is_none() {
        return c.alike(stuck, rigid).then_some(Said::GoesOn);
    }
    // as the other side has it, and short of the variables that both are applied to
    let (mut t, mut scrutinee, mut layer) = (t, scrutinee, met);
    while layer.waits() {
        match beneath(c, layer, &frames).filter(|&it| c.force(it) == scrutinee) {
            Some(folded) => (scrutinee, layer) = (c.open(folded), Val::NONE),
            None => layer = c.step(layer),
        }
    }
    if let (View::App(f, xs), View::App(g, ys)) = (c.view(t), c.view(scrutinee))
        && xs.same(ys)
        && c.kind(g) == Kind::Var
        && at_variables(c, t, j.cx.depth)
        && xs
            .iter()
            .all(|x| x.tag() == Tag::Var && c.aux(x) > c.aux(g))
    {
        (t, scrutinee) = (f, g);
    }
    let types = [t, scrutinee].map(|v| c.type_of(v));
    (!types.contains(&Val::NONE)).then_some(())?;
    let answer = match c.premise(j.cx, Val::NONE, types[0], types[1]) {
        Answer::Holds => c.premise(j.cx, types[1], t, scrutinee),
        Answer::Waits => {
            // (what the outer eliminators take apart is of one type on both sides, which may tell this one)
            let (before, mut other) = (c.moves(), rigid);
            for &frame in frames[1..].iter().rev() {
                other = c.part(other, 0);
                let types = [c.part(frame, 0), other].map(|v| c.type_of(v));
                if c.kind(frame) == Kind::Elim
                    && !types.contains(&Val::NONE)
                    && c.premise(j.cx, Val::NONE, types[0], types[1]) == Answer::Differs
                {
                    return Some(Said::Is(false));
                }
            }
            match c.moves() == before {
                true => Answer::Waits,
                false => Answer::Holds,
            }
        }
        Answer::Differs => Answer::Differs,
    };
    Some(match answer {
        Answer::Holds => Said::Again(j.a, j.b),
        Answer::Waits => Said::Waits(word(Blocked::StuckElimination)),
        Answer::Differs => Said::Is(false),
    })
}
