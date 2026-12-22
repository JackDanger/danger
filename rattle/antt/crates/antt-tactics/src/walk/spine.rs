// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A head with its frames. Its places are the arguments, the prefixes (the head with its first so many frames), what the first eliminator or
//! projection waits on, and the cases of eliminators. In a `Way`, frame `k` is part `2k` and the prefix before it part `2k + 1`.

use super::told::{Head, Step};
use super::visit::{Is, Order, PASSED_CASES, Place, Role, Seeker, Walk};
use super::{IN_THE_CASES, Ty};
use crate::calls::Shown;
use crate::matcher::{Frame, Spine};
use crate::{Res, Tc};
use antt_values::value::{META, SYM};
use antt_values::{ConId, DefId, Kind, Node, Tag, Tm, Val, View};

/// A spine that is being visited.
pub(super) struct Chain {
    s: Spine,
    /// the types of the prefixes, as far as they have been asked for; `NONE` where unknown
    tys: Vec<Val>,
    /// what each frame holds, if that has changed: an argument, or an eliminator with its indices
    news: Vec<Option<Tm>>,
    /// the prefix of so many frames has been replaced by this
    front: Option<(usize, Tm)>,
    /// the arguments that are no places: index equations, and the indices that they name
    barred: Vec<bool>,
    /// the prefix of so many frames is entered as a place by itself, so the frames in it are not visited here
    waited: Option<usize>,
    /// eliminators that were visited and have not changed, at the numbers of their frames
    stay: Vec<Val>,
    /// of a long spine, once asked: the prefixes, but for those that end between two arguments
    fronts: Vec<Val>,
    /// so many frames belong to the head and are no places: a path constructor's parameters, and in a round all that stand over a blank
    own: usize,
}

/// From so many frames on, a spine is not gone down anew for each prefix.
const LONG: usize = 64;

/// The kind of the same constant where arguments are missing.
fn short_of_arguments(kind: Kind) -> Kind {
    match kind {
        Kind::Data => Kind::DataPart,
        Kind::Record => Kind::RecordPart,
        Kind::PathCon => Kind::PathConPart,
        part => part,
    }
}

impl Chain {
    /// As what the prefix of `k` frames is put to the seeker.
    fn next(&self, k: usize) -> Is {
        match self.s.frames[k] {
            Frame::App(_) => Is::Applied,
            Frame::ExtApp(_) => Is::AtDimensions,
            Frame::Proj(_) => Is::Projected,
            Frame::Elim(_) => Is::Eliminated,
        }
    }

    /// The prefix of `k` frames. A head that is not neutral holds the arguments itself, as its last parts.
    #[inline(never)]
    fn cut(&mut self, tc: &mut Tc, k: usize) -> Val {
        let (head, n) = (self.s.head, self.s.frames.len());
        if head.neutral() && n >= LONG && k < n {
            return self.front(tc, k);
        }
        if head.neutral() || k == n {
            return tc.cut(&self.s, k);
        }
        let (parts, kind) = (tc.m.parts(head), short_of_arguments(tc.m.kind(head)));
        let flags = head.flags() & (SYM | META);
        let front = parts.to(parts.len() - n + k).iter();
        tc.m.make(kind, Tag::Lam, tc.m.aux(head), flags, front)
    }

    /// The same of a long spine with a neutral head.
    fn front(&mut self, tc: &mut Tc, k: usize) -> Val {
        let (all, n) = (&self.s.frames, self.s.frames.len());
        let applied = |j: usize| matches!(all[j], Frame::App(_));
        let kept = |&j: &usize| j == 0 || j == n || !(applied(j - 1) && applied(j));
        let part = |whole, head, frames: &[Frame]| Spine {
            whole,
            head,
            frames: frames.to_vec(),
        };
        if self.fronts.is_empty() {
            let mut lower = part(self.s.whole, self.s.head, all);
            self.fronts = vec![lower.whole; n + 1];
            for j in (0..n).rev().filter(kept) {
                lower.whole = tc.cut(&lower, j);
                lower.frames.truncate(j);
                self.fronts[j] = lower.whole;
            }
        }
        if kept(&k) {
            return self.fronts[k];
        }
        let (from, to) = ((0..k).rfind(kept), (k..n).find(kept));
        let (from, to) = (from.unwrap_or(0), to.unwrap_or(n));
        let run = part(self.fronts[to], self.fronts[from], &all[from..to]);
        tc.cut(&run, k - from)
    }

    /// The type of the prefix of `k` frames, or `NONE`.
    #[inline(never)]
    fn type_at(&mut self, tc: &mut Tc, k: usize) -> Val {
        while self.tys.len() <= k {
            let Some(&before) = self.tys.last() else {
                let head = self.s.head;
                self.tys
                    .push(match tc.m.has_lenv(head) && !tc.m.is_closure(head) {
                        true => tc.m.function(head).0,
                        false => tc.m.type_of(head),
                    });
                continue;
            };
            let at = self.tys.len() - 1;
            let ty = match self.s.frames[at] {
                Frame::App(a) => match tc.m.force(before) {
                    pi if pi.tag() == Tag::Pi => tc.m.pi_cod(pi, a),
                    _ => Val::NONE,
                },
                Frame::Proj(label) => {
                    let (of, record) = (tc.m.force(before), self.cut(tc, at));
                    tc.m.field_by_name(of, record, label).unwrap_or(Val::NONE)
                }
                Frame::ExtApp(_) if before == Val::NONE => Val::NONE,
                Frame::Elim(whole) | Frame::ExtApp(whole) => tc.m.type_of(whole),
            };
            self.tys.push(ty);
        }
        self.tys[k]
    }

    /// The type of the argument in frame `k`, or `NONE`.
    fn domain(&mut self, tc: &mut Tc, k: usize) -> Val {
        let ty = self.type_at(tc, k);
        match tc.m.force(ty) {
            pi if pi.tag() == Tag::Pi => tc.m.pi_dom(pi),
            _ => Val::NONE,
        }
    }
}

impl<S: Seeker> Walk<'_, S> {
    /// A neutral, or a call that stays folded. The fields that η shows come first, then the spine, from which the unchanged fields project.
    #[inline(never)]
    pub(super) fn neutral(&mut self, tc: &mut Tc, p: &Place, shown: &Shown) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        // η looks into a stuck call, a match on a call that the computed reading shows, and what is no call. With `held`, a constant at arguments that does not unfold counts as a call that is not stuck.
        let shut = |tc: &mut Tc| {
            let head = tc.head_of(shown.v);
            matches!(tc.m.view(head), View::Rigid(_, _, args) if !args.is_empty())
        };
        let Some(s) = tc.spine(shown.v) else {
            return Ok(None);
        };
        let matched =
            self.reading.computed && s.frames.iter().any(|it| matches!(it, Frame::Elim(_)));
        let waits =
            shown.stuck || matched || shown.call.is_none() && !(self.reading.held && shut(tc));
        // (the computed reading also shows a stuck call with an elimination over it; the parts of that do not count as lying in its arguments)
        let applied = || s.frames.iter().all(|it| matches!(it, Frame::App(_)));
        let around = (shown.call).filter(|_| shown.stuck && (!self.reading.computed || applied()));
        self.around.extend(around.map(|it| DefId(tc.m.aux(it))));
        let fields = match waits {
            true => self.by_eta(tc, p, shown.v)?,
            false => None,
        };
        let mut chain = Box::new(self.chain(tc, s, shown.call.is_some()));
        self.along(tc, p, &mut chain)?;
        if around.is_some() {
            self.around.pop();
        }
        let new = self.relinked(tc, p, &mut chain);
        let Some(fields) = fields else { return Ok(new) };
        let whole = new.unwrap_or_else(|| self.keep(tc, p.cx, shown.v, p.ty));
        Ok(Some(super::eta::around(tc, p.cx, fields, whole)))
    }

    /// A type former, eliminator or path constructor, at all or some of its arguments.
    #[inline(never)]
    pub(super) fn constant(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let frames = tc.m.function(v).1.iter().map(Frame::App).collect();
        let (whole, head) = (v, v);
        let s = Spine {
            whole,
            head,
            frames,
        };
        let mut chain = Box::new(self.chain(tc, s, false));
        self.along(tc, p, &mut chain)?;
        Ok(self.relinked(tc, p, &mut chain))
    }

    /// The spine before its visit. The head and each frame cost a step here, visited or not.
    #[inline(never)]
    fn chain(&mut self, tc: &mut Tc, s: Spine, a_call: bool) -> Chain {
        let n = s.frames.len();
        for _ in 0..if n > 0 { n + 1 } else { 0 } {
            tc.spend(1);
            tc.m.deeper();
        }
        let mut barred = vec![false; n];
        for (k, &frame) in s.frames.iter().enumerate() {
            if let Frame::Elim(frame) = frame {
                let equations = tc.index_equations(frame, &s.frames[k + 1..]);
                (0..64.min(n - k - 1)).for_each(|j| barred[k + 1 + j] |= equations >> j & 1 == 1);
            }
        }
        let waits = |it: &Frame| matches!(it, Frame::Elim(_) | Frame::Proj(_));
        let first = s.frames.iter().position(waits);
        let own = match tc.m.kind(s.head) {
            Kind::Blank if S::ORDER == Order::Round => n,
            Kind::PathCon | Kind::PathConPart => {
                n.min(tc.m.con_of(ConId(tc.m.aux(s.head))).1.params.len())
            }
            _ => 0,
        };
        // What the first eliminator or projection waits on is entered in a round, and under a call that the computed reading shows, if its type is known.
        let whole = S::ORDER == Order::Round && own < n || a_call && self.reading.computed;
        let tys = Vec::from_iter(self.blind.contains(&s.head).then_some(Val::NONE));
        let mut it = Chain {
            s,
            tys,
            news: vec![None; n],
            front: None,
            barred,
            waited: None,
            stay: Vec::new(),
            fronts: Vec::new(),
            own,
        };
        it.waited = first.filter(|&k| whole && it.type_at(tc, k) != Val::NONE);
        it
    }

    /// Visits the places of the spine: first the inside of a stuck form of the cube at its head. Then, in `f a b`, a pattern meets `f a`, `f`, `a`, `b`.
    /// A term meets `b`, `f a`, `a`, `f`, and nothing within a prefix that it has replaced. A round meets `b`, `a`, then `f` and `f a`; it
    /// asks at no prefix that holds a changed frame, and at none once a prefix is replaced.
    fn along(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain) -> Res {
        tc.m.meter.probe();
        let (n, from) = (c.s.frames.len(), c.waited.unwrap_or(c.own));
        if c.waited.is_none() && c.s.head.neutral() {
            c.front = self.head_of_the_cube(tc, p, c.s.head)?.map(|t| (0, t));
        }
        match S::ORDER {
            Order::Pattern => {
                for k in (from..n).rev() {
                    self.prefix(tc, p, c, k)?;
                }
                for k in from..n {
                    self.frame(tc, p, c, k)?;
                }
            }
            Order::Term => {
                for k in (from..n).rev() {
                    self.frame(tc, p, c, k)?;
                    if c.front.is_none() {
                        self.prefix(tc, p, c, k)?;
                    }
                    if c.front.is_some_and(|it| it.0 == k) {
                        break;
                    }
                }
            }
            Order::Round => {
                for k in (from..n).rev() {
                    self.frame(tc, p, c, k)?;
                }
                let changed = c.news.iter().position(Option::is_some);
                for k in from..changed.map_or(n, |it| it + 1) {
                    if c.front.is_none() {
                        self.prefix(tc, p, c, k)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The prefix of `k` frames. It is put to the seeker and not entered, unless it is what is waited on.
    #[inline(never)]
    fn prefix(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain, k: usize) -> Res {
        tc.m.meter.probe();
        let (is, whole) = (c.next(k), c.waited == Some(k));
        // (the search for a term counts a prefix of unknown type as untested, whether or not it would try it)
        let blind = |tc: &mut Tc, c: &mut Chain| {
            let may_be =
                c.s.whole.meta() || c.s.head.tag() == Tag::Var && c.type_at(tc, 0) == Val::NONE;
            S::ORDER == Order::Term && may_be && c.type_at(tc, k) == Val::NONE
        };
        if self.stop || !(whole || S::tries(self, tc, is) || blind(tc, c)) {
            return Ok(());
        }
        let v = c.cut(tc, k);
        let passes = match whole {
            true => self.passes_by(tc, p.cx, v),
            false => S::passes_a_front_by(self, tc, p.cx, v),
        };
        if passes {
            return Ok(());
        }
        let ty = Ty::known(c.type_at(tc, k));
        let mut here = p.part(2 * k + 1, v, ty);
        let new = if whole {
            here.role = Role::Waited;
            self.trail
                .push(Step::Word("what an eliminator or a projection waits on"));
            self.enter(tc, &here)?
        } else {
            self.trail
                .push(Step::Applied(Head::Of(c.s.head), (k - c.own) as u32));
            self.asks(tc, &here, v, is)?
        };
        self.trail.pop();
        c.front = new.map(|t| (k, t)).or(c.front);
        Ok(())
    }

    /// What frame `k` holds: an argument that is no dimension, face or proof of a face, or an eliminator's cases. An argument is told by the
    /// number of its frame, from 1, without the frames that belong to the head.
    #[inline(never)]
    fn frame(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain, k: usize) -> Res {
        tc.m.meter.probe();
        match c.s.frames[k] {
            Frame::App(a) if !c.barred[k] && !self.passes_by(tc, p.cx, a) => {
                let dom = c.domain(tc, k);
                let sort = tc.m.open(dom);
                if matches!(
                    tc.m.view(sort),
                    View::Interval | View::CofSort | View::ProofSort(_)
                ) {
                    return Ok(());
                }
                let (outer, head) = (self.inside, c.s.head);
                let own = k < 64 && c.s.frames[..k].iter().all(|it| matches!(it, Frame::App(_)));
                self.inside = outer || own && S::goes_inside(self, tc, head, k);
                self.trail
                    .push(Step::Argument(Head::Of(head), (k + 1 - c.own) as u32));
                c.news[k] = self.enter(tc, &p.part(2 * k, a, Ty::known(dom)))?;
                self.trail.pop();
                self.inside = outer;
            }
            Frame::Elim(frame) => c.news[k] = self.eliminator(tc, p, c, (frame, k))?,
            _ => {}
        }
        Ok(())
    }

    /// Motives, cases and indices of the frame count as a single place, which only a reading of cases enters. Gives their new term, if any.
    #[inline(never)]
    fn eliminator(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        c: &mut Chain,
        (frame, k): (Val, usize),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let View::Elim(_, _, cases, indices) = tc.m.view(frame) else {
            return Ok(None);
        };
        if !self.cases {
            self.marks |= PASSED_CASES;
            return Ok(None);
        }
        if ([cases].into_iter().chain(indices.iter())).all(|it| S::passes_by(self, tc, p.cx, it)) {
            tc.spend(1);
            tc.m.deeper();
            return Ok(None);
        }
        let whole = tc.m.elim_whole(frame, 0);
        let (ty, args) = tc.m.function(whole);
        let here = p.part(2 * k, whole, Ty::known(tc.m.along(ty, args, false)));
        let Some(new) = self.part(tc, Step::Word("an eliminator's cases"), &here)? else {
            // (with no indices, what `cases_kept` writes is a term of `whole`)
            if indices.is_empty() {
                c.stay.resize(c.s.frames.len(), Val::NONE);
                c.stay[k] = whole;
            }
            return Ok(None);
        };
        S::writes_cases(self, tc, p.cx, new)?;
        Ok(Some(new))
    }

    /// Whether changed cases, a term at the given depth, have more than `IN_THE_CASES` nodes. A part is untouched if it names no variable of the
    /// walk's first context from `level` on. Such a part counts as a graph, the rest as a tree.
    pub fn is_too_large(&mut self, tc: &mut Tc, it: (Tm, u32), level: u32) -> bool {
        self.nodes(tc, it, level) > IN_THE_CASES
    }

    fn nodes(&mut self, tc: &mut Tc, (t, depth): (Tm, u32), level: u32) -> u64 {
        tc.m.meter.probe();
        if let Some(&known) = self.nodes.get(&(t, depth)) {
            return known;
        }
        if !(tc.m.terms).mentions(t, depth - self.start.depth, depth - level) {
            let all = tc.m.terms.sizes(t, IN_THE_CASES + 1).0;
            self.nodes.insert((t, depth), all);
            return all;
        }
        let mut all = 1;
        for (kid, more) in tc.m.terms.kids(t) {
            if all <= IN_THE_CASES {
                all += self.nodes(tc, (kid, depth + more), level);
            }
        }
        self.nodes.insert((t, depth), all);
        all
    }

    /// The unchanged eliminator of a frame, to be applied to what it takes apart: by its name if it has one, else with its cases as their text.
    fn cases_kept(&mut self, tc: &mut Tc, p: &Place, frame: Val, visited: Option<Val>) -> Tm {
        let View::Elim(sort, _, cases, indices) = tc.m.view(frame) else {
            unreachable!("an eliminator")
        };
        let named = tc.cases_by_name(frame).unwrap_or_else(|| {
            let cases = tc.m.open(cases);
            let cases = tc.m.cases_as_written(cases);
            let text = (tc.m.kind(cases) == Kind::Cases).then(|| tc.m.text_in(cases));
            match text.and_then(|t| tc.m.terms.cases(t)) {
                Some(it) if it.0 == sort => cases,
                _ => tc.m.elim_part(cases, Some(sort)),
            }
        });
        let cases = tc.m.quote(p.cx, named);
        if let Some(it) = visited {
            S::leaves(self, tc, p.cx, it, cases);
        }
        let kept = |x| self.keep(tc, p.cx, x, Ty::Unknown);
        let indices = Vec::from_iter(indices.iter().map(kept));
        tc.app(cases, &indices)
    }

    /// The head with its first `k` frames, read as one value, so that it has the name of the `let` that it is. Its last arguments are places
    /// that are left alone.
    fn front_kept(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain, k: usize) -> Tm {
        for j in (c.own..k).rev() {
            let Frame::App(a) = c.s.frames[j] else { break };
            let dom = c.domain(tc, j);
            self.keep_place(tc, p.cx, a, Ty::known(dom));
        }
        let v = c.cut(tc, k);
        self.keep(tc, p.cx, v, Ty::Unknown)
    }

    /// The spine written anew, if something in it has changed. With `ANNOTATES`, a record literal that comes under a projection gives the field,
    /// and another introduction that comes under an application, projection or path application gets its type, which the kernel cannot infer.
    #[inline(never)]
    fn relinked(&mut self, tc: &mut Tc, p: &Place, c: &mut Chain) -> Option<Tm> {
        tc.m.meter.probe();
        let first = c.news.iter().position(Option::is_some);
        let (from, mut t, mut changed) = match (c.front, first) {
            (Some((k, t)), _) => (k, t, true),
            (None, None) => return None,
            (None, Some(first)) => {
                let k = first.max(c.own);
                (k, self.front_kept(tc, p, c, k), false)
            }
        };
        let mut args = Vec::new();
        for k in from..c.s.frames.len() {
            let frame = c.s.frames[k];
            if !matches!(frame, Frame::App(_)) {
                t = tc.app(t, &std::mem::take(&mut args));
            }
            if changed && matches!(frame, Frame::Proj(_) | Frame::Elim(_)) {
                S::is_waited_on(self, t);
            }
            if S::ANNOTATES && k == from && !matches!(frame, Frame::Elim(_)) {
                if let (Frame::Proj(label), Node::Rec(labels, fields)) = (frame, tc.m.node(t)) {
                    let at = tc.m.terms.labels(labels).iter().position(|&it| it == label);
                    t = fields[at.expect("a field")];
                    c.front = Some((k + 1, t));
                    return self.relinked(tc, p, c);
                }
                if !tc.m.infers(t)
                    && let Some(ty) = c.type_at(tc, k).some()
                {
                    let ty = self.keep(tc, p.cx, ty, Ty::Type);
                    t = tc.mk(Node::The(ty, t));
                }
            }
            match frame {
                Frame::App(a) => args.push(c.news[k].unwrap_or_else(|| {
                    let dom = c.domain(tc, k);
                    self.keep_place(tc, p.cx, a, Ty::known(dom))
                })),
                Frame::Proj(label) => t = tc.mk(Node::Proj(t, label)),
                Frame::Elim(frame) => {
                    let cases = match c.news[k] {
                        Some(new) => new,
                        None => {
                            let visited = c.stay.get(k).and_then(|it| it.some());
                            self.cases_kept(tc, p, frame, visited)
                        }
                    };
                    t = tc.app(cases, &[t]);
                }
                Frame::ExtApp(frame) => {
                    let dims = tc.m.parts(frame).from(1).iter();
                    let dims = Vec::from_iter(dims.map(|r| tc.m.quote(p.cx, r)));
                    t = tc.mk(Node::ExtApp(t, &dims));
                }
            }
            changed = true;
        }
        Some(tc.app(t, &args))
    }
}
