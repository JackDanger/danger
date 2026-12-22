// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls that a value's stuck eliminators are, or by which its constructors came.

use super::lets::{Lets, LetsShown};
use super::read::{At, Frame, How, METAS, Q, Reader, Spine, Unfolding, Whnf};
use super::simplified::{Heads, headed_by_an_elimination};
use crate::elab::seen::Seen;
use crate::elab::shown_calls::Eliminator;
use crate::hash::{Map, Set};
use antt_terms::globals::DefBody;
use antt_terms::syntax::{ConRef, DefId, Ix, Name, RecordId, Terms, Tm, TmId};
use antt_text::readback::{ArgumentFrom, ByCases, EliminatorOf, Stands, WrittenCall};
use antt_values::{self as new, Kind, Lenv, Scope, Tag, Val, View};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// How many calls of patterns one reading keeps, since each is compared with every printed part; and among how many parts of a value it looks for a call's arguments.
const PATTERNS_KEPT: usize = 256;
/// How many steps it may take to read, from a closure, the arguments of a call that has an [`EliminatorOf::unsure`] list.
const ARGUMENT_STEPS: u64 = 10_000;
/// How many pairs of values [`OneValue`] may look at for one proposed call, and how many nodes of terms it may go over to see what they mention.
const HELD_PAIRS: u32 = 10_000;
const HELD_NODES: u32 = 200_000;

/// What a reading asks of the place, and what it tells of calls. A call such as `le (suc n) m` can fire on one argument and then wait on another: what is left is an eliminator from inside the
/// function, which has no name. The call is the same value, so it can be shown instead.
pub(crate) struct WrittenCalls<'a> {
    pub(crate) seen: Seen<'a>,
    pub(crate) spec: &'a crate::elab::NfSpec,
    /// the bodies that count as read
    pub(crate) read: &'a crate::elab::BodiesRead,
    /// the calls that were kept: because the match would not show one, or for constructors
    pub(crate) kept: RefCell<Vec<WrittenCall>>,
    /// how many calls for constructors were begun
    pub(super) patterns: Cell<usize>,
    /// `Some`: a λ that states something is computed under, and this is set when that was tried
    pub(crate) statements: Option<&'a Cell<bool>>,
    /// `Some`: a long call gives way to a form that seems much shorter, and this is set when one has
    pub(crate) shortens: Option<&'a Cell<bool>>,
    /// the context's definitions whose values are written by their variables
    pub(crate) names: Option<&'a Lets>,
    /// the written `let`s that a computed form may show by name
    pub(crate) lets: Option<LetsShown<'a>>,
    /// the form that was chosen for a value, by where it stands and whether it was only measured
    pub(super) weighed: RefCell<Map<(Val, Stands, bool), Whnf>>,
    /// `Some`: how many more values are read. The rest is left out.
    pub(crate) room: Option<&'a Cell<u32>>,
    /// All arguments of a call that is kept are computed: `2 + x` for `two + x`.
    pub(crate) computes_arguments: bool,
}

impl<'a> WrittenCalls<'a> {
    pub(crate) fn at(
        seen: Seen<'a>,
        spec: &'a crate::elab::NfSpec,
        read: &'a crate::elab::BodiesRead,
    ) -> Self {
        WrittenCalls {
            seen,
            spec,
            read,
            kept: Default::default(),
            patterns: Default::default(),
            statements: None,
            shortens: None,
            names: None,
            lets: None,
            weighed: Default::default(),
            room: None,
            computes_arguments: false,
        }
    }

    pub(super) fn is_out_of_scope(&self, level: u32) -> bool {
        self.spec.names.unwritable.get(level as usize) == Some(&true)
    }

    /// Which of the first 64 arguments of a head a text at the place leaves out as a rule.
    pub(super) fn left_out(&self, head: Tm) -> u64 {
        self.seen.left_out_at(&self.spec.place, head)
    }

    pub(super) fn by_cases(&self, d: DefId) -> Option<ByCases> {
        self.seen.by_cases(d, &self.spec.place.symbols)
    }

    /// Of the term that was read for a stuck value: whether every eliminator that waits in it will be shown as a call.
    fn shown_as_calls(&self, t: TmId) -> bool {
        (self.seen).eliminators_are_shown_as_calls(t, &self.spec.place.symbols, self.read)
    }
}

/// What `simplified.rs` may ask of a reading in place of its term.
#[derive(Default)]
pub(crate) struct Asked<'a> {
    pub(super) shapes: Option<&'a WrittenCalls<'a>>,
    pub(super) own: Set<Val>,
    pub(super) fired: Cell<bool>,
    /// If set, the part in hand is not read.
    pub(super) own_met: Cell<bool>,
    /// `Some`: the reading measures a form. While the cell is true it counts words and checks nothing; once it is cleared, a field that the place cannot write sets it again.
    pub(super) counting: Option<Cell<bool>>,
    /// how many more values such a reading reads
    pub(super) room: Cell<u32>,
}

/// A reference under frames, as it stands.
pub(super) struct Link {
    pub(super) v: Val,
    pub(super) def: DefId,
    pub(super) lv: Lenv,
    pub(super) spine: Spine,
}

impl Link {
    pub(super) fn whnf(&self) -> Whnf {
        Whnf {
            v: self.v,
            glued: true,
        }
    }

    pub(super) fn frames(&self) -> &[Frame] {
        &self.spine.frames
    }

    /// What stands after its arguments.
    pub(super) fn rest(&self) -> &[Frame] {
        &self.spine.frames[self.spine.arguments()..]
    }
}

/// What a stuck value is stuck on.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Head {
    Var(u32),
    Meta(u32),
    Assumed(DefId, new::Levels),
    /// a sealed constant that does not unfold here
    Sealed(DefId, new::Levels),
    Unstable(Val),
}

pub(super) fn is_app(f: &Frame) -> bool {
    matches!(f, Frame::App(_))
}

pub(super) fn is_elim(f: &Frame) -> bool {
    matches!(f, Frame::Elim(_))
}

pub(super) fn arguments(frames: &[Frame]) -> impl Iterator<Item = Val> {
    frames.iter().filter_map(|f| match f {
        Frame::App(x) => Some(*x),
        _ => None,
    })
}

/// An eliminator of a function by cases, with its motive, which holds what was in scope.
pub(super) struct Clause {
    pub(super) of: EliminatorOf,
    pub(super) motive: Val,
}

/// Whether a definition heads `t`, a definition's body, and one of its arguments there is an eliminator: `let f.@elim = Y.rec_below ps P (elim …) in λ x̄. f.@elim x̄`.
pub(super) fn hands_its_eliminator_on(ts: &Terms, mut t: TmId) -> bool {
    let mut binders: Vec<Option<TmId>> = Vec::new();
    let mut handed_on = false;
    loop {
        match ts.get(t) {
            Tm::Lam(_, b) | Tm::LamP(_, b) => {
                binders.push(None);
                t = b;
            }
            Tm::The(_, b) => t = b,
            Tm::Let(_, _, v, b) => {
                binders.push(Some(v));
                t = b;
            }
            Tm::App(f, mut a) => {
                while let Tm::App(of, _) = ts.get(a) {
                    a = of;
                }
                handed_on |= matches!(ts.get(a), Tm::Elim(..));
                t = f;
            }
            Tm::Var(Ix(i)) => {
                let at = binders.len().checked_sub(1 + i as usize);
                let Some((at, bound_to)) = at.and_then(|at| Some((at, binders[at]?))) else {
                    return false;
                };
                binders.truncate(at);
                // (what the function is applied to in its own body is no eliminator handed on)
                (handed_on, t) = (false, bound_to);
            }
            head => return handed_on && matches!(head, Tm::Def(..)),
        }
    }
}

/// The part of `t`, a term that was read for a value whose last frame is `frame`, that stands beneath it.
fn below(ts: &Terms, frame: &Frame, t: TmId) -> Option<TmId> {
    Some(match (frame, ts.get(t)) {
        (Frame::App(_), Tm::App(of, _)) | (Frame::Proj(_), Tm::Proj(of, _)) => of,
        (Frame::Elim(_), Tm::App(_, of)) => of,
        (Frame::ExtApp(_), Tm::ExtApp(run)) => ts.arg(run, 0),
        _ => return None,
    })
}

impl<'h> Reader<'_, 'h> {
    pub(super) fn link(&mut self, w: Whnf) -> Option<Link> {
        let spine = w.glued.then(|| self.spine(w.v))?;
        let (def, lv) = self.reference(spine.head)?;
        Some(Link {
            v: w.v,
            def,
            lv,
            spine,
        })
    }

    /// Of a head form that is stuck.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "the task has looked at it"
    )]
    pub(super) fn stuck(&mut self, w: Whnf) -> Option<(Head, Spine)> {
        let stuck = !w.glued && w.v.stuck() && self.m.kind(w.v) != Kind::StuckHCom;
        let spine = stuck.then(|| self.spine(w.v))?;
        let head = match (self.m.view(spine.head), self.reference(spine.head)) {
            (View::Var(x), _) if x < METAS => Head::Var(x),
            (View::Var(x), _) => Head::Meta(x),
            (_, Some((d, lv))) if self.g.def(d).is_some_and(|it| it.body == DefBody::Sealed) => {
                Head::Sealed(d, lv.levels())
            }
            (_, Some((d, lv))) => Head::Assumed(d, lv.levels()),
            _ => Head::Unstable(spine.head),
        };
        Some((head, spine))
    }

    /// What a cell has come to so far.
    pub(crate) fn as_computed(&self, mut v: Val, mut each: impl FnMut(Val)) -> Val {
        while v.tag() == Tag::Cell && self.m.cell(v) != Val::NONE {
            each(v);
            v = self.m.cell(v);
        }
        v
    }

    pub(super) fn same_frame(&self, a: &Frame, b: &Frame) -> bool {
        match (*a, *b) {
            (Frame::App(a), Frame::App(b)) => a == b,
            (Frame::Proj(a), Frame::Proj(b)) => a == b,
            (Frame::ExtApp(a), Frame::ExtApp(b)) | (Frame::Elim(a), Frame::Elim(b)) => {
                self.same_eliminator(a, b)
            }
            _ => false,
        }
    }

    pub(super) fn marked(&self, f: Val) -> Option<(Eliminator, u32)> {
        super::marks::of(self.m, &super::copy_of(self.g).marked, f).map(|it| (it.0, it.1))
    }

    /// Whether the field so labeled of the type `of` is private to another module than the place's.
    pub(super) fn is_hidden(&mut self, (of, label): (Val, Name), calls: &WrittenCalls<'_>) -> bool {
        let of = self.m.force(of);
        matches!(self.m.view(of), View::Record(id, ..)
            if calls.seen.label_is_hidden(RecordId(self.m.outer_id(id.0).1), label))
    }

    /// Sets [`Asked::counting`] if the record literal that stands at `at` may have a field so labeled that the place cannot write.
    #[inline(never)]
    pub(super) fn checks_a_field(&mut self, at: &At<'_>, label: Name, how: &How<'_>) {
        if let Some((hidden, calls)) = how.checks() {
            let of = self.type_at(at);
            hidden.set(of.is_none_or(|of| self.is_hidden((of, label), calls)));
        }
    }

    /// An argument that is not stuck itself has been used up, is never used, or stands in the eliminator's own arguments: like those, it is read as it was written.
    fn argument(&mut self, q: Q, at: &At<'_>, a: Val, unf: How<'_>, computes: bool) -> TmId {
        let w = self.force_full(a);
        let computes = computes || self.stuck(w).is_some();
        self.quote_at_how(
            q,
            at,
            a,
            if computes {
                unf
            } else {
                Unfolding::Nothing.into()
            },
        )
    }

    /// The whole link has come to a stuck value of `waiting` frames. Whether the call ALONE is stuck with an eliminator waiting in it: then the link's other frames have only been put on that value.
    pub(super) fn the_call_alone_waits(&mut self, link: &Link, waiting: usize) -> bool {
        let call = match link.rest() {
            [] => link.v,
            _ => self.upto(&link.spine, link.spine.arguments()),
        };
        let alone = self.force_full(call);
        self.stuck(alone).is_some_and(|(_, its)| {
            its.frames.len() + link.rest().len() == waiting && its.frames.iter().any(is_elim)
        })
    }

    /// `v` forced through every call; or, `Err`, the term that it reads back to, where it has come to a stuck eliminator. If the match would not show that
    /// as a call, `calls` is told what [`Self::stuck_as_calls`] finds, or else the last call on the way there of a function by cases that has a name.
    #[inline(never)]
    pub(super) fn through_written_calls(
        &mut self,
        q: Q,
        at: &At<'_>,
        v: Val,
        unf: How<'_>,
        calls: &WrittenCalls<'_>,
    ) -> Result<Whnf, TmId> {
        self.m.meter.probe();
        let (w, ts) = (self.force_full(v), self.ts);
        if w.v.tag() == Tag::Con {
            return self.through_a_pattern(q, at, (v, w), unf, calls);
        }
        let Some(stuck) = self.stuck(w) else {
            return Ok(w);
        };
        let waiting = &stuck.1.frames;
        let Some(outermost) = waiting.iter().rposition(is_elim) else {
            return Ok(w);
        };
        // A link that has a projection or dimensions after its arguments, `(gb tt n).1`, is that value only together with those: its call is what stands beneath them. It counts only if the value
        // is stuck on the variable at the head of one of its arguments, and the call alone is stuck.
        let (mut next, mut last) = (self.force(v), None);
        while let Some(link) = self.link(next) {
            self.step();
            let (def, alone) = (link.def, link.rest().is_empty());
            let given = &link.frames()[..link.spine.arguments()];
            let waits = alone
                || arguments(given).any(|a| {
                    let a = self.force_full(a);
                    matches!(self.stuck(a), Some((head @ Head::Var(_), _)) if head == stuck.0)
                });
            next = self.unfolding(link.whnf());
            if waits
                && !link.rest().iter().any(is_elim)
                && let Some(body) = self.body_through_a_seal(def)
                && match headed_by_an_elimination(ts, body) {
                    Some(Heads::AnEliminator) => true,
                    heads => match calls.by_cases(def) {
                        Some(_) if heads.is_none() => true,
                        through => {
                            !alone
                                && (through == Some(ByCases::ThroughAMemo)
                                    || hands_its_eliminator_on(ts, body))
                        }
                    },
                }
                && calls.seen.is_a_written_definition(def)
                && (alone
                    || calls.seen.can_be_written_here(def)
                        && self.the_call_alone_waits(&link, waiting.len()))
            {
                last = Some(link);
            }
        }
        let Some((computed, told)) = self.stuck_as_calls(q, at, w, last.is_some(), unf, calls)
        else {
            return Ok(w);
        };
        // (Where the closure's call has an `unsure` list and is the very call that stands written, the written one stays: its arguments read as their author wrote them.)
        let stays = told
            && last.as_ref().is_some_and(|link| {
                link.rest().is_empty()
                    && (calls.kept.borrow().last()).is_some_and(|kept| kept.computed == computed)
                    && (self.clause_of(&stuck, outermost, calls))
                        .is_some_and(|clause| !clause.of.unsure.is_empty())
                    && !self.another_call_is_stuck(
                        (&stuck, waiting.len()),
                        std::slice::from_ref(link),
                        calls,
                    )
            });
        if stays {
            calls.kept.borrow_mut().pop();
        }
        let link = last.filter(|_| !told || stays).ok_or(computed)?;
        // what the call itself has come to: `computed`, beneath what follows the call's arguments
        let come_to = (link.rest().iter()).try_rfold(computed, |t, frame| below(ts, frame, t));
        let come_to = come_to.ok_or(computed)?;
        // An argument of the call that the stuck value still holds has been read. Read again, a nest of such calls would cost twice as much at each level.
        let (mut read, mut part, mut stuck_on) = (Vec::new(), computed, None);
        for (k, frame) in waiting.iter().enumerate().rev() {
            if let (Frame::App(x), Tm::App(_, u)) = (frame, ts.get(part)) {
                read.push((*x, u));
            }
            let Some(of) = below(ts, frame, part) else {
                break;
            };
            part = of;
            if k == outermost {
                stuck_on = Some(part);
            }
        }
        let mut call = self.quote_def_ref(link.def, link.lv);
        for (k, a) in arguments(&link.frames()[..link.spine.arguments()]).enumerate() {
            let u = match read.iter().find(|(x, _)| *x == a) {
                Some((_, u)) => *u,
                None => self.argument(q, &link.spine.at(k), a, unf, calls.computes_arguments),
            };
            call = ts.add(Tm::App(call, u));
        }
        let (computed_, depth) = (come_to, q.lvl);
        (calls.kept.borrow_mut()).push(WrittenCall {
            computed: computed_,
            call,
            stuck_on,
            depth,
        });
        Err(computed)
    }

    /// `w`, the constructor that `v` comes to; or, `Err`, the term that it reads back to, if the last call on the way is of a definition marked `pattern`: `calls` is told it.
    #[inline(never)]
    fn through_a_pattern(
        &mut self,
        q: Q,
        at: &At<'_>,
        (v, w): (Val, Whnf),
        unf: How<'_>,
        calls: &WrittenCalls<'_>,
    ) -> Result<Whnf, TmId> {
        self.m.meter.probe();
        let (mut next, mut last) = (self.force(v), None);
        while next.glued {
            last = Some(next);
            next = self.unfolding(next);
        }
        let link = last.and_then(|it| self.link(it)).filter(|link| {
            calls.patterns.get() < PATTERNS_KEPT
                && link.rest().is_empty()
                && calls.seen.is_a_pattern(link.def)
                && calls.seen.can_be_written_here(link.def)
        });
        let Some(link) = link else { return Ok(w) };
        calls.patterns.set(calls.patterns.get() + 1);
        let (ts, computed) = (self.ts, self.quote_at_how(q, at, w.v, unf));
        // the parts of the value with what was read for them, outermost first
        let (mut parts, mut next) = (vec![(w.v, computed)], 0);
        while let Some(&(part, its)) = parts.get(next).filter(|_| parts.len() < PATTERNS_KEPT) {
            next += 1;
            let fields = match (self.m.view(part), ts.get(its)) {
                (View::Con(_, fields), Tm::Con(..)) | (View::Rec(_, fields), Tm::Rec(_)) => fields,
                _ => continue,
            };
            for (field, read) in fields.iter().zip(ts.children(its)) {
                self.step();
                parts.push((self.m.force(field), read));
            }
        }
        let mut call = self.quote_def_ref(link.def, link.lv);
        for (k, a) in arguments(link.frames()).enumerate() {
            // (An argument that the constructors hold has been read.)
            let value = self.m.force(a);
            let u = match parts.iter().find(|(part, _)| *part == value) {
                Some((_, read)) => *read,
                None => self.quote_at_how(q, &link.spine.at(k), a, unf),
            };
            call = ts.add(Tm::App(call, u));
        }
        let (stuck_on, depth) = (None, q.lvl);
        (calls.kept.borrow_mut()).push(WrittenCall {
            computed,
            call,
            stuck_on,
            depth,
        });
        Err(computed)
    }

    /// The term that the stuck value `w` reads back to (or its call: [`Self::confirmed_call`]), and whether all of it will be shown as a call. `calls` is told the call that each eliminator
    /// waiting in it is, where that is an eliminator of a function by cases and the match does not name them all; a call that is only proposed, if evaluation confirms it.
    /// `None`, and nothing is read, if `w` is not stuck, or none of them is such an eliminator and `read_anyway` is not set.
    pub(super) fn stuck_as_calls(
        &mut self,
        q: Q,
        at: &At<'_>,
        w: Whnf,
        read_anyway: bool,
        unf: How<'_>,
        calls: &WrittenCalls<'_>,
    ) -> Option<(TmId, bool)> {
        let stuck = self.stuck(w)?;
        let waiting = &stuck.1.frames;
        if !read_anyway && (0..waiting.len()).all(|k| self.clause_of(&stuck, k, calls).is_none()) {
            return None;
        }
        if let Some(call) = self.confirmed_call(q, &stuck, unf, calls) {
            return Some((call, true));
        }
        let computed = self.quote_at_how(
            q,
            at,
            w.v,
            How {
                as_it_stands: true,
                ..unf
            },
        );
        if !calls.computes_arguments && calls.shown_as_calls(computed) {
            return Some((computed, true));
        }
        // `parts[k]`: the part of `computed` that the head and the first `k` frames are, as far down as it is told
        let all = waiting.len();
        let (mut parts, mut told) = (vec![computed; all + 1], all);
        while told > 0
            && let Some(part) = below(self.ts, &waiting[told - 1], parts[told])
        {
            told -= 1;
            parts[told] = part;
        }
        // Each eliminator that waits, with the arguments that follow it. All of the value is told if each of them is.
        let (mut whole, mut each) = (told == 0, Vec::new());
        for k in (told..all).filter(|&k| is_elim(&waiting[k])) {
            let end = (k + 1..all).find(|&j| !is_app(&waiting[j])).unwrap_or(all);
            let kept = (self.clause_of(&stuck, k, calls))
                .filter(|it| !it.of.proposed || self.the_proposed_call(&stuck, k, it).is_some())
                .and_then(|clause| self.call_of_the_clause(q, &parts[k..=end], clause, unf));
            whole &= kept.is_some();
            each.extend(kept);
        }
        // (Where one of them is not told, the caller may know a call that stands written for the whole, whose arguments are read from values.)
        whole = whole || calls.computes_arguments && calls.shown_as_calls(computed);
        each.retain(|kept: &WrittenCall| whole || !read_anyway || kept.computed != computed);
        calls.kept.borrow_mut().extend(each);
        Some((computed, whole))
    }

    /// In a form that keeps calls: the call that the stuck value is, written without a reading of its one eliminator, if the function recurses through a memo, the place can write its name,
    /// and evaluation confirms the call.
    #[inline(never)]
    fn confirmed_call(
        &mut self,
        q: Q,
        stuck: &(Head, Spine),
        mut unf: How<'_>,
        calls: &WrittenCalls<'_>,
    ) -> Option<TmId> {
        unf.calls = Some(unf.calls.map(|_| Stands::Inside)?);
        let (ts, waiting) = (self.ts, &stuck.1.frames);
        let plain = |it: &Frame| matches!(it, Frame::App(_) | Frame::Proj(_));
        let k = waiting.iter().position(|it| !plain(it))?;
        waiting[k + 1..].iter().all(plain).then_some(())?;
        let clause = self.clause_of(stuck, k, calls)?;
        let f = clause.of.function;
        let through_a_memo = calls.by_cases(f) == Some(ByCases::ThroughAMemo);
        (clause.of.proposed && through_a_memo && calls.seen.can_be_written_here(f)).then_some(())?;
        let args = self.the_proposed_call(stuck, k, &clause)?;
        let mut call = self.quote_function(&clause);
        for a in args {
            call = ts.add(Tm::App(call, self.argument(q, &At::Unknown, a, unf, false)));
        }
        for (j, &frame) in waiting
            .iter()
            .enumerate()
            .skip(k + 1 + clause.of.after as usize)
        {
            call = ts.add(match frame {
                Frame::App(a) => Tm::App(call, self.quote_at_how(q, &stuck.1.at(j), a, unf)),
                Frame::Proj(label) => Tm::Proj(call, self.name(label)),
                _ => unreachable!("asked above"),
            });
        }
        Some(call)
    }

    /// The motive of the eliminator, for the sort that it eliminates, if it is a marked λ: with what it marks and the number of variables around it.
    pub(super) fn motive_of(&mut self, frame: Val) -> Option<(Val, Eliminator, u32)> {
        let part = self.m.elim_part(self.m.part(frame, 1), None);
        let at = 2 + self.m.params(part).len() + self.m.aux(frame) as usize;
        let motive = self.m.open(self.m.part(part, at));
        self.marked(motive)
            .map(|(body, around)| (motive, body, around))
    }

    /// Which eliminator of which function by cases the frame `k` of a stuck value is. Of several, the one that has the constructors of the cases
    /// around it, or whose call alone is found to compute to it.
    fn clause_of(
        &mut self,
        stuck: &(Head, Spine),
        k: usize,
        calls: &WrittenCalls<'_>,
    ) -> Option<Clause> {
        let Frame::Elim(frame) = stuck.1.frames[k] else {
            return None;
        };
        let (motive, body, around) = self.motive_of(frame)?;
        let mut all = calls.seen.clauses(body);
        let cases = super::marks::of(self.m, &super::copy_of(self.g).marked, motive)?.2;
        // (not those of a type that no call shows, as an index equation's)
        let shown = |c: &&ConRef| {
            let of_its_type =
                |a: &ArgumentFrom| matches!(a, ArgumentFrom::Con(d, _) if d.data == c.data);
            all.iter().any(|it| it.args.iter().any(of_its_type))
        };
        let (cases, others): (Vec<&ConRef>, Vec<_>) = cases.iter().partition(shown);
        let has = |it: &EliminatorOf, c: &ConRef| {
            let its = it
                .args
                .iter()
                .filter(|a| matches!(a, ArgumentFrom::Con(d, _) if d == c));
            its.count() >= cases.iter().filter(|d| **d == c).count()
        };
        let fits = |it: &EliminatorOf| cases.iter().all(|c| has(it, c));
        if all.len() > 1 {
            all.retain(fits);
        }
        // (one alone may be of another case than this one, which has no call)
        #[expect(
            clippy::disallowed_methods,
            reason = "the name of a type that the body in hand eliminates"
        )]
        let an_equation = |c: &&ConRef| {
            self.g
                .data(c.data)
                .is_some_and(|it| &*it.sorts[0].name == "Prim.Id")
        };
        let several = all.len() > 1 || !all.iter().all(fits) || !others.iter().all(an_equation);
        let all = all
            .into_iter()
            .filter(|it| it.env == around)
            .map(|of| Clause { of, motive });
        let mut all = all.filter(|it| {
            let unsure = vec![true; it.of.args.len()];
            let of = EliminatorOf {
                unsure,
                ..it.of.clone()
            };
            !several
                || self
                    .the_proposed_call(stuck, k, &Clause { of, motive })
                    .is_some()
        });
        all.next().filter(|_| all.next().is_none())
    }

    /// What the motive holds for the variable of this level.
    pub(super) fn held(&self, motive: Val, level: u32) -> Val {
        self.m.at_level(self.m.scope_of(motive), level)
    }

    /// The function, at the levels of its eliminator.
    fn function_of(&mut self, clause: &Clause) -> (new::DefId, Lenv) {
        let (d, lv) = (
            self.m.def_id(clause.of.function.0),
            self.m.scope_of(clause.motive).lv,
        );
        let n = self.m.levels_of(d);
        let levels = match lv.levels() {
            new::Levels::NONE => self.m.out().identity(n),
            given => given,
        };
        (d, Lenv::new(levels, lv.held()))
    }

    pub(super) fn quote_function(&mut self, clause: &Clause) -> TmId {
        let lv = self.function_of(clause).1;
        self.quote_def_ref(clause.of.function, lv)
    }

    /// The call that a stuck eliminator with its arguments is. `parts`: the terms that were read for what it is stuck on, for it applied to that, and
    /// for that applied to one argument more each.
    fn call_of_the_clause(
        &mut self,
        q: Q,
        parts: &[TmId],
        clause: Clause,
        unf: How<'_>,
    ) -> Option<WrittenCall> {
        let ts = self.ts;
        let (&stuck_on, &computed) = (parts.first()?, parts.last()?);
        let after = Vec::from_iter(parts[2..].iter().map(|part| ts.children(*part)[1]));
        let beyond = after.get(clause.of.after as usize..)?;
        let bound = !clause.of.unsure.is_empty();
        let q = if bound {
            q.within(self.steps() + ARGUMENT_STEPS)
        } else {
            q
        };
        let computes = unf.written_calls.is_some_and(|it| it.computes_arguments);
        let mut args: Vec<TmId> = Vec::new();
        for from in &clause.of.args {
            let u = match *from {
                ArgumentFrom::StuckOn => stuck_on,
                ArgumentFrom::After(k) => *after.get(k as usize)?,
                ArgumentFrom::Env(level) => {
                    let a = self.held(clause.motive, level);
                    self.argument(q, &At::Unknown, a, unf, computes)
                }
                ArgumentFrom::Con(c, fields) => {
                    let fields = args.split_off(args.len().checked_sub(fields as usize)?);
                    self.constructor_at(c, &fields)
                }
            };
            args.push(u);
        }
        if bound && self.steps() > q.until {
            return None;
        }
        let head = self.quote_function(&clause);
        let call = (args.iter().chain(beyond)).fold(head, |f, &u| ts.add(Tm::App(f, u)));
        let (stuck_on, depth) = (Some(stuck_on), q.lvl);
        Some(WrittenCall {
            computed,
            call,
            stuck_on,
            depth,
        })
    }

    /// The arguments of the call that `clause` proposes, if that call computes to the stuck value under its first frames: up to the eliminator at frame `k` and the arguments that this takes.
    /// The call must be well typed: whoever proposes it sees to that, or marks the arguments that it is not sure of, and those are typed here before anything is applied.
    #[inline(never)]
    fn the_proposed_call(
        &mut self,
        (head, stuck): &(Head, Spine),
        k: usize,
        clause: &Clause,
    ) -> Option<Vec<Val>> {
        let upto = stuck.frames.get(..k + 1 + clause.of.after as usize)?;
        let (mut args, mut made): (Vec<Val>, _) = (Vec::new(), Vec::new());
        for from in &clause.of.args {
            let a = match *from {
                ArgumentFrom::StuckOn => self.upto(stuck, k),
                ArgumentFrom::After(j) => match upto.get(k + 1 + j as usize)? {
                    Frame::App(a) => *a,
                    _ => return None,
                },
                ArgumentFrom::Env(level) => self.held(clause.motive, level),
                ArgumentFrom::Con(c, n) => {
                    let fields = args.split_off(args.len().checked_sub(n as usize)?);
                    let c = self.m.con_id(c.data.0, c.con);
                    self.m.con_value(c, &fields)
                }
            };
            args.push(a);
            made.push(a);
        }
        let (d, lv) = self.function_of(clause);
        if clause.of.unsure.contains(&true) {
            let (clause, held) = (&clause.of, OneValue::new());
            let typing = Typing {
                clause,
                made,
                stuck,
                k,
                held,
            };
            let mut ty = self.m.def_type(d, lv);
            for step in typing.last_steps(typing.made.len(), usize::MAX) {
                let pi = Some(self.m.force(ty)).filter(|it| it.tag() == Tag::Pi)?;
                let dom = self.m.pi_dom(pi);
                typing.step(self, step, dom)?;
                ty = self.m.pi_cod(pi, typing.made[step]);
            }
        }
        let call = self.m.call_value(d, lv, &args);
        let come_to = self.force_full(call);
        let (its, come_to) = self.stuck(come_to)?;
        (its == *head && OneValue::new().spines(self, &come_to.frames, upto)).then_some(args)
    }

    /// Whether the stuck value, in its first `nframes` frames, is confirmed to be a call other than each of `links`.
    #[inline(never)]
    pub(super) fn another_call_is_stuck(
        &mut self,
        (stuck, nframes): (&(Head, Spine), usize),
        links: &[Link],
        calls: &WrittenCalls<'_>,
    ) -> bool {
        let waiting = &stuck.1.frames[..nframes];
        let told = waiting.iter().rposition(is_elim).and_then(|k| {
            let clause = self.clause_of(stuck, k, calls).filter(|c| c.of.proposed)?;
            let mut args = self.the_proposed_call(stuck, k, &clause)?;
            // (what the eliminator is applied to beyond what it takes, the call is applied to)
            let beyond = waiting
                .get(k + 1 + clause.of.after as usize..)
                .unwrap_or_default();
            args.extend(arguments(beyond));
            beyond
                .iter()
                .all(is_app)
                .then_some((clause.of.function, args))
        });
        let Some((function, args)) = told else {
            return false;
        };
        let held = OneValue::new();
        !links.iter().any(|link| {
            link.def == function
                && link.spine.arguments() == args.len()
                && (args.iter().zip(arguments(link.frames())))
                    .all(|(a, b)| held.values(self, *a, b))
        })
    }
}

/// Types a proposed call by its values. Each argument that is marked unsure is found to have its domain before the codomain is taken at it. A no says only that it was not found.
struct Typing<'a> {
    clause: &'a EliminatorOf,
    /// the value of each entry of the clause's `args`. An entry is a step: it puts a term on a stack, and a `Con` first takes its fields off.
    made: Vec<Val>,
    /// the stuck value, and which of its frames the eliminator is
    stuck: &'a Spine,
    k: usize,
    held: OneValue,
}

impl<'h> Typing<'_> {
    /// The steps that make the last `n` terms on the stack, or all of them, as it stands before the step `before`: the first first.
    fn last_steps(&self, mut before: usize, n: usize) -> Vec<usize> {
        let mut steps = Vec::new();
        while steps.len() < n && before > 0 {
            steps.push(before - 1);
            let mut parts = 1;
            while parts > 0 {
                before -= 1;
                parts = match self.clause.args[before] {
                    ArgumentFrom::Con(_, fields) => parts - 1 + fields,
                    _ => parts - 1,
                };
            }
        }
        steps.reverse();
        steps
    }

    /// Whether what the step makes has the type `ty`.
    fn step(&self, r: &mut Reader<'_, 'h>, step: usize, ty: Val) -> Option<()> {
        r.m.deeper();
        // (what the eliminator's own type says of what it eliminates, and of what it is applied to)
        let told = match (self.clause.args[step], self.stuck.frames[self.k]) {
            (ArgumentFrom::Con(c, n), _) => {
                let fields = self.last_steps(step, n as usize);
                let values = Vec::from_iter(fields.iter().map(|field| self.made[*field]));
                let field = |r: &mut Reader<'_, 'h>, j: usize, ty| self.step(r, fields[j], ty);
                return self.constructor(r, (c, &values), ty, &field);
            }
            _ if !self.clause.unsure[step] => return Some(()),
            (ArgumentFrom::StuckOn, Frame::Elim(frame)) => {
                let eliminator = r.eliminator(frame);
                let (its, args) = r.m.function(eliminator);
                r.m.along(its, args, true).some()
            }
            (ArgumentFrom::After(j), _) => r.type_at(&self.stuck.at(self.k + 1 + j as usize)),
            _ => None,
        };
        match told.is_some_and(|told| self.types(r, told, ty)) {
            true => Some(()),
            false => self.value(r, self.made[step], ty),
        }
    }

    /// Whether two types are one. Two function types are held at a variable of their domain, which nothing reads back.
    fn types(&self, r: &mut Reader<'_, 'h>, mut a: Val, mut b: Val) -> bool {
        r.m.meter.probe();
        while !self.held.values(r, a, b) {
            let (p, q) = (r.m.force(a), r.m.force(b));
            if [p.tag(), q.tag()] != [Tag::Pi; 2] || self.held.left.get() == 0 {
                return false;
            }
            let (dom, other) = (r.m.pi_dom(p), r.m.pi_dom(q));
            if !self.types(r, dom, other) {
                return false;
            }
            let x = r.m.variable(METAS - 1 - self.held.left.get(), dom).1;
            (a, b) = (r.m.pi_cod(p, x), r.m.pi_cod(q, x));
        }
        true
    }

    /// Whether `v` has the type `ty`: a stuck value or a call by its own type, a constructor or a record value by its fields, a literal by its sort, a declared type by its former's type.
    fn value(&self, r: &mut Reader<'_, 'h>, v: Val, ty: Val) -> Option<()> {
        r.m.deeper();
        self.held.left.set(self.held.left.get().checked_sub(1)?);
        let (folded, v) = (r.force(v).v, r.m.force(v));
        for w in [folded, v] {
            if w.neutral()
                && let Some(its) = r.m.type_of(w).some()
                && self.types(r, its, ty)
            {
                return Some(());
            }
        }
        let ty = r.m.force(ty);
        match (r.m.view(v), r.m.view(ty)) {
            (View::Con(c, values), _) => {
                let field = |r: &mut Reader<'_, 'h>, j, ty| self.value(r, values.get(j), ty);
                self.constructor(r, (r.con(c), &values.to_vec()), ty, &field)
            }
            (View::Rec(labels, fields), View::RecTy(..) | View::Record(..)) => {
                (labels == r.m.labels(ty)).then_some(())?;
                (0..fields.len()).try_for_each(|k| {
                    let ty = r.m.entry_type(ty, new::FIELDS, k, |_, j| fields.get(j));
                    self.value(r, fields.get(k), ty)
                })
            }
            (View::Data(..) | View::Record(..), View::Type(_)) => {
                let (its, args) = r.m.function(v);
                let its = r.m.along(its, args, false);
                self.held.values(r, its, ty).then_some(())
            }
            (_, View::Data(sort, ..)) if r.is_a_literal(v) => {
                let (c, _) = r.m.as_con(v)?;
                (r.m.con_ref(c).data == sort).then_some(())
            }
            _ => None,
        }
    }

    /// Whether the constructor at `values` has the type `ty`: that is its sort, each field has its type, which `field` is asked, and the constructor's indices are the type's.
    fn constructor(
        &self,
        r: &mut Reader<'_, 'h>,
        (c, values): (ConRef, &[Val]),
        ty: Val,
        field: &dyn Fn(&mut Reader<'_, 'h>, usize, Val) -> Option<()>,
    ) -> Option<()> {
        let (ty, c) = (r.m.force(ty), r.m.con_id(c.data.0, c.con));
        let (View::Data(data, sort, lv, _), (of, _, con, _)) = (r.m.view(ty), r.m.con_of(c)) else {
            return None;
        };
        ((data, sort) == (of, con.sort)).then_some(())?;
        let mut env = r.m.push_all(Scope::empty(lv), r.m.params(ty).iter());
        for (j, value) in values.iter().enumerate() {
            let its = r.m.entry_type(ty, r.m.con_ref(c).at, j, |_, k| values[k]);
            field(r, j, its)?;
            if let new::globals::Field::Ext(_) = con.fields[j] {
                env = r.m.push_on(env, *value);
            }
        }
        let mut indices = con.indices.iter().zip(r.m.indices(ty).iter());
        let alike = indices.all(|(&index, its)| {
            let index = r.m.eval_in(env, index);
            self.held.values(r, index, its)
        });
        alike.then_some(())
    }
}

/// A comparison of two values part by part. Its yes is sufficient for the two to convert. No variable is made and no type is asked for, which a variable under a λ may not have.
/// Two closures are one if they have one text and agree on what it mentions, its marks aside: an eliminator that a hypothesis has come back to keeps what was in scope at the first call.
struct OneValue {
    mentioned: RefCell<Map<new::Tm, Rc<[u32]>>>,
    found: RefCell<Set<(Val, Val)>>,
    /// how many pairs may still be looked at, and how many nodes of terms
    left: Cell<u32>,
    nodes_left: Cell<u32>,
}

impl OneValue {
    fn new() -> OneValue {
        OneValue {
            mentioned: Default::default(),
            found: Default::default(),
            left: HELD_PAIRS.into(),
            nodes_left: HELD_NODES.into(),
        }
    }

    fn values(&self, r: &mut Reader<'_, '_>, a: Val, b: Val) -> bool {
        if a == b {
            return true;
        }
        let Some(left) = self.left.get().checked_sub(1) else {
            return false;
        };
        self.left.set(left);
        r.step();
        let (a, b) = (r.force(a), r.force(b));
        if a == b || self.found.borrow().contains(&(a.v, b.v)) {
            return true;
        }
        let folded = match (r.link(a), r.link(b)) {
            (Some(x), Some(y)) => {
                (x.def, x.lv.levels()) == (y.def, y.lv.levels())
                    && self.spines(r, x.frames(), y.frames())
            }
            _ => false,
        };
        let one = folded || {
            let (a, b) = (r.force_full(a.v), r.force_full(b.v));
            a == b || self.head_forms(r, a, b)
        };
        if one {
            self.found.borrow_mut().insert((a.v, b.v));
        }
        one
    }

    fn head_forms(&self, r: &mut Reader<'_, '_>, a: Whnf, b: Whnf) -> bool {
        use Kind::*;
        if let (Some(x), Some(y)) = (r.stuck(a), r.stuck(b)) {
            return x.0 == y.0 && self.spines(r, &x.1.frames, &y.1.frames);
        }
        let [a, b] = [a.v, b.v].map(|v| match r.m.kind_of(v) {
            Some(Cases) => r.m.elim_part(v, None),
            _ => v,
        });
        let (Some(kind), Some(other)) = (r.m.kind_of(a), r.m.kind_of(b)) else {
            return false;
        };
        if (kind, r.m.aux(a)) != (other, r.m.aux(b)) || matches!(kind, Big | Str) {
            return false;
        }
        let (xs, ys) = (r.m.parts(a), r.m.parts(b));
        let levels = || Lenv::of(xs.get(0)).levels() == Lenv::of(ys.get(0)).levels();
        if xs.len() != ys.len() {
            return false;
        }
        let from = match kind {
            Rec | Con => 0,
            Data | Record | ElimPart | DataPart | RecordPart | PathConPart if levels() => 1,
            Clo | Pi if levels() => {
                let free = self.mentions(r, r.m.text_in(a));
                let (x, y) = (r.m.scope_of(a), r.m.scope_of(b));
                let alike = |&i: &u32| self.values(r, r.m.at_index(x, i), r.m.at_index(y, i));
                return free.is_some_and(|free| free.iter().all(alike));
            }
            _ => return false,
        };
        (xs.from(from).iter().zip(ys.from(from).iter())).all(|(x, y)| self.values(r, x, y))
    }

    fn spines(&self, r: &mut Reader<'_, '_>, xs: &[Frame], ys: &[Frame]) -> bool {
        xs.len() == ys.len()
            && xs.iter().zip(ys).all(|(x, y)| match (*x, *y) {
                _ if r.same_frame(x, y) => true,
                (Frame::App(x), Frame::App(y)) => self.values(r, x, y),
                (Frame::Elim(c), Frame::Elim(d)) => {
                    let (c, d) = (r.eliminator(c), r.eliminator(d));
                    self.values(r, c, d)
                }
                _ => false,
            })
    }

    /// The free variables of `t`. `None`: there are no nodes left to go over.
    fn mentions(&self, r: &mut Reader<'_, '_>, t: new::Tm) -> Option<Rc<[u32]>> {
        if let Some(known) = self.mentioned.borrow().get(&t) {
            return Some(Rc::clone(known));
        }
        let (mut parts, mut free, mut met) = (vec![(t, 0)], Vec::new(), new::Set::default());
        while let Some((part, binders)) = parts.pop() {
            self.nodes_left.set(self.nodes_left.get().checked_sub(1)?);
            match (r.m.terms.var(part), super::marks::under(r.m, part)) {
                _ if r.m.terms.loose(part) <= binders || !met.insert((part, binders)) => {}
                (Some(i), _) => free.push(i - binders),
                (_, Some((_, body))) => parts.push((body, binders)),
                _ => parts.extend(r.m.terms.kids(part).map(|(c, k)| (c, binders + k))),
            }
        }
        free.sort_unstable();
        free.dedup();
        let free: Rc<[u32]> = free.into();
        self.mentioned.borrow_mut().insert(t, Rc::clone(&free));
        Some(free)
    }
}
