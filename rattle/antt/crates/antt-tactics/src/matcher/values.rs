// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values taken apart.

use super::{Frame, Key, Spine};
use crate::tc::{RIGID, Tc};
use antt_values::{BlankId, DefId, Kind, Map, Node, Open, Run, Set, Tag, Tm, Val, View};

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    /// of values under many frames, their heads, each with [`Tc::moves_in`] at its finding
    heads: Map<Val, (Val, u32)>,
}

/// Under more frames than these a head is kept.
const FEW: usize = 3;
/// The steps in which a closed value has to show its constructor.
const TO_SHOW: u64 = 16;

impl Spine {
    /// The arguments of all applications, in order.
    pub fn arguments(&self) -> impl Iterator<Item = Val> {
        self.frames.iter().filter_map(|it| match *it {
            Frame::App(x) => Some(x),
            _ => None,
        })
    }
}

impl<'h> Tc<'_, 'h> {
    /// What was found of the value holds until this changes.
    pub(super) fn moves_in(&self, v: Val) -> u32 {
        if v.meta() { self.m.moves() } else { 0 }
    }

    /// An application, projection, elimination or path application of part 0. The other eliminations of the cube are heads.
    pub(super) fn is_a_frame(&self, v: Val) -> bool {
        v.neutral()
            && matches!(
                self.m.kind(v),
                Kind::App | Kind::Proj | Kind::ExtApp | Kind::Elim
            )
    }

    /// What lies under all frames of an opened value; a call's node counts as a head. It is asked very often, also of values with thousands of frames.
    pub fn head_of(&mut self, whole: Val) -> Val {
        let mut v = whole;
        for _ in 0..FEW {
            if !self.is_a_frame(v) {
                return v;
            }
            self.m.tick();
            v = self.m.below(v);
        }
        if self.is_a_frame(v) {
            self.far_head(whole, v)
        } else {
            v
        }
    }

    /// The same, from the frame `v` on. It is kept until a blank is solved on which it may turn.
    #[cold]
    fn far_head(&mut self, whole: Val, mut v: Val) -> Val {
        let now = self.moves_in(whole);
        if let Some(&(head, at)) = self.matcher.values.heads.get(&whole)
            && at == now
        {
            return head;
        }
        while self.is_a_frame(v) {
            self.m.tick();
            v = self.m.below(v);
        }
        if self.matcher.values.heads.insert(whole, (v, now)).is_none() {
            self.m.holds_beside(size_of::<(Val, Val, u32)>());
        }
        v
    }

    /// Of a folded value that can still compute: the definition at its head.
    pub fn called(&mut self, v: Val) -> Option<DefId> {
        let head = v.waits().then(|| self.head_of(v))?;
        (head.tag() == Tag::Call).then(|| DefId(self.m.aux(head)))
    }

    /// `Val::stuck`, but false of a stuck `hcom` with no frame on it.
    pub fn is_stuck(&self, v: Val) -> bool {
        v.stuck() && self.m.kind(v) != Kind::StuckHCom
    }

    /// Whether a head form stands on a blank. An operation or a form of the cube that waits for one does not count.
    pub fn undetermined(&mut self, v: Val) -> bool {
        v.stale() && {
            let head = self.head_of(v);
            self.m.kind(head) == Kind::Blank
        }
    }

    /// `None` if the value, folded or forced, is not neutral. It takes no step: whoever goes through the frames pays for them.
    pub fn spine(&mut self, v: Val) -> Option<Spine> {
        v.neutral().then_some(())?;
        let (mut head, mut frames) = (v, Vec::new());
        loop {
            match self.m.view(head) {
                View::App(_, args) | View::Call(.., args) | View::Rigid(.., args) => {
                    frames.extend(args.iter().rev().map(Frame::App));
                }
                View::Proj(_, label) => frames.push(Frame::Proj(label)),
                View::ExtApp(..) => frames.push(Frame::ExtApp(head)),
                View::Elim(..) => frames.push(Frame::Elim(head)),
                _ => {}
            }
            if !self.is_a_frame(head) {
                break;
            }
            head = self.m.below(head);
        }
        frames.reverse();
        Some(Spine {
            whole: v,
            head,
            frames,
        })
    }

    /// The head with its first `n` frames; the whole if it has no more.
    pub fn cut(&mut self, s: &Spine, n: usize) -> Val {
        let Some(mut left) = s.frames.len().checked_sub(n).filter(|&it| it > 0) else {
            return s.whole;
        };
        let mut v = s.whole;
        loop {
            match self.m.view(v) {
                View::Call(d, lv, args) | View::Rigid(d, lv, args) => {
                    return self.m.call(d, lv, args.to(args.len() - left));
                }
                View::App(f, args) if args.len() > left => {
                    let f = self.m.open(f);
                    return self.m.apps(f, args.to(args.len() - left).iter());
                }
                View::App(_, args) => left -= args.len(),
                _ => left -= 1,
            }
            v = self.m.below(v);
            if left == 0 {
                return v;
            }
        }
    }

    /// The key of a blank or a rigid variable.
    pub fn key_of(&self, head: Val) -> Option<Key> {
        match self.m.kind_of(head)? {
            Kind::Blank => Some(Key::Blank(BlankId(self.m.aux(head)))),
            Kind::Var if self.m.aux(head) >= RIGID => Some(Key::Rigid(self.m.aux(head))),
            _ => None,
        }
    }

    /// Whether one of these variables stands in the value as it is written.
    pub(super) fn names_one_of(&mut self, v: Val, keys: &[Key]) -> bool {
        let (mut work, mut seen) = (
            Vec::from_iter((!keys.is_empty()).then_some(v)),
            Set::default(),
        );
        while let Some(v) = work.pop() {
            let v = self.m.peek(v);
            if !(self.m.open_in(v) == Open::Terms || self.names_a_rigid(v)) || !seen.insert(v) {
                continue;
            }
            self.m.deeper();
            let mut named = Vec::new();
            match self.m.view(v) {
                _ if self.key_of(v).is_some_and(|it| keys.contains(&it)) => return true,
                View::Var(_) => {}
                View::Blank(id, at) => {
                    let own = self.m.common(self.m.row(id).cx.env.list, at.list);
                    let moved = self.m.placed(id, at.list, self.m.count(own));
                    work.extend(moved.iter().rev().map(|it| it.1));
                }
                _ if self.m.is_closure(v) && self.m.terms.hole(self.m.text_in(v)) => {
                    self.m.open_blanks_of(self.m.text_in(v), &mut named);
                    work.extend(self.m.parts(v).iter().rev());
                }
                _ => work.extend(self.m.parts(v).iter().rev()),
            }
            if named.iter().any(|&b| keys.contains(&Key::Blank(b))) {
                return true;
            }
        }
        false
    }

    /// A data type, eliminator, record type or path constructor with all or some of its arguments: the value that carries the levels, the arguments, and
    /// `[kind, item, sort]` with kind 0, 1, 2, 3 in that order and sort 0 for the last two. An eliminator's cases count as the eliminator at them.
    pub fn constant(&mut self, v: Val) -> Option<(Val, Run<'h>, [u32; 3])> {
        let (kind, v) = match self.m.kind_of(v)? {
            Kind::Data | Kind::DataPart => (0, v),
            Kind::ElimPart => (1, v),
            Kind::Cases => (1, self.m.elim_part(v, None)),
            Kind::Record | Kind::RecordPart => (2, v),
            Kind::PathCon | Kind::PathConPart => (3, v),
            _ => return None,
        };
        let (parts, item) = (self.m.parts(v), self.m.aux(v));
        Some(match kind {
            0 | 1 => {
                let sort = parts.get(1).as_nat().expect("a sort");
                (v, parts.from(2), [kind, item, sort as u32])
            }
            _ => (v, parts.from(1), [kind, item, 0]),
        })
    }

    /// A number for the former of a head form, by which two are compared. Forms of one family share it: functions of a term, dimension or cofibration;
    /// functions of a face's proof; the forms of `hcom`; cofibrations; literals; constructors; declared types and constants short of arguments.
    pub fn shape(&self, v: Val) -> u8 {
        use Kind::*;
        let of_a_proof = |t| matches!(self.m.node(t), Node::Lam(antt_values::Binder::Proof(_), _));
        let like = match self.m.view(v) {
            View::Nothing => return 0,
            View::Zero | View::One | View::Dim(_) => return 1,
            View::Top | View::Bot | View::CofVar(_) | View::Symbol(_) => CofEq,
            View::Star => return 2,
            View::Interval => return 3,
            View::CofSort => return 4,
            View::Type(_) => return 5,
            View::Nat(_) | View::Char(_) => Big,
            View::Con(..) => Con,
            _ => match self.m.kind(v) {
                Clo if of_a_proof(self.m.text_in(v)) => Delay,
                Line | DimClo | Native => Clo,
                HComType | StuckHCom => FHCom,
                CofAnd | CofOr => CofEq,
                Str => Big,
                Cases | ElimPart | DataPart | RecordPart | PathConPart | Record => Data,
                kind => kind,
            },
        };
        6 + like as u8
    }

    /// The data declaration and the sort that a [`Frame::Elim`] eliminates.
    pub fn eliminator(&self, frame: Val) -> (u32, u32) {
        let mut cases = self.m.part(frame, 1);
        while cases.tag() == Tag::Cell {
            cases = self.m.cell(cases);
        }
        let data = match self.m.kind(cases) {
            Kind::Cases => match self.m.node(self.m.terms.head_of(self.m.text_in(cases))) {
                Node::Elim(d, ..) => d.0,
                _ => unreachable!("cases"),
            },
            _ => self.m.aux(cases),
        };
        (data, self.m.aux(frame))
    }

    /// Whether two term nodes agree in form, name, labels and number of children; levels and children are not looked at. Leaves must be equal, literals by value.
    pub fn same_node(&self, x: Tm, y: Tm) -> bool {
        use Node::*;
        let terms = self.m.terms;
        x == y
            || match (terms.node(x), terms.node(y)) {
                (Def(d, _), Def(e, _)) => d == e,
                (Data(d, s, _), Data(e, t, _)) | (Elim(d, s, ..), Elim(e, t, ..)) => {
                    (d, s) == (e, t)
                }
                (Record(r, _), Record(s, _)) => r == s,
                (PathCon(c, _), PathCon(d, _)) => c == d,
                (Type(_), Type(_)) => true,
                (Con(c, xs), Con(d, ys)) => c == d && xs.len() == ys.len(),
                (Proj(_, f), Proj(_, g)) => f == g,
                (Rec(f, _), Rec(g, _)) | (RecTy(f, _), RecTy(g, _)) => f == g,
                (Nat(a), Nat(b)) => a == b,
                (Char(a), Char(b)) => a == b,
                (Big(a), Big(b)) => a == b,
                (Str(a), Str(b)) => terms.spelling(a).eq(terms.spelling(b)),
                (Ext(n, _, a), Ext(m, _, b)) => n == m && a.len() == b.len(),
                (Blank(_), Blank(_)) => false,
                _ => {
                    let kids = terms.children(x).len();
                    terms.tag(x) == terms.tag(y) && kids > 0 && kids == terms.children(y).len()
                }
            }
    }

    /// The function of which a λ is the η-expansion, going by its text, over all its binders.
    pub fn eta_short(&mut self, v: Val) -> Option<Val> {
        (self.m.kind_of(v) == Some(Kind::Clo)).then_some(())?;
        let terms = self.m.terms;
        let (n, body) = terms.lams(self.m.text_in(v));
        let (f, args) = terms.applied(body);
        let (front, last) = args.split_at(args.len().checked_sub(n as usize)?);
        let bound = (last.iter().rev().zip(0..)).all(|(&x, k)| terms.var(x) == Some(k));
        let short = bound.then(|| self.app(f, front));
        let (at, short) = (
            self.m.scope_of(v),
            short.filter(|&t| !terms.mentions(t, 0, n))?,
        );
        Some(self.m.eval_with(at, &vec![Val::NONE; n as usize], short))
    }

    /// The value as far as it has been computed already; it takes no step of evaluation. Calls stay, so that spellings can be told apart.
    pub fn as_known(&mut self, mut v: Val) -> Val {
        loop {
            v = self.m.peek(v);
            match (v.tag() == Tag::Cell).then(|| self.m.cell(v).some()) {
                Some(Some(known)) => v = known,
                _ => return v,
            }
        }
    }

    /// Whether it is a constructor with fields, as known. A closed value, or an elimination of one, may be folded for 16 steps.
    pub fn has_fields(&mut self, v: Val) -> bool {
        let mut v = self.as_known(v);
        let closed = |it: Val| it.flags() & antt_values::value::OPEN == 0;
        if v.waits() && (closed(v) || self.m.kind(v) == Kind::Elim && closed(self.m.part(v, 0))) {
            v = self.within(TO_SHOW, |tc| tc.fold(v)).unwrap_or(v);
        }
        v.tag() == Tag::Con
    }

    /// Whether a clause has fired in this call: an argument computes to a constructor with fields, and the call's head form is stuck neither on the
    /// definition itself nor on what an argument is stuck on. Also true if that holds of an argument, down to `deep` levels. For advice.
    pub fn has_computed(&mut self, v: Val, deep: u32) -> bool {
        self.m.meter.probe();
        let v = self.fold(v);
        let Some(call) = self.spine(v).filter(|it| it.head.tag() == Tag::Call) else {
            return false;
        };
        let forms = Vec::from_iter(call.arguments().map(|x| self.m.force(x)));
        if forms.iter().any(|x| x.tag() == Tag::Con) {
            let form = self.m.force(v);
            let on = self.head_of(form);
            let itself =
                self.m.kind_of(on) == Some(Kind::Rigid) && self.m.aux(on) == self.m.aux(call.head);
            let waits = form.stuck() && forms.iter().any(|&x| x.stuck() && self.head_of(x) == on);
            if !(itself || waits) {
                return true;
            }
        }
        deep > 0 && call.arguments().any(|x| self.has_computed(x, deep - 1))
    }
}
