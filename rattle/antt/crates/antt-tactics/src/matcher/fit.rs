// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pattern and a place, read side by side.

use super::kept::Answers;
use super::under::Under;
use super::{Binds, Frame, HeldBack, Key, Spine, Var, Vars, Way};
use crate::tc::Tc;
use antt_values::{Binder, Cx, Kind, Open, Tag, Val, View};
use std::mem::take;
use std::rc::Rc;

/// One reading of a pattern against a place. It leaves its notes and reports in `b`.
pub(super) struct Fit<'x> {
    pub vars: Vars<'x>,
    pub b: &'x mut Binds,
    /// records fit stuck values by their fields
    pub eta: bool,
    pub fired: Option<&'x HeldBack>,
    /// If given, a variable with frames fits anything, and is listed here with its place.
    pub wild: Option<Vec<(Key, Val)>>,
    /// what the second reading keeps
    pub under: Option<Under>,
    /// the way of the nearest call in whose end the pattern in hand stands
    pub came_by: Option<Rc<Way>>,
    /// a call of the pattern has been unfolded
    pub has_unfolded: bool,
    /// the place that was last followed to its end, in search of a call like one of the pattern's stages
    pub followed: Val,
    pub kept: Answers,
    /// A projection has missed outside the pair in hand, or will have if this pair does not fit.
    pub missed_around: bool,
}

/// Where a pair of values stands, as far as that tells their types.
#[derive(Clone, Copy)]
pub(super) enum At {
    Unknown,
    /// argument `k` of these constants
    Argument(Val, Val, usize),
    /// an argument of these neutral values, with so many frames after it
    Frame(Val, Val, usize),
    /// part `k` of two constructors or records, whose own position has this number in `Under::positions`
    Part(usize, (Val, Val), usize),
    /// the bodies of two λs, with their function types and variables
    Body((Val, Val), (Val, Val)),
    /// the ends of two path types at this dimension
    End(Val, Val, Val),
}

/// How far the notes went, with what is taken back along with them.
#[derive(Clone, Copy)]
pub(super) struct Mark {
    pub terms: usize,
    pub levels: usize,
    numeral: bool,
    pub spoiled: usize,
}

impl<'x> Fit<'x> {
    pub fn new(vars: Vars<'x>, b: &'x mut Binds, eta: bool, fired: Option<&'x HeldBack>) -> Self {
        Fit {
            vars,
            b,
            eta,
            fired,
            wild: None,
            under: None,
            came_by: None,
            has_unfolded: false,
            followed: Val::NONE,
            kept: Answers::default(),
            missed_around: false,
        }
    }

    /// The same reading, going on over other variables.
    pub fn over<T>(&mut self, terms: &[Var], work: impl FnOnce(&mut Fit) -> T) -> T {
        let vars = Vars { terms, ..self.vars };
        let mut inner = Fit::new(vars, self.b, self.eta, self.fired);
        inner.under = self.under.take();
        let done = work(&mut inner);
        self.under = inner.under;
        self.kept.counts_too(&inner.kept);
        done
    }

    /// A reading of its own: it knows nothing of the pairs that were read before.
    pub fn anew(&mut self, read: impl FnOnce(&mut Self) -> bool) -> bool {
        let had = (take(&mut self.kept), take(&mut self.followed));
        let unfolded = take(&mut self.has_unfolded);
        let yes = read(self);
        let inner = take(&mut self.kept);
        ((self.kept, self.followed), self.has_unfolded) = (had, unfolded);
        self.kept.counts_too(&inner);
        yes
    }

    pub fn mark(&self) -> Mark {
        Mark {
            terms: self.b.terms.len(),
            levels: self.b.levels.len(),
            numeral: self.b.numeral,
            spoiled: self.under.as_ref().map_or(0, |it| it.spoiled.len()),
        }
    }

    pub fn back_to(&mut self, it: Mark) {
        self.b.terms.truncate(it.terms);
        self.b.levels.truncate(it.levels);
        self.b.numeral = it.numeral;
        if let Some(under) = &mut self.under {
            under.spoiled.truncate(it.spoiled);
        }
    }

    /// The caller's count has been passed, which is reported.
    pub fn is_over(&self, tc: &Tc) -> bool {
        let over = self.b.give_up_at.is_some_and(|it| tc.steps() > it);
        tc.matcher.cut_short.update(|was| was || over);
        over
    }

    /// Whether the place may be an instance of the pattern.
    pub fn fit(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
        tc.m.meter.probe();
        tc.spend(1);
        if self.is_over(tc) {
            return false;
        }
        // (the place is not folded yet, so that a bare variable is noted at it as it stands)
        let p = tc.fold(p);
        if p == t && self.is_plainly_closed(tc, p) {
            return true;
        }
        if let Some((var, s)) = self.unknown(tc, p) {
            let t = if s.frames.is_empty() { t } else { tc.fold(t) };
            if p == t && self.tests() {
                return true;
            }
            if s.frames.len() == var.own as usize {
                self.kept.looks += 1;
                return self.alone(tc, cx, var, t);
            }
            let framed = |fit: &mut Self, tc: &mut Tc| fit.framed(tc, cx, var, &s, t);
            return self.once(tc, (p, t), At::Unknown, framed);
        }
        let t = tc.fold(t);
        if tc.undetermined(t) {
            return true;
        }
        self.once(tc, (p, t), at, |fit, tc| match p.waits() {
            true => fit.calls(tc, cx, (p, t), at),
            false => fit.forms(tc, cx, (p, t), at),
        })
    }

    /// The variable at the head of a folded pattern, if it has its own arguments.
    fn unknown(&self, tc: &mut Tc, p: Val) -> Option<(Var, Spine)> {
        p.stuck().then_some(())?;
        // (most patterns have another head, and need no spine for this; what a stuck frame stands on is stuck)
        let mut head = p;
        while tc.is_a_frame(head) {
            head = tc.m.part(head, 0);
        }
        let key = tc.key_of(head)?;
        let var = self.vars.of(key)?;
        let s = tc.spine(p)?;
        (s.frames.len() >= var.own as usize).then_some((var, s))
    }

    /// The type of the variable and that of its note, if the note tells one.
    pub fn types_of(&self, tc: &mut Tc, cx: Cx, (key, note): (Key, Val)) -> Option<(Val, Val)> {
        Some((self.vars.of(key)?.ty, tc.type_in(cx, note)?))
    }

    /// No variable and no level that is sought stands in it.
    pub fn has_nothing_to_find(&self, tc: &mut Tc, p: Val) -> bool {
        self.vars.levels.is_empty() && tc.m.open_in(p) == Open::Nothing && !tc.names_a_rigid(p)
    }

    /// The same, seen without a look through solved blanks.
    pub fn is_plainly_closed(&self, tc: &mut Tc, p: Val) -> bool {
        self.vars.levels.is_empty() && !p.meta() && !tc.names_a_rigid(p)
    }

    /// A variable with no frame but its own arguments is noted at the place. A second value has to convert with the first.
    pub fn alone(&mut self, tc: &mut Tc, cx: Cx, var: Var, t: Val) -> bool {
        if self.under.is_some() {
            return self.alone_under(tc, cx, var, t);
        }
        let Some(old) = self.b.of(var.key) else {
            self.b.terms.push((var.key, t));
            return true;
        };
        if self.vars.sides {
            let [old, t] = [old, t].map(|it| tc.fold(it));
            return old == t && old.tag() == Tag::Var;
        }
        agree(tc, cx, old, t).unwrap_or(true)
    }

    /// The frames of two spines from these places on, of which there are as many.
    pub fn frames(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (p, from): (&Spine, usize),
        (t, front): (&Spine, usize),
    ) -> bool {
        let both = p.frames[from..].iter().zip(&t.frames[front..]);
        both.zip(0..).all(|(it, k)| match it {
            (&Frame::App(x), &Frame::App(y)) => {
                let untyped = |head: Val| head.tag() == Tag::Var && tc.m.part(head, 0) == Val::NONE;
                let at = match untyped(p.head) || untyped(t.head) {
                    true => At::Unknown,
                    false => At::Frame(p.whole, t.whole, p.frames.len() - 1 - from - k),
                };
                self.fit(tc, cx, (x, y), at)
            }
            (Frame::Proj(f), Frame::Proj(g)) => f == g,
            (&Frame::Elim(x), &Frame::Elim(y)) => self.eliminations(tc, cx, x, y),
            (Frame::ExtApp(_), Frame::ExtApp(_)) => true,
            _ => false,
        })
    }

    /// By the eliminator and all its arguments but the value that is taken apart. Levels are left to the types.
    pub fn eliminations(&mut self, tc: &mut Tc, cx: Cx, x: Val, y: Val) -> bool {
        if tc.eliminator(x) != tc.eliminator(y) {
            return false;
        }
        let [x, y] = [x, y].map(|it| tc.m.elim_whole(it, 0));
        let mut args = (tc.m.parts(x).iter().zip(tc.m.parts(y).iter()))
            .skip(2)
            .enumerate();
        args.all(|(k, both)| self.fit(tc, cx, both, At::Argument(x, y, k)))
    }

    /// Two declared constants fit by name, levels and arguments. None: neither is one.
    fn constants(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> Option<bool> {
        let both = (tc.constant(p), tc.constant(t));
        let (Some((x, xs, name)), Some((y, ys, its))) = both else {
            return (both.0.is_some() || both.1.is_some()).then_some(false);
        };
        let mut args = xs.iter().zip(ys.iter()).enumerate();
        Some(
            name == its
                && xs.len() == ys.len()
                && self.levels(tc, x, y)
                && args.all(|(k, both)| self.fit(tc, cx, both, At::Argument(x, y, k))),
        )
    }

    /// The pattern is a head form, and no variable heads it.
    fn forms(&mut self, tc: &mut Tc, cx: Cx, (p, place): (Val, Val), at: At) -> bool {
        // (a constant that does not unfold is a call as it is written too)
        if self.vars.sides && p.stuck() {
            let head = tc.m.stuck_head(p);
            if tc.m.kind(head) == Kind::Rigid {
                return self.as_written(tc, cx, p, place);
            }
        }
        let is_a_call = matches!(tc.m.view(place), View::Call(..) | View::Rigid(..));
        tc.matcher.met_a_call |= self.vars.may_guess && p.tag() == Tag::Lam && is_a_call;
        let t = tc.m.force(place);
        if tc.undetermined(t) {
            return true;
        }
        match (tc.is_stuck(p), tc.is_stuck(t)) {
            (true, true) => return self.both_stuck(tc, cx, p, t),
            (true, false) => {
                return match t.tag() {
                    Tag::Rec => self.stuck_at_a_record(tc, cx, p, t),
                    Tag::Lam => self.stuck_at_a_function(tc, cx, p, t),
                    _ => false,
                };
            }
            (false, true) => {
                return match p.tag() {
                    Tag::Rec => self.record_at_a_stuck(tc, cx, p, t),
                    Tag::Lam => self.function_at_a_stuck(tc, cx, (p, t), at),
                    _ => false,
                };
            }
            _ => {}
        }
        let literal = antt_values::Machine::is_literal;
        match (tc.m.view(p), tc.m.view(t)) {
            _ if literal(p) => literal(t) && tc.m.same_literal(p, t),
            (View::Con(c, xs), _) if literal(t) => {
                if !self.vars.peels {
                    self.b.numeral = true;
                    self.kept.looks += 1;
                    return true;
                }
                let (d, ys) = tc.m.peel(t);
                c == d && self.all(tc, cx, xs.iter().zip(ys.iter()))
            }
            (View::Con(c, xs), View::Con(d, _)) => {
                c == d && (xs.is_empty() || self.parts(tc, cx, (p, t), at))
            }
            (View::Rec(f, _), View::Rec(g, _)) => f == g && self.fields(tc, cx, (p, t), at),
            (View::Type(l), View::Type(k)) => self.level(tc, l, k),
            // (with all their arguments these fit unread; short of them they are constants)
            (View::PathCon(..), View::PathCon(..)) => true,
            (View::Ext(n, ..), View::Ext(k, ..)) => n == k && (n > 1 || self.paths(tc, cx, p, t)),
            (View::Pi(..), View::Pi(..)) | (View::RecTy(..), View::RecTy(..)) => {
                self.binders(tc, cx, (p, t), at)
            }
            _ => match self.constants(tc, cx, p, t) {
                Some(it) => it,
                None if tc.shape(p) != tc.shape(t) => false,
                None => !is_a_function(tc, p) || self.binders(tc, cx, (p, t), at),
            },
        }
    }

    pub fn all(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        mut pairs: impl Iterator<Item = (Val, Val)>,
    ) -> bool {
        pairs.all(|both| self.fit(tc, cx, both, At::Unknown))
    }

    /// Of two constructors or records.
    fn parts(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
        let mut both = tc.m.parts(p).iter().zip(tc.m.parts(t).iter()).enumerate();
        self.within(at, |fit, whole| {
            let at = |k| whole.map_or(At::Unknown, |n| At::Part(n, (p, t), k));
            both.all(|(k, both)| fit.fit(tc, cx, both, at(k)))
        })
    }

    fn fields(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), at: At) -> bool {
        let missed = take(&mut self.b.missed);
        let yes = self.parts(tc, cx, both, at);
        self.missed_in_a_record(tc, missed);
        yes
    }

    /// Two λs, function types or record types.
    pub fn binders(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), at: At) -> bool {
        if self.under.is_some() || self.vars.sides {
            return self.enter(tc, cx, both, at);
        }
        self.b.unread = true;
        self.kept.looks += 1;
        true
    }

    fn both_stuck(&mut self, tc: &mut Tc, cx: Cx, p: Val, t: Val) -> bool {
        let (Some(ours), Some(its)) = (tc.spine(p), tc.spine(t)) else {
            return false;
        };
        ours.frames.len() == its.frames.len()
            && self.same_head(tc, cx, ours.head, its.head)
            && self.frames(tc, cx, (&ours, 0), (&its, 0))
    }
}

/// A λ over a term, a dimension or a cofibration, or what computes like one; no partial element.
fn is_a_function(tc: &Tc, v: Val) -> bool {
    v.tag() == Tag::Lam
        && tc.m.kind(v) != Kind::Delay
        && !matches!(tc.m.view(v), View::Lam(Binder::Proof(_), _))
}

/// Whether two values for one variable convert; none, if the first tells no type.
pub(super) fn agree(tc: &mut Tc, cx: Cx, old: Val, new: Val) -> Option<bool> {
    if old == new {
        return Some(true);
    }
    let ty = tc.type_in(cx, old)?;
    Some(tc.is_of(cx, new, ty) && tc.m.conv(cx.depth as usize, ty, old, new))
}
