// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures: a node with the values of its free variables, and the frames that they are entered into.

use crate::held::Held;
use crate::machine::Machine;
use crate::term::{self, DEEP, FUZZY, Levels, Node, Tm};
use crate::value::*;

/// The set bits of a mask, the lowest first.
#[derive(Clone)]
pub struct Bits(pub u64);

impl Iterator for Bits {
    type Item = u32;
    #[inline(always)]
    fn next(&mut self) -> Option<u32> {
        let it = (self.0 != 0).then(|| self.0.trailing_zeros())?;
        self.0 &= self.0 - 1;
        Some(it)
    }

    #[inline(always)]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (
            self.0.count_ones() as usize,
            Some(self.0.count_ones() as usize),
        )
    }
}

/// Those, then the numbers of a list, each less the third, then a range.
#[derive(Clone)]
pub struct Free<'h>(Bits, &'h [u32], u32, std::ops::Range<u32>);

impl Iterator for Free<'_> {
    type Item = u32;
    #[inline(always)]
    fn next(&mut self) -> Option<u32> {
        let far = |list: &mut &[u32], by| Some(list.split_off_first()? - by);
        (self.0.next()).or_else(|| far(&mut self.1, self.2).or_else(|| self.3.next()))
    }

    #[inline(always)]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let all = self.0.size_hint().0 + self.1.len() + self.3.len();
        (all, Some(all))
    }
}

/// Of two lists that ascend, the second less `by`.
fn merged(a: &[u32], b: &[u32], by: u32) -> Vec<u32> {
    let mut b = b[b.partition_point(|&x| x < by)..]
        .iter()
        .map(|x| x - by)
        .peekable();
    let mut all = Vec::with_capacity(a.len() + b.len());
    for &x in a {
        while let Some(y) = b.next_if(|&y| y < x) {
            all.push(y);
        }
        all.push(x);
    }
    all.extend(b);
    all.dedup();
    all
}

/// An argument up to this size is evaluated when it is met, if that unfolds and computes nothing.
const LIGHT: u8 = 24;

impl<'h> Machine<'h> {
    /// The free variables of `t`; of a rooted text all below its bound. `under`: but for the innermost.
    #[inline(always)]
    pub fn free(&mut self, t: Tm, under: bool) -> Free<'h> {
        let (mask, by) = (self.terms.mask(t), u32::from(under));
        if mask < DEEP && self.terms.flags(t) & FUZZY == 0 {
            return Free(Bits(mask >> by), &[], 0, 0..0);
        }
        match self.terms.far(t) {
            Some(far) => Free(Bits((mask - DEEP) >> by), far, by, 0..0),
            None if self.terms.rooted(t) => Free(Bits(0), &[], 0, 0..self.terms.loose(t) - by),
            None => Free(Bits(0), self.listed(t, by), 0, 0..0),
        }
    }

    /// The variables that are written in a text whose node does not list them.
    #[cold]
    fn listed(&mut self, t: Tm, by: u32) -> &'h [u32] {
        self.meter.probe();
        if let Some(&known) = self.wide.get(&(t, by)) {
            self.meter.tick(known.len() as u64 / 8);
            return known;
        }
        let (mut few, mut all) = (Vec::new(), Vec::new());
        for (c, more) in self.terms.kids(t) {
            let under = more + by;
            match self.terms.flags(c) & FUZZY {
                _ if self.terms.loose(c) <= under => {}
                0 => few.extend(self.free(c, false).filter_map(|x| x.checked_sub(under))),
                _ if self.terms.rooted(c) && self.terms.written(c).2.is_some() => {
                    few.extend(self.written(c, false).filter_map(|x| x.checked_sub(under)))
                }
                _ => all = merged(&all, self.listed(c, 0), under),
            }
        }
        few.sort_unstable();
        let all = merged(&all, &few, 0);
        self.meter.tick(1 + all.len() as u64 / 4);
        let all = self.out().mk(Node::Big(&all));
        let Node::Big(all) = self.terms.node(all) else {
            unreachable!()
        };
        self.wide.insert((t, by), all);
        all
    }

    /// What of `lv` a text with these flags reads.
    #[inline(always)]
    pub fn trim(lv: Lenv, flags: u8) -> Lenv {
        let levels = if flags & term::LEVEL != 0 && !lv.levels().stand_for_themselves() {
            lv.levels()
        } else {
            Levels::NONE
        };
        let held = if flags & term::SYM != 0 {
            lv.held()
        } else {
            Held::NONE
        };
        Lenv::new(levels, held)
    }

    /// The closure of this kind. Of a `Line`, `t` stands under one more variable than `env` has.
    #[inline(never)]
    pub fn close(&mut self, kind: Kind, env: Env, t: Tm) -> Val {
        let (flags, under) = (self.terms.flags(t), kind == Kind::Line);
        let (lv, own) = (
            Self::trim(env.lv, flags).word(),
            if flags & term::SYM != 0 { SYM } else { 0 },
        );
        let own = own | self.lv_bit(Lenv::of(lv)) | if self.terms.hole(t) { META } else { 0 };
        if flags & FUZZY != 0 && self.terms.rooted(t) {
            return self.close_rooted(kind, env, t, lv, own);
        }
        let free = self.free(t, under);
        for x in free.clone() {
            self.fetch(env, x);
        }
        let mut new = self.begin_object(kind.tag(), own, 1 + free.size_hint().0);
        new.add(self, lv);
        for x in free {
            new.add(self, self.get(env, x));
        }
        self.end_object(new, kind, kind.tag(), t.0)
    }

    /// The variables that a rooted text writes out.
    pub(crate) fn written(&mut self, t: Tm, under: bool) -> Free<'h> {
        let ((_, mask, far), by) = (self.terms.written(t), u32::from(under));
        match far {
            Some(far) => Free(Bits((mask & !DEEP) >> by), far, by, 0..0),
            None => Free(Bits(0), self.listed(t, by), 0, 0..0),
        }
    }

    /// A rooted text runs in a frame under which lies a list of its oldest variables; of these the frame has only
    /// those that the text writes out. The first `keep` of the `all` variables of such a frame, as a list.
    pub(crate) fn root_of(&mut self, env: Env, all: u32, keep: u32) -> Val {
        if keep == 0 {
            return Val::NONE;
        }
        let root = Val(self.slot((env.top - all as usize).wrapping_sub(1)).get());
        let mut list = self.cut(root, keep);
        for level in self.count(list)..keep {
            let v = self.fetch(env, all - 1 - level);
            list = self.link(list, v, 0);
        }
        self.assert_kind(list, |it| it == Kind::Link);
        list
    }

    /// How many variables are around a rooted text, and how many of the innermost no blank shares.
    fn around(&self, t: Tm, under: bool) -> (u32, u32) {
        let by = u32::from(under);
        let reach = self.terms.written(t).0;
        (self.terms.loose(t) - by, reach.saturating_sub(by))
    }

    /// [lenv, the list, the variables that are written out and not in it…]
    #[cold]
    fn close_rooted(&mut self, kind: Kind, env: Env, t: Tm, lv: Val, own: u64) -> Val {
        let under = kind == Kind::Line;
        let (all, inner) = self.around(t, under);
        let list = self.root_of(env, all, all - inner);
        let (stack, free) = (
            self.stack(),
            self.written(t, under).take_while(|&x| x < inner),
        );
        free.clone().for_each(|x| _ = self.fetch(env, x));
        let values = free.map(|x| stack.get(env, x));
        self.make(
            kind,
            kind.tag(),
            t.0,
            own,
            [lv, list].into_iter().chain(values),
        )
    }

    /// A frame for a rooted text over this list. `value` gives the innermost `inner` variables by place and index.
    pub(crate) fn lay_rooted(
        &mut self,
        t: Tm,
        under: bool,
        lv: Lenv,
        mut list: Val,
        inner: u32,
        value: impl Fn(&mut Self, usize, u32) -> Val,
    ) -> Env {
        let all = self.terms.loose(t) - u32::from(under);
        self.push(list);
        let top = self.sp + all as usize;
        self.raise_sp(top);
        for (k, x) in self.written(t, under).enumerate() {
            let v = if x < inner {
                value(self, k, x)
            } else {
                list = self.cut(list, all - x);
                self.last(list, all - x)
            };
            self.slot(top - 1 - x as usize).set(v.0);
        }
        Env { top, lv }
    }

    /// `let` in a rooted text: the list takes the variable at once, so that a run of them costs no more than its length.
    #[cold]
    pub(crate) fn let_rooted(&mut self, env: Env, t: Tm, body: Tm, x: Val, entry: usize) -> Env {
        let all = self.terms.loose(t);
        let own = env.top == self.sp && env.top > entry + all as usize;
        let env = if own { env } else { self.raise(env, t) };
        if self.terms.rooted(body) && self.terms.written(body).0 == 0 {
            let list = self.root_of(env, all, all);
            let list = self.link(list, x, 0);
            self.slot(env.top - all as usize - 1).set(list.0);
        }
        self.bind(env, x)
    }

    /// The value that a closure holds for the variable `x` around its text; `NONE` if it holds none.
    pub(crate) fn held_at(&self, clo: Val, x: u32) -> Val {
        self.meter.probe();
        let (header, parts) = (self.header(clo), self.words_of(clo));
        self.assert_kind_in_tests(clo, Kind::is_closure);
        let (t, under) = (Tm(header.aux()), header.kind() == Kind::Line);
        let (mut mask, by, mut first) = (self.terms.mask(t), u32::from(under), 1);
        if mask < DEEP && self.terms.flags(t) & FUZZY == 0 {
            let mask = mask >> by;
            return match x < 63 && mask >> x & 1 == 1 {
                true => parts.get(1 + (mask & ((1 << x) - 1)).count_ones() as usize),
                false => Val::NONE,
            };
        }
        let mut far = self.terms.far(t);
        if self.terms.rooted(t) {
            let (all, inner) = self.around(t, under);
            if x >= inner {
                return self.last(self.cut(parts.get(1), all - x), all - x);
            }
            ((_, mask, far), first) = (self.terms.written(t), 2);
        }
        let at = match far {
            Some(far) => Free(Bits((mask & !DEEP) >> by), far, by, 0..0).position(|y| y == x),
            None => self.wide[&(t, by)].binary_search(&x).ok(),
        };
        at.map_or(Val::NONE, |k| parts.get(first + k))
    }

    #[cold]
    fn enter_rooted(&mut self, clo: Val, t: Tm, under: bool) -> Env {
        let parts = self.parts(clo);
        let (lv, inner) = (Lenv::of(parts.get(0)), self.around(t, under).1);
        self.lay_rooted(t, under, lv, parts.get(1), inner, |_, k, _| {
            parts.get(2 + k)
        })
    }

    /// A frame in which the free variables of `t` have the values that `value` gives by place and index.
    #[inline(always)]
    pub fn lay(
        &mut self,
        t: Tm,
        under: bool,
        lv: Lenv,
        value: impl Fn(&mut Self, usize, u32) -> Val,
    ) -> Env {
        let top = self.sp + self.terms.loose(t).saturating_sub(under.into()) as usize;
        self.raise_sp(top);
        for (k, x) in self.free(t, under).enumerate() {
            self.slot(top - 1 - x as usize).set(value(self, k, x).0);
        }
        Env { top, lv }
    }

    /// A closure's node and environment. Whoever asks puts `sp` back.
    #[inline(always)]
    pub fn enter(&mut self, clo: Val) -> (Env, Tm) {
        let (header, parts) = (self.header(clo), self.words_of(clo));
        let (t, under) = (Tm(header.aux()), header.kind() == Kind::Line);
        assert!(header.kind().is_closure());
        if self.terms.rooted(t) {
            return (self.enter_rooted(clo, t, under), t);
        }
        (
            self.lay(t, under, Lenv::of(parts.get(0)), |_, k, _| parts.get(k + 1)),
            t,
        )
    }

    /// An environment on top of the stack in which `t` has the value that it has in `env`.
    #[inline(always)]
    pub fn on_top(&mut self, env: Env, t: Tm) -> Env {
        if env.top == self.sp {
            env
        } else {
            self.raise(env, t)
        }
    }

    #[inline(never)]
    pub(crate) fn raise(&mut self, env: Env, t: Tm) -> Env {
        if self.terms.rooted(t) {
            let (all, inner) = self.around(t, false);
            let list = self.root_of(env, all, all - inner);
            let from = |m: &mut Self, _, x| m.pass_on(env, x);
            return self.lay_rooted(t, false, env.lv, list, inner, from);
        }
        self.lay(t, false, env.lv, |m, _, x| m.pass_on(env, x))
    }

    /// A variable's value, which is made if it has not been.
    #[inline(always)]
    pub fn fetch(&mut self, env: Env, x: u32) -> Val {
        let v = self.get(env, x);
        if v.as_unmade().is_none() {
            v
        } else {
            self.make_now(env, x)
        }
    }

    #[inline(never)]
    fn make_now(&mut self, env: Env, x: u32) -> Val {
        self.meter.probe();
        let (cases, sort) = self.get(env, x).as_unmade().expect("not made");
        let made = match sort {
            ARGUMENT => self.put_off(cases.payload()).unwrap_or_else(|(outer, t)| {
                let v = self.later_slow(outer, t);
                self.settle_argument(cases.payload(), v);
                v
            }),
            CASES => self.close(
                Kind::Cases,
                Env {
                    top: env.top - 1 - x as usize,
                    ..env
                },
                Tm(cases.payload() as u32),
            ),
            _ => self.mk_frame(Kind::Elim, sort, self.get(env, x + 1), [cases]),
        };
        self.slot(env.top - 1 - x as usize).set(made.0);
        made
    }

    /// The same for a slot of a higher frame, where an argument may go on waiting.
    #[inline(always)]
    pub(crate) fn pass_on(&mut self, env: Env, x: u32) -> Val {
        let v = self.get(env, x);
        if matches!(v.as_unmade(), None | Some((_, ARGUMENT))) {
            v
        } else {
            self.make_now(env, x)
        }
    }

    /// Lays an argument's text and environment on the stack.
    pub(crate) fn put_aside(&mut self, env: Env, t: Tm) {
        self.push(Val::nat((env.top as u64) << 32 | u64::from(t.0)));
        self.push(env.lv.word());
    }

    /// What lies at that place now: the value, or still those.
    pub(crate) fn put_off(&self, at: usize) -> Result<Val, (Env, Tm)> {
        let (first, lv) = (self.slot(at).get(), Val(self.slot(at + 1).get()));
        let env = Env {
            top: (first >> 33) as usize,
            lv: Lenv::of(lv),
        };
        if lv == Val::NONE {
            Ok(Val(first))
        } else {
            Err((env, Tm((first >> 1) as u32)))
        }
    }

    pub(crate) fn settle_argument(&self, at: usize, v: Val) {
        self.slot(at).set(v.0);
        self.slot(at + 1).set(Val::NONE.0);
    }

    /// A function of one more variable.
    pub fn line(&mut self, env: Env, t: Tm) -> Val {
        self.close(Kind::Line, env, t)
    }

    /// A partial element: `t` is evaluated when it is applied.
    pub fn delay(&mut self, env: Env, t: Tm) -> Val {
        let thunk = self.close(Kind::Thunk, env, t);
        self.mk(Kind::Delay, 0, [thunk])
    }

    /// The value of a term, or a cell for it where that would cost more than the cell. A dimension, a
    /// cofibration or a proof is never a cell.
    #[inline(always)]
    pub fn later(&mut self, env: Env, t: Tm) -> Val {
        match self.terms.var(t) {
            Some(x) => self.fetch(env, x),
            None => self.later_slow(env, t),
        }
    }

    fn later_slow(&mut self, env: Env, t: Tm) -> Val {
        self.meter.probe();
        use Node::*;
        let light = self.terms.weight(t) <= LIGHT;
        let now = match self.terms.node(t) {
            Nat(n) => return Val::nat(n),
            Eq(..) | And(..) | Or(..) | Sym(_) if self.names_lines => {
                return self.cof_as_written(env, t);
            }
            App(f, _) => match self.terms.node(f) {
                Def(..) | Data(..) | Record(..) => light,
                Elim(..) => true,
                Var(x) => {
                    let f = self.get(env, x);
                    // a line of dimensions or of cofibrations is applied in the texts of the Kan rules alone
                    let waits = f.tag() == Tag::Cell && self.is_put_off(f);
                    light && (f.stuck() || waits)
                        || f.tag() == Tag::Lam && self.is_line_of_values(f)
                }
                _ => false,
            },
            Proj(r, _) => matches!(self.terms.node(r), Var(_) | Def(..)),
            The(_, x) | Both(x, _) => {
                self.meter.probe();
                return self.later(env, x);
            }
            Con(..) | Rec(..) | InS(_) | Sub(..) | Coe(_) => light,
            Let(..) | Big(_) | Str(_) | ExtApp(..) | OutS(_) | Sys(_) | FCoe(_) | TCoe(..)
            | Cap(..) | Box(..) | V(_) | VIn(_) | VProj(_) | Moved(..) | Prim(..) | HCom(..) => {
                false
            }
            _ => true,
        };
        if now {
            self.eval(env, t)
        } else {
            self.close(Kind::Thunk, env, t)
        }
    }
}
