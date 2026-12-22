// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures: a node with the values of its free variables, and the frames that they are entered into.

use crate::hash::Set;
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{self, DEEP, FUZZY, Levels, Node, Tm};
use crate::value::*;
use std::cell::Cell;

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
}

/// The bits of a word, counted from `at`; then those of the next words, or the numbers of a list, each less `by`.
#[derive(Clone)]
pub(crate) struct Free<'h> {
    bits: Bits,
    at: u32,
    words: Run<'h>,
    far: &'h [u32],
    by: u32,
}

impl Iterator for Free<'_> {
    type Item = u32;
    #[inline(always)]
    fn next(&mut self) -> Option<u32> {
        loop {
            if let Some(bit) = self.bits.next() {
                return Some(self.at.wrapping_add(bit));
            }
            let Some(word) = self.words.0.split_off_first() else {
                return Some(self.far.split_off_first()? - self.by);
            };
            (self.bits, self.at) = (Bits(word.get()), self.at.wrapping_add(64));
        }
    }
}

/// An argument up to this size is evaluated when it is met, if that unfolds and computes nothing.
pub(crate) const LIGHT: u8 = 24;

impl<'h> Machine<'h> {
    /// The free variables of `t`. `under`: but for the innermost.
    #[inline(always)]
    pub(crate) fn free(&mut self, t: Tm, under: bool) -> Free<'h> {
        let (mask, by) = (self.terms.mask(t), u32::from(under));
        let (bits, at, words) = (Bits((mask & (DEEP - 1)) >> by), 0, Run::EMPTY);
        if mask < DEEP && self.terms.flags(t) & FUZZY == 0 {
            return Free {
                bits,
                at,
                words,
                far: &[],
                by,
            };
        }
        match self.terms.far(t) {
            Some(far) => Free {
                bits,
                at,
                words,
                far,
                by,
            },
            None => {
                let all = self.marked(t);
                self.meter.tick(u64::from(self.terms.loose(t)) / 16);
                let (bits, at) = (Bits(all.get(0).0 & !u64::from(by)), by.wrapping_neg());
                Free {
                    bits,
                    at,
                    words: all.from(1),
                    far: &[],
                    by,
                }
            }
        }
    }

    /// How many of them are less than x.
    pub(crate) fn place(&mut self, t: Tm, x: u32) -> u32 {
        let below = |word: u64, x: u32| (word & !u64::MAX.unbounded_shl(x)).count_ones();
        let low = below(self.terms.mask(t) & (DEEP - 1), x);
        match self.terms.flags(t) & FUZZY {
            0 if x < 64 => low,
            0 => {
                low + self
                    .terms
                    .far(t)
                    .expect("listed")
                    .partition_point(|&y| y < x) as u32
            }
            _ => {
                self.meter.tick(u64::from(x) / 512);
                let words = self.marked(t).to(x as usize / 64 + 1).iter();
                (0..)
                    .zip(words)
                    .map(|(k, word)| below(word.0, x - 64 * k))
                    .sum()
            }
        }
    }

    /// Those of a `FUZZY` text, a bit each; made once a task. Its parts get theirs first, while that takes little room.
    #[cold]
    fn marked(&mut self, t: Tm) -> Run<'h> {
        let mut below = vec![(t, false)];
        while let Some((u, ready)) = below.pop() {
            self.tick();
            if self.terms.flags(u) & FUZZY == 0 || self.wide.contains_key(&u) {
                continue;
            }
            if self.marks > (1 << 20) + self.meter.spent() {
                return self.gathered(t);
            }
            if ready {
                self.gathered(u);
            } else {
                below.push((u, true));
                below.extend(self.terms.kids(u).map(|(c, _)| (c, false)));
            }
        }
        self.wide[&t]
    }

    /// By a walk down to the parts whose variables are known.
    fn gathered(&mut self, t: Tm) -> Run<'h> {
        self.meter.probe();
        let all = self.zeros(self.terms.loose(t).div_ceil(64) as usize);
        let add = |k: usize, bits: u64| all.0[k].set(all.0[k].get() | bits);
        let (mut work, mut seen) = (vec![(t, 0)], Set::default());
        while let Some((u, under)) = work.pop() {
            self.tick();
            if self.terms.loose(u) <= under || !seen.insert((u, under)) {
                continue;
            }
            if let Some(&part) = self.wide.get(&u) {
                let (part, by) = (part.from(under as usize / 64), under % 64);
                let word = |k: usize| part.0.get(k).map_or(0, Cell::get);
                let moved = |k| word(k) >> by | word(k + 1) << 1 << (63 - by);
                (0..part.len().min(all.len())).for_each(|k| add(k, moved(k)));
                self.meter.tick(part.len() as u64 / 8);
            } else if self.terms.flags(u) & FUZZY == 0 {
                let free = self.free(u, false).filter_map(|x| x.checked_sub(under));
                let count = free.map(|x| add(x as usize / 64, 1 << (x % 64))).count();
                self.meter.tick(count as u64 / 8);
            } else {
                work.extend(self.terms.kids(u).map(|(c, k)| (c, under + k)));
            }
        }
        self.marks += all.len() as u64;
        self.wide.insert(t, all);
        all
    }

    /// What of `lv` a text with these flags reads.
    #[inline(always)]
    pub fn trim(lv: Lenv, flags: u8) -> Lenv {
        let levels = if flags & term::LEVEL != 0
            && (!lv.levels().stand_for_themselves() || cfg!(antt_plain_way))
        {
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
        let (stack, mask) = (self.stack(), self.terms.mask(t));
        if mask < DEEP && flags & FUZZY == 0 {
            let few = mask >> u32::from(under);
            let (n, like) = (few.count_ones() as u16, kind.tag() as u64 | own);
            let header = Header::new(kind, usize::from(n) + 1, t.0);
            let values = Bits(few).map(|x| stack.get(env, x));
            if let Some(it) = self.make_after(header, like, lv, (n, values)) {
                return it;
            }
        }
        let free = self.free(t, under);
        free.clone().for_each(|x| _ = self.fetch(env, x));
        let values = free.map(|x| stack.get(env, x));
        self.make(kind, kind.tag(), t.0, own, [lv].into_iter().chain(values))
    }

    /// A frame in which the free variables of `t` have the values that `value` gives by place and index.
    #[inline(always)]
    pub(crate) fn lay(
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
        let (header, parts) = (self.header(clo), self.parts(clo));
        let (t, under) = (Tm(header.aux()), header.kind() == Kind::Line);
        assert!(header.kind().is_closure());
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
    fn raise(&mut self, env: Env, t: Tm) -> Env {
        self.lay(t, false, env.lv, |m, _, x| m.fetch(env, x))
    }

    /// A variable's value, which is made if it has not been.
    #[inline(always)]
    pub(crate) fn fetch(&mut self, env: Env, x: u32) -> Val {
        let v = self.get(env, x);
        if v.as_unmade().is_none() {
            v
        } else {
            self.make_now(env, x)
        }
    }

    #[inline(never)]
    fn make_now(&mut self, env: Env, x: u32) -> Val {
        let (cases, sort) = self.get(env, x).as_unmade().expect("not made");
        let made = self.mk_frame(Kind::Elim, sort, self.get(env, x + 1), [cases]);
        self.slot(env.top - 1 - x as usize).set(made.0);
        made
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
            The(_, x) => {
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
