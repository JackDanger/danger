// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms that compute once an equation tells the form of a part.

use super::equal::COMPUTED;
use super::facts::From;
use super::says::Says;
use super::terms::{Brought, Head, N};
use super::told::Count;
use super::trail::{Number, Once, Row, Stack, undone};
use super::{Search, Try};
use crate::omega::kit::K;
use antt_values::{Tag, Val};

/// The greatest numeral, told by an equation, at which a recursion runs at once.
const RUNS: i128 = 1_000;

/// How many terms a row of computations may bring at once, and how often that is doubled while other means wait.
const ROW: u32 = 64;
const DOUBLED: u64 = 2;
/// How many terms all rows together may bring at once, since a row may branch.
const WIDE: u64 = 2_000;
/// The steps that one turn of a recursion is taken to cost.
const A_TURN: i128 = 2;

/// The steps within which a term computes at once.
const QUICK: u64 = 10_000;

/// The terms that stand for parts, each with the position of the part.
type By = [Option<(u32, N)>; 2];

undone! {
    pub struct Computed {
        /// applications, each with a function at which it was computed
        applied: Once<(N, N)>,
        /// for a term that has computed to an application: the number of that, plus one
        came_to: Row<u32>,
        /// values whose proofs have been taken in as facts
        held: Once<N>,
        /// for a term: how many terms were brought by the row of computations that led to it, each on what the one before had brought;
        /// one step counts for a quarter of `ROW` at most
        after: Row<u32>,
        /// for a term: how many turns of recursions, at values that cases gave, have led to it
        pub(super) turns: Row<u8>,
        /// how often the length allowed to such a row has been doubled
        doubled: Number,
        /// how many terms computing had brought when the equations were last taken up
        pub(super) began: Number,
        /// terms whose turn has not come, and how many of them have been taken up again
        put_off: Stack<N>,
        taken_up: Number,
        /// recursions at long numerals, likewise
        long: Stack<(N, N)>,
        run: Number,
        /// and computations that were not quick
        slow: Stack<(N, By)>,
        resumed: Number,
    }
}

impl Search<'_, '_, '_> {
    pub(super) fn look_again(&mut self, n: N) {
        let may = matches!(
            self.head(n),
            Head::App | Head::Op(_) | Head::Suc | Head::Proj(_) | Head::Elim(_)
        );
        if may && !self.is(n, COMPUTED) {
            self.equal.may_compute.push(n);
        }
    }

    pub(super) fn compute(&mut self, n: N) -> Try {
        if self.is(n, COMPUTED) {
            return Ok(());
        }
        if self.may_wait() && self.waits_its_turn(n) {
            self.computed.put_off.push(n);
            return Ok(());
        }
        let first = self.form(self.kid(n, 0));
        match (self.head(n), first.map(|it| (it, self.head(it)))) {
            (Head::App, Some((it, _))) if self.node(it).val.tag() == Tag::Lam => {
                for f in self.class(self.kid(n, 0)) {
                    let lam = self.node(f).val.tag() == Tag::Lam;
                    if lam && self.computed.applied.insert((n, f)) {
                        self.computes_at(n, [Some((0, f)), None]);
                    }
                }
            }
            // (a function has computed to a call that is short of this argument)
            (Head::App, None)
                if let Some(f) = self.computed.came_to.get(self.kid(n, 0).0).checked_sub(1)
                    && self.computed.applied.insert((n, N(f))) =>
            {
                self.computes_at(n, [Some((0, N(f))), None])
            }
            (Head::Suc, Some((it, Head::Num(_)))) => self.once(n, [Some((0, it)), None]),
            (Head::Op(_), _) => self.operates(n),
            (Head::Proj(_), Some((it, Head::Rec(_))))
            | (Head::Elim(_), Some((it, Head::Con(_) | Head::Num(_) | Head::Suc | Head::Lit(_)))) =>
            {
                let long = (self.numeral(it)).is_some_and(|k| k.to_i128().is_none_or(|k| k > RUNS));
                if long && self.recurs(n) {
                    self.computed.long.push((n, it));
                    return Ok(());
                } else if self.is_leaned_on(n, 0) {
                    self.becomes(n, COMPUTED);
                    return self.computes_across(n, it);
                }
                self.once(n, [Some((0, it)), None]);
                return self.know_what_it_holds(it);
            }
            _ if self.lines.some_move.0 => return self.carry(n),
            _ => {}
        }
        Ok(())
    }

    pub(super) fn waits_its_turn(&self, n: N) -> bool {
        let (after, doubled) = (
            self.computed.after.get(n.0),
            self.computed.doubled.0.min(31),
        );
        let wide = (self.equal.computed.0 - self.computed.began.0) >> doubled >= WIDE;
        after >> doubled >= ROW || wide && after >= ROW / 4
    }

    /// Joins a call of a function with the call of each function that is known equal to it and written otherwise, which keys may fit.
    pub fn call_equal_functions(&mut self) -> bool {
        let mut more = false;
        for n in self.equal.seen.so_far() {
            self.toil(1);
            let f = (self.head(n) == Head::App).then(|| self.kid(n, 0));
            for g in f.map_or(Vec::new(), |f| self.class(f)).into_iter().skip(1) {
                let named = matches!(self.head(g), Head::App | Head::Const(..) | Head::Var(..));
                let own = self.kid(n, 0);
                let other = self.top(own) != self.top(g) || !self.congruent(own, g);
                if named && other && self.computed.applied.insert((n, g)) {
                    self.computes_at(n, [Some((0, g)), None]);
                    more = true;
                }
            }
        }
        more
    }

    /// Takes in the proofs that a value of a sum of statements, such as a decision, holds of its side.
    fn know_what_it_holds(&mut self, it: N) -> Try {
        let Head::Con(c) = self.head(it) else {
            return Ok(());
        };
        let written = |&n: &N| !matches!(self.head(n), Head::Var(..) | Head::Num(_) | Head::Con(_));
        if !(self.typed(c) && self.fields(it).iter().any(written) && self.computed.held.insert(it))
        {
            return Ok(());
        }
        let ty = self.type_of(it);
        let says = ty.some().map(|ty| self.stated(ty));
        let sides = says
            .filter(|&it| self.says(it) == Says::Sum)
            .map(|it| self.sides(it));
        let at = self.tc.m.con_ref(c).at as usize;
        let side = sides.and_then(|it| it[at].clone()).unwrap_or_default();
        for (&says, field) in side.iter().zip(self.fields(it).to_vec()) {
            if let Says::Eq(..) | Says::Le(..) | Says::Implies(..) = self.says(says) {
                let by = self.val(self.shown(field), self.ty(says));
                self.know(says, by, From::Case)?;
            }
        }
        Ok(())
    }

    fn once(&mut self, n: N, by: [Option<(u32, N)>; 2]) {
        self.becomes(n, COMPUTED);
        self.computes_at(n, by);
    }

    /// The value of the term with these terms in place of its parts.
    pub(super) fn with_parts(&mut self, n: N, by: &[(u32, N)]) -> Val {
        let mut parts = Vec::from_iter(self.kids(n).iter().map(|&it| self.shown(it)));
        (by.iter()).for_each(|&(k, it)| parts[k as usize] = self.shown(it));
        self.rebuilt(n, &parts)
    }

    /// Reads a value to which the terms `n` have led, at the longest of their chains of instances.
    pub(super) fn read_from(&mut self, n: &[N], v: Val, ty: Val) -> N {
        let chain = n.iter().map(|&it| self.node(it).chain).max().unwrap_or(0);
        let brought = Brought {
            chain,
            by_the_text: false,
            tall: 0,
        };
        let outer = std::mem::replace(&mut self.terms.brought, brought);
        let it = self.read(v, ty);
        self.terms.brought = outer;
        it
    }

    /// An element of `P x` is taken from one hypothesis or another, so where others may tell them apart, a long computation is not
    /// put off.
    pub fn may_be_put_off(&self) -> bool {
        !self.hurries[0]
    }

    /// Statements are read with no share of their own wherever two terms of the goal may differ.
    pub fn reads_at_length(&self) -> bool {
        self.hurries[2]
    }

    /// Nor does anything else wait where a value is chosen, which would else turn on a size.
    pub fn may_wait(&self) -> bool {
        !self.hurries[1]
    }

    fn computes_at(&mut self, n: N, by: By) {
        match self.head(n) {
            Head::Op(_) => self.computes_within(self.tc.room(), n, by),
            _ if !self.may_be_put_off() => self.computes_within(self.tc.room(), n, by),
            _ if self.terms.slow.contains(&n) => self.computed.slow.push((n, by)),
            _ => self.computes_within(QUICK, n, by),
        }
    }

    /// The goal may not need the result, so what takes long waits until nothing else is left, and is given up if it runs on then.
    fn computes_within(&mut self, steps: u64, n: N, by: By) {
        let (parts, brought) = (Vec::from_iter(by.into_iter().flatten()), self.terms.brought);
        let read = |s: &mut Self| {
            let (v, ty) = (s.with_parts(n, &parts), s.type_of(n));
            // (what computing brings has no chain of instances behind it)
            s.read_from(&[], v, ty)
        };
        let read = self.unless_deep(|s| s.at_a_look(steps, read));
        let Some(Some(to)) = read else {
            self.terms.brought = brought;
            if steps == QUICK {
                self.terms.slow.insert(n);
                return self.computed.slow.push((n, by));
            }
            self.met.a_break = true;
            return self.cut(if read.is_none() {
                Count::Nesting
            } else {
                Count::Steps
            });
        };
        let from = self.equal.seen.len();
        self.see(to);
        let brought = (self.equal.seen.len() - from) as u32;
        let after = self.computed.after.get(n.0) + brought.min(ROW / 4);
        self.equal.computed.0 += u64::from(brought);
        let turn = matches!(self.head(n), Head::Elim(_))
            && !self.node(parts[0].1).of_the_text
            && self.recurs(n);
        let turns = self.computed.turns.get(n.0).saturating_add(turn.into());
        for k in from..self.equal.seen.len() {
            self.computed.turns.set(self.equal.seen[k].0, turns);
            self.computed.after.set(self.equal.seen[k].0, after);
        }
        self.computes(n, by, to);
        if self.head(to) == Head::App {
            let calls =
                |&it: &N| self.kid(it, 0) == n && self.head(it) == Head::App && self.is_seen(it);
            let all = Vec::from_iter(self.users_of(n).filter(calls));
            self.computed.came_to.set(n.0, to.0 + 1);
            all.into_iter().for_each(|it| self.look_again(it));
        }
    }

    /// Takes up what was put off lest a computation that feeds itself starve the other means, and lets it go twice as far. `late`:
    /// nothing else is left, so slow computations are resumed too, and `grind_qf` runs a recursion at a long numeral if the steps can
    /// pay for it. Whether anything was taken up.
    pub fn compute_further(&mut self, late: bool) -> Try<bool> {
        let it = &mut self.computed;
        if it.taken_up.at() < it.put_off.len() && (late || it.doubled.0 < DOUBLED) {
            it.doubled.0 += 1;
            let from = std::mem::replace(&mut it.taken_up.0, it.put_off.len() as u64);
            (it.put_off[from as usize..].iter()).for_each(|&n| self.equal.may_compute.push(n));
            return Ok(true);
        }
        if late && let Some(&(n, by)) = it.slow.get(it.resumed.at()) {
            it.resumed.0 += 1;
            self.computes_within(
                QUICK + 1 + self.until.saturating_sub(self.steps()) / 2,
                n,
                by,
            );
            return Ok(true);
        }
        while late
            && self.ground
            && let Some(&(n, at)) = self.computed.long.get(self.computed.run.at())
        {
            self.computed.run.0 += 1;
            let left = self.until.saturating_sub(self.steps());
            let turns = (self.numeral(at)).and_then(|it| it.to_i128()?.checked_mul(A_TURN));
            if !self.is(n, COMPUTED) && turns.is_some_and(|it| it <= left.into()) {
                self.once(n, [Some((0, at)), None]);
                return Ok(true);
            } else if !self.is(n, COMPUTED) {
                self.cut(Count::Steps);
            }
        }
        Ok(false)
    }

    /// A native operation runs at literals. A product or a quotient is read anew at one numeral that it was not written with.
    fn operates(&mut self, n: N) {
        let known = |s: &Self, k: usize| {
            let it = s.form(*s.kids(n).get(k)?)?;
            matches!(s.head(it), Head::Num(_) | Head::Lit(_)).then_some((k as u32, it))
        };
        let (both, all) = ([known(self, 0), known(self, 1)], self.kids(n).len());
        let written = (both.iter().flatten()).any(|&(k, it)| self.kid(n, k as usize) == it);
        let runs = match (both, self.operation(n)) {
            _ if all <= 2 && both.iter().flatten().count() == all => self.can_pay_for(n, both),
            ([Some(_), None] | [None, Some(_)], Some(K::Mul)) => !written,
            ([None, Some(_)], Some(K::Div | K::Mod)) => !written,
            _ => false,
        };
        if runs {
            let [first, second] =
                both.map(|it| it.filter(|&(k, it)| self.kid(n, k as usize) != it));
            let by = match first.is_some() {
                true => [first, second],
                false => [second, None],
            };
            if by[0].is_some() {
                self.once(n, by);
            }
        }
    }

    /// A power or a left shift whose result is too long for the steps that are left is not begun.
    fn can_pay_for(&mut self, n: N, [a, b]: [Option<(u32, N)>; 2]) -> bool {
        let power = self.operation(n) == Some(K::Pow);
        let grows = self.may_be_long(n);
        let [a, b] = [a, b].map(|it| self.numeral(it?.1).cloned());
        !grows
            || a.zip(b)
                .is_none_or(|(a, b)| !self.costs_too_much(power, &a, &b))
    }

    pub fn one_type(&mut self, a: Val, b: Val) -> bool {
        a != Val::NONE
            && b != Val::NONE
            && (a == b || self.tc.m.conv_ty(self.cx.depth as usize, a, b))
    }

    /// Joins a term of a record type to the record of its fields, which come into sight. Whether that is new.
    pub fn show_fields(&mut self, n: N) -> bool {
        let ty = self.type_head(n);
        let shown = self.form(n).is_some() || self.has_a_private_field(ty);
        let Some((.., labels)) = ty
            .some()
            .filter(|_| !shown)
            .and_then(|ty| self.tc.m.record_fields(ty))
        else {
            return false;
        };
        let v = self.shown(n);
        let m = &mut *self.tc.m;
        let fields = Vec::from_iter(m.terms.labels(labels).iter().map(|&it| m.proj(v, it)));
        let (whole, own) = (m.record_value(labels, &fields), self.type_of(n));
        // (`read` would take the record for the term itself)
        let parts = fields.into_iter().chain([own]);
        let parts = Vec::from_iter(parts.map(|it| self.read_from(&[n], it, Val::NONE)));
        let whole = self.node_of(Head::Rec(labels), &parts, [whole; 2], own);
        self.see(whole);
        let path = self.converts(n, whole);
        self.join(path);
        true
    }
}
