// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The machine that runs lowered code (code.rs) to a head form.
//!
//! What waits for a result is a record on the stack; each names the one before, down to the run's first. Below
//! `floor` lie the records, the frames to which they return and the keys that they may remember, and none of it is
//! written but a record by its result, and a key by equal values. The stack has room for twice `MOST_SLOTS` words past the last record, and a
//! frame with the operands of a call takes less. `sp` is set above all that is live before other code is called.

use crate::code::*;
use crate::eval::{Args, Mode};
use crate::globals::{ConId, DefId};
use crate::machine::Machine;
use crate::native::{self, COMPARE, MOD, short_answer};
use crate::raw::Window;
use crate::term::{self, Labels, Name, Tm};
use crate::value::*;
use std::cmp::Ordering::{Equal, Greater, Less};

/// The work from which on a task is warm: it lowers texts sooner (code.rs `hot`).
const WARM: u64 = 1 << 14;
/// The work from which a call's head form is remembered, and from which it is kept until the item ends.
const WORTH: [u64; 2] = [32, 2048];
/// Every 32 calls remembered in vain double the first, up to the second.
const IN_VAIN: u64 = 6 * 32;
/// In an entry, above that count: such a call has been kept, or remembered.
const KEPT: u64 = 1 << 8;
const REMEMBERED: u64 = 2 * KEPT;
/// How many calls, each in the last place of the one before, may be remembered.
const AT_ONCE: u64 = 8;

// A record is four words: [place of code and frame to go on at, tag; `floor` and `wp` before it; the work left, `once`
// before it, the length of a key that lies just above; the entry that remembers that key or 0, or a cell].
const RETURN: u64 = 0;
const MEMO: u64 = 1;
const UPDATE: u64 = 2;
const BASE: u64 = 3;
const RECORD: usize = 4;

/// The last record, where a call in the last place may lay its frame, and how many such calls in a row have records.
#[derive(Clone, Copy, Default)]
pub struct Regs {
    wp: usize,
    floor: usize,
    once: u64,
}

/// The places of the fixed code.
const LOOK: usize = 1;
const GIVEN: usize = 2;
const APPLIED: usize = 3;
const CHOSEN: usize = 4;

/// Where to go on, and in which frame.
type Out<'h> = (usize, &'h Window);

/// An instruction's place and first word.
#[derive(Clone, Copy)]
struct At(usize, u64);

impl At {
    #[inline(always)]
    fn on(self, k: u16) -> usize {
        self.0.wrapping_add(k.into())
    }

    #[inline(always)]
    fn to(self) -> u16 {
        (self.1 >> 16) as u16
    }

    #[inline(always)]
    fn last(self) -> bool {
        self.1 & 256 != 0
    }

    /// An operand, or how many follow.
    #[inline(always)]
    fn a(self) -> u32 {
        (self.1 >> 32) as u32
    }
}

/// The k-th of the operands, which stand two a word.
#[inline(always)]
fn half(xs: &Window, k: u16) -> u32 {
    (xs[usize::from(k / 2)].get() >> (k % 2 * 32)) as u32
}

#[inline(always)]
fn code_of(target: u64) -> usize {
    (target >> 32) as usize
}

fn built(v: Val) -> bool {
    v.tag() <= Tag::Con
}

impl<'h> Machine<'h> {
    /// Has the task done this part of that work?
    #[inline(always)]
    pub(crate) fn warm(&self, part: u64) -> bool {
        !cfg!(antt_plain_way) && (cfg!(antt_lower_at_once) || self.meter.spent() >= WARM / part)
    }

    /// Of the records that one result ends, the first few and the last; of a nest of calls that end one after the
    /// other, some and the outermost.
    fn keep_some(&mut self, record: usize, v: Val, cost: u64) {
        let (now, (at, last, kept)) = (self.meter.spent(), self.last_kept);
        let below = self.slot(self.slot(record + 1).get() as u32 as usize).get();
        let keep = match now - at {
            _ if cost < WORTH[1] => false,
            0 => kept < 3 * AT_ONCE || matches!(below & 3, RETURN | BASE),
            since => since >= WORTH[1] / 2 || cost >= 2 * last,
        };
        if keep {
            self.last_kept = (now, cost, if now == at { kept + 1 } else { 0 });
            self.keep(v, cost);
        } else if cost >= WORTH[1] {
            self.outermost = Some((v, cost));
        }
    }

    #[inline(never)]
    fn remember(&mut self, record: usize, entry: usize, cost: u64, v: Val) {
        let (state, head) = (
            self.text.at(entry),
            Header(self.text.at(entry + 1).get() & !SYM),
        );
        let len = (self.slot(record + 2).get() & 0xfff) as usize;
        let (from, flags) = (record + RECORD, self.text.at(entry + 1).get() & SYM);
        // (a result that is one word holds no cell)
        let key = match v.tag() {
            Tag::Nat | Tag::Con0 => self.key(from, len).iter(),
            _ => self.between(from, from + len).iter(),
        };
        let key = self.make(head.kind(), head.kind().tag(), head.aux(), flags, key);
        self.set_cell(key, v);
        let unmet = (state.get() % KEPT + 1).min(IN_VAIN);
        state.set(state.get() & KEPT | REMEMBERED | unmet);
        if cost >= WORTH[1] {
            self.keep_some(record, key, cost);
            state.set(state.get() | KEPT);
        }
    }

    /// The key that lies there. A cell that has come to data gives way to it, so that keys meet; before the call the
    /// frame has the data too, so the result is made of what the key holds.
    fn key(&mut self, from: usize, len: usize) -> Run<'h> {
        let key = self.between(from, from + len);
        for (k, v) in key.iter().enumerate().filter(|it| it.1.waits()) {
            let data = self.at_hand(v).filter(|&v| built(v));
            self.slot(from + k).set(data.unwrap_or(v).0);
        }
        key
    }

    /// What the call with this key came to, if that is known.
    #[inline(never)]
    fn came_to(&mut self, entry: usize, from: usize, len: usize) -> Val {
        let (state, head) = (self.text.at(entry), self.text.at(entry + 1).get() & !SYM);
        let (head, key) = (Header(head), self.key(from, len));
        let known = self.result_of(head.kind(), head.aux(), key);
        let Some(known) = self.at_hand(known).filter(|&v| v != Val::NONE) else {
            return Val::NONE;
        };
        state.set(state.get() & (KEPT | REMEMBERED));
        known
    }

    /// A step of a recursion is remembered with its arguments; else the function is found once.
    pub(crate) fn recurs_at(&mut self, on: Val) -> bool {
        let con = if built(on) { self.as_con(on) } else { None };
        con.is_some_and(|(c, fields)| self.con_row(c).takes as usize > fields.len())
    }

    /// The constructor's place among those that `cons` names, or their number; and the object with its fields, or the field of `suc`.
    #[inline(always)]
    fn select(&mut self, cons: u64, v: Val) -> (usize, Val) {
        let v = if matches!(v.tag(), Tag::Lit | Tag::Imm) {
            self.peeled(v)
        } else {
            v
        };
        let (c, held) = match v.tag() {
            Tag::Con0 => (v.payload() as u32, v),
            Tag::Con if self.aux(v) == self.zero.0 + 1 => (self.zero.0 + 1, self.part(v, 0)),
            Tag::Con => (self.aux(v), v),
            Tag::Nat => (self.zero.0 + u32::from(v.0 != 1), Val(v.0.wrapping_sub(2))),
            _ => (u32::MAX, v),
        };
        (
            c.wrapping_sub(cons as u32).min((cons >> 32) as u32) as usize,
            held,
        )
    }

    #[inline(always)]
    fn lay_parts(&mut self, v: Val, to: usize) -> usize {
        let len = self.header(v).len();
        self.frame_room(to + len);
        (0..len).for_each(|k| self.slot(to + k).set(self.part(v, k).0));
        len
    }

    #[inline(always)]
    fn record(&mut self, at: usize, first: u64, len: usize, last: u64) {
        let record = self.memory().from(at);
        record[0].set(first);
        record[1].set((self.r.floor as u64) << 32 | self.r.wp as u64);
        record[2].set(self.meter.left() << 16 | self.r.once << 12 | len as u64);
        record[3].set(last);
        self.r.wp = at;
        self.frame_room(at);
    }

    /// The cell is to keep the result.
    #[inline(always)]
    fn update(&mut self, v: Val) {
        self.record(self.r.floor, UPDATE, 0, v.0);
        self.r.floor = self.r.floor.wrapping_add(RECORD);
    }

    /// The result goes to place `at`, and the code goes on in the frame.
    #[inline(always)]
    fn ret(&mut self, pc: usize, fp: usize, at: usize, key: (usize, usize)) {
        let first = (pc as u64) << 32 | (fp as u64) << 2 | RETURN;
        self.record(at, first, key.1, key.0 as u64);
        (self.r.floor, self.r.once) = (at.wrapping_add(RECORD), 0);
    }

    /// A target, lowered now if need be. `live`: the first free place.
    #[inline(always)]
    fn target(&mut self, at: usize, k: usize, live: usize) -> u64 {
        if self.text.at(at).get() >> 32 == 0 {
            self.sp = live;
            self.lower(at, k as u32);
        }
        self.text.at(at).get()
    }

    /// Word k of the fixed code, on this value at the floor.
    #[inline(always)]
    fn fixed(&self, k: usize, v: u64) -> Out<'h> {
        let floor = self.memory().from(self.r.floor);
        floor[0].set(v);
        (k, floor)
    }

    /// The same when x has its head form, with so many places kept from the floor on.
    #[inline(always)]
    fn once_known(&mut self, x: Val, k: usize, v: u64, kept: usize) -> Out<'h> {
        let (pc, floor) = (self.fixed(k, v).0, self.r.floor);
        self.ret(pc, floor, floor.wrapping_add(kept), (0, 0));
        self.fixed(LOOK, x.0)
    }

    /// What the call came to, if its entry (0: none) says to look and it is known.
    #[inline(always)]
    fn recalled(&mut self, entry: usize, above: usize, len: usize) -> Val {
        let state = if entry == 0 {
            0
        } else {
            self.text.at(entry).get()
        };
        let dear = state % KEPT == IN_VAIN;
        if state & if dear { KEPT } else { KEPT | REMEMBERED } == 0 {
            if !dear {
                return Val::NONE;
            }
            // (one in 64 is looked for all the same: a find begins the count again)
            let passed = state.wrapping_add(1 << 58);
            self.text.at(entry).set(passed);
            if passed >> 58 != 0 {
                return Val::NONE;
            }
        }
        self.came_to(entry, above, len)
    }

    /// A call in the last place, which lies past the room of a record at the floor, is run unless its result is known.
    #[inline(always)]
    fn begun(&mut self, entry: usize, target: u64, len: usize) -> Out<'h> {
        let above = self.r.floor.wrapping_add(RECORD);
        let entry = if target & 1 == 1 { entry } else { 0 };
        let known = self.recalled(entry, above, len);
        if known != Val::NONE {
            return self.fixed(GIVEN, known.0);
        }
        if entry != 0 && self.r.once < AT_ONCE {
            self.record(self.r.floor, MEMO, len, entry as u64);
            (self.r.floor, self.r.once) = (above.wrapping_add(len), self.r.once + 1);
        }
        (code_of(target), self.memory().from(above))
    }

    /// The head form of a value that waits.
    pub(crate) fn execute(&mut self, v: Val) -> Val {
        self.meter.probe();
        let (mark, outer) = (self.sp, self.r);
        (self.r.wp, self.r.floor, self.r.once) = (mark, mark + RECORD, 0);
        self.slot(mark).set(BASE);
        self.raise_sp(mark + RECORD);
        let head = self.steps(self.fixed(LOOK, v.0));
        (self.sp, self.r) = (mark, outer);
        head
    }

    /// A value that waits, and whose cell is empty.
    #[inline(always)]
    fn look(&mut self, v: Val) -> Out<'h> {
        let (header, part) = (self.header(v), |k| self.part(v, k));
        let (on, lv, second) = (part(0), Lenv::of(part(0)), part(1));
        self.sp = self.r.floor;
        let entry = match header.kind() {
            _ if cfg!(antt_plain_way) => 0,
            Kind::Thunk => self.hot(Entry::Thunk, header.aux(), lv, 0),
            Kind::Call => {
                let (d, args) = (DefId(header.aux()), self.parts(v).from(1));
                let row = self.def_row(d);
                match args.len().cmp(&row.needs()) {
                    Equal if row.op == 0 && row.takes > 0 => self.hot(Entry::Body, d.0, lv, 0),
                    // what the body makes of the arguments that it binds is shared
                    Greater if self.unfolds(row, lv.held()) => {
                        self.open_body(row, lv.held());
                        let f = self.call(d, lv, args.to(row.needs()));
                        self.update(v);
                        let len = self.lay_parts(v, self.r.floor + RECORD) - row.needs();
                        let all = &self.memory().all()[self.r.floor + RECORD..];
                        (1..len).for_each(|k| all[k].set(all[k + row.needs()].get()));
                        all[0].set(f.0);
                        return self.fixed(APPLIED, Val::nat(len as u64).0);
                    }
                    _ => 0,
                }
            }
            kind @ (Kind::App | Kind::Put) if kind == Kind::App || header.aux() == 0 => {
                self.update(v);
                let len = self.lay_parts(v, self.r.floor + RECORD);
                return self.fixed(APPLIED, Val::nat(len as u64).0);
            }
            Kind::Elim if self.kind(second) == Kind::Cases => match self.at_hand(on) {
                None => return self.once_known(on, LOOK, v.0, 1),
                Some(on) if built(on) => {
                    self.update(v);
                    self.slot(self.r.floor + RECORD).set(second.0);
                    self.slot(self.r.floor + RECORD + 1).set(on.0);
                    return self.fixed(CHOSEN, Val::nat(2).0);
                }
                _ => 0,
            },
            // what eval.rs would force first
            kind => {
                let first = match kind {
                    Kind::Op => (self.parts(v).from(1).iter())
                        .find(|&x| !self.at_hand(x).is_some_and(Self::is_literal)),
                    _ => (kind == Kind::Put || v.tag() == Tag::Flex).then_some(on),
                };
                match first.filter(|&x| self.at_hand(x).is_none()) {
                    Some(x) => return self.once_known(x, LOOK, v.0, 1),
                    None => 0,
                }
            }
        };
        if entry == 0 {
            return self.stepped_on(v);
        }
        self.update(v);
        self.slot(self.r.floor).set(v.0);
        let n = match header.kind() {
            Kind::Thunk => 1,
            _ => self.lay_parts(v, self.r.floor),
        };
        let target = self.target(entry + 3, 0, self.r.floor + n);
        (code_of(target), self.memory().from(self.r.floor))
    }

    /// By eval.rs.
    #[inline(never)]
    fn stepped_on(&mut self, v: Val) -> Out<'h> {
        self.meter.probe();
        // a thunk keeps the folded form, unless that is another thunk
        let thunk = matches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put);
        if !thunk {
            self.update(v);
        }
        self.sp = self.r.floor;
        let step = self.compute(v, Mode::Eager);
        let came = self.finish(step, Mode::Eager);
        match came.tag() {
            _ if !thunk => {}
            Tag::Cell => self.update(v),
            _ => self.set_cell(v, came),
        }
        self.fixed(LOOK, came.0)
    }

    /// Cases, a constructor's value and further arguments lie past the room of a record at the floor.
    #[inline(never)]
    fn chosen(&mut self, len: usize) -> Out<'h> {
        let above = self.r.floor + RECORD;
        let (cases, on) = (Val(self.slot(above).get()), Val(self.slot(above + 1).get()));
        self.sp = above + len;
        let lv = Lenv::of(self.part(cases, 0));
        let entry = self.hot(Entry::Cases, self.aux(cases), lv, len - 2);
        if entry == 0 {
            return self.by_rule(cases, Some(on), above + 2);
        }
        let cons = self.text.at(entry + 2).get();
        let (k, held) = self.select(cons, on);
        assert!((k as u64) < cons >> 32);
        let target = self.target(entry + 3 + k, k, above + len);
        self.slot(above + len).set(held.0);
        self.begun(entry, target, len)
    }

    /// Cases at a value, or a function, at the arguments from this place on: by eval.rs.
    #[inline(never)]
    fn by_rule(&mut self, f: Val, on: Option<Val>, from: usize) -> Out<'h> {
        let args = Args::Values(self.between(from, self.sp));
        let step = match on {
            Some(on) => self.elim_on(0, f, Run::EMPTY, on, args, Mode::Eager),
            None => self.apply_now(f, args, Mode::Eager),
        };
        let came = self.finish(step, Mode::Eager);
        self.fixed(LOOK, came.0)
    }

    /// The same of a function and its arguments.
    #[inline(never)]
    fn applied(&mut self, len: usize) -> Out<'h> {
        let above = self.r.floor.wrapping_add(RECORD);
        let (frame, again) = (self.memory().from(above), (len as u64) << 1 | 1);
        let f = self.furthest(Val(frame[0].get()));
        frame[0].set(f.0);
        self.sp = above.wrapping_add(len);
        let (header, lv) = (self.header(f), Lenv::of(self.part(f, 0)));
        if header.kind() == Kind::Clo
            && let entry @ 1.. = self.hot(Entry::Closure, header.aux(), lv, len - 1)
        {
            let first = self.text.at(entry + 2).get() as u16;
            let x = Val(frame[usize::from(first)].get());
            let Some(known) = self.at_hand(x) else {
                return self.once_known(x, APPLIED, again, RECORD + len);
            };
            frame[usize::from(first)].set(known.0);
            let target = self.target(entry + 3, 0, above + len);
            return self.begun(entry, target, len);
        }
        self.applied_other(f, len)
    }

    #[inline(never)]
    fn applied_other(&mut self, f: Val, len: usize) -> Out<'h> {
        let above = self.r.floor + RECORD;
        let all = &self.memory().all()[above..];
        let (header, lv) = (self.header(f), Lenv::of(self.part(f, 0)));
        self.frame_room(above + len);
        self.sp = above + len;
        // the places from `from` on, moved to begin at `to`
        let shift = |from: usize, to: usize| {
            let one = |k: usize| all[k + to - from].set(all[k].get());
            match from < to {
                true => (from..len).rev().for_each(one),
                false => (from..len).for_each(one),
            }
            len + to - from
        };
        // cases, what they look at, and the place of the first argument after that
        let cases = match header.kind() {
            Kind::Cases => (self.terms.cases(Tm(header.aux())))
                .filter(|it| len >= it.1 + 2)
                .map(|it| (f, Val(all[1 + it.1].get()), 2 + it.1)),
            Kind::Elim if f.waits() && self.kind(self.part(f, 1)) == Kind::Cases => {
                Some((self.part(f, 1), self.part(f, 0), 1))
            }
            _ => None,
        };
        let takes = match header.kind() {
            Kind::Call => Some(self.def_row(DefId(header.aux()))),
            _ => None,
        };
        let first = match cases.map(|it| (it, self.at_hand(it.1))) {
            Some(((cases, _, from), Some(on))) if built(on) && (from > 1 || self.recurs_at(on)) => {
                let len = shift(from, 2);
                all[0].set(cases.0);
                all[1].set(on.0);
                return self.chosen(len);
            }
            Some(((_, on, _), None)) => on,
            _ if header.kind() == Kind::ElimPart
                && let wants = self
                    .arity_of(Kind::ElimPart, header.aux(), self.part(f, 1))
                    .0
                && let k = wants + 2 - header.len()
                && k < len
                && self.at_hand(Val(all[k].get())).is_none() =>
            {
                Val(all[k].get())
            }
            _ if let Some(row) = takes
                && row.op == 0
                && header.len() + len - 2 == row.takes.into()
                && let entry @ 1.. = self.hot(Entry::Body, header.aux(), lv, 0) =>
            {
                let len = shift(1, header.len());
                self.lay_parts(f, above);
                let target = self.target(entry + 3, 0, above + len);
                return self.begun(entry, target, len);
            }
            _ if f.waits() && takes.is_none_or(|row| header.len() > row.needs()) => f,
            _ => return self.by_rule(f, None, above + 1),
        };
        self.once_known(first, APPLIED, Val::nat(len as u64).0, RECORD + len)
    }

    /// The result of the last record has cost much.
    #[inline(never)]
    fn worth_it(&mut self, of_cell: bool, last: u64, v: Val, cost: u64) {
        if !of_cell {
            return self.remember(self.r.wp, last as usize, cost, v);
        }
        self.set_cell(Val(last), v);
        self.keep_some(self.r.wp, Val(last), cost);
    }

    #[inline(always)]
    fn operand(&self, fp: &'h Window, x: u32) -> Val {
        let slot = fp[usize::from((x >> 2) as u16 % MOST_SLOTS as u16)].get();
        if x & 3 == 1 {
            Val(slot)
        } else if x & 1 != 0 {
            self.part(Val(slot), (x / (4 * MOST_SLOTS)) as usize)
        } else {
            Val(self.text.at((x >> 2) as usize).get())
        }
    }

    /// The operands from word `at` on go to the places from so far past `to` on; the first of these.
    #[inline(always)]
    fn lay_out(&self, pc: At, fp: &'h Window, at: u16, past: usize) -> usize {
        let first = self
            .memory()
            .place(fp)
            .wrapping_add(usize::from(pc.to()) + past);
        let (xs, to) = (self.text.from(pc.on(at)), self.memory().from(first));
        (0..pc.a() as u16).for_each(|k| to[usize::from(k)].set(self.operand(fp, half(xs, k)).0));
        first
    }

    /// So many words go from there past the room of a record at the floor.
    #[inline(always)]
    fn down(&self, from: usize, n: u16) {
        let (mem, to) = (self.memory(), self.r.floor.wrapping_add(RECORD));
        let on = |at: usize, k: u16| mem.at(at.wrapping_add(k.into()));
        (0..n).for_each(|k| on(to, k).set(on(from, k).get()));
    }

    /// A call whose operands begin at word `at`.
    #[inline(always)]
    fn called(&mut self, (pc, at): (At, u16), fp: &'h Window, target: u64) -> Out<'h> {
        let (mem, n, above) = (
            self.memory(),
            pc.a() as u16,
            self.lay_out(pc, fp, at, RECORD),
        );
        let (entry, next) = (
            (self.w(pc, 1) >> 32) as usize,
            pc.on(n.div_ceil(2).wrapping_add(at)),
        );
        if pc.last() {
            self.down(above, n);
            return self.begun(entry, target, n.into());
        }
        let entry = if target & 1 == 1 { entry } else { 0 };
        let known = self.recalled(entry, above, n.into());
        if known != Val::NONE {
            fp[usize::from(pc.to())].set(known.0);
            return (next, fp);
        }
        self.ret(
            next,
            mem.place(fp),
            above.wrapping_sub(RECORD),
            (entry, n.into()),
        );
        if entry != 0 {
            (self.r.floor, self.r.once) = (above.wrapping_add(n.into()), 1);
        }
        (code_of(target), mem.from(above))
    }

    /// An instruction that leaves the frame where it is.
    #[inline(never)]
    fn seldom(&mut self, pc: At, fp: &'h Window) -> usize {
        let text = self.text;
        let (mem, w, n) = (self.memory(), |k| text.at(pc.on(k)).get(), pc.a() as usize);
        let (at, to) = (pc.0, mem.place(fp) + usize::from(pc.to()));
        let x = |m: &Self, x: u64| m.operand(fp, x as u32);
        let part = |m: &Self, k: usize| x(m, m.text.at(at + 3 + k / 2).get() >> (k % 2 * 32));
        let go = |m: &mut Self, word: usize, k: usize| {
            let target = m.target(at + word, k, m.sp);
            code_of(target)
        };
        let literal = |v: Val| matches!(v.tag(), Tag::Nat | Tag::Lit);
        let counted = matches!(w(0) & 255, MAKE | FOLD | UNROLL | TREE | JUMP);
        let first = if counted {
            Val::NONE
        } else {
            x(self, n as u64)
        };
        let pairs = n.div_ceil(2);
        self.sp = to;
        let (made, size) = match w(0) & 255 {
            CASE => {
                let (k, held) = self.select(w(1), first);
                self.push(held);
                return go(self, 2 + k, k);
            }
            ENDS if self.ends(first) => return pc.on(2),
            RECURS if self.ends(first) && self.recurs_at(first) => {
                let (t, further) = (Tm(w(3) as u32), (w(3) >> 32 & 0xffff) as usize);
                if w(3) >> 56 == 0 && self.strict_in_cases(t, Lenv::of(Val(w(4))), further).1 {
                    self.text.at(at + 3).set(w(3) + (1 << 48));
                    return go(self, 1, 0);
                }
                let known = go(self, 2, 0);
                self.text.at(at + 1).set(w(2));
                self.text.at(at).set(JUMP);
                return known;
            }
            NUMERAL | ENDS | RECURS | JUMP => return go(self, 1, 0),
            HELD => {
                let sure = self.ends(first) && self.recurs_at(first);
                let strict = if sure {
                    self.forced_by_held(x(self, w(1)), (w(1) >> 32) as usize)
                } else {
                    0
                };
                let k = strict.trailing_zeros().min(8) as usize;
                return go(self, 2 + k, k);
            }
            ORDER if literal(first) && literal(x(self, w(1))) => {
                let (d, lv) = (DefId(w(3) as u32), Lenv::of(Val(w(4))));
                let answer = self.at_literals(COMPARE, d, lv, first, x(self, w(1)));
                let k = answer.payload() - self.def_row(d).answer(Less).payload();
                return go(self, 5 + k, k);
            }
            ORDER => return go(self, 2, 0),
            i @ NATIVE.. => {
                let (op, d, lv) = ((i - NATIVE) as u8, DefId(w(3) as u32), Lenv::of(Val(w(4))));
                let second = x(self, w(1));
                let answer = match w(1) >> 32 & 255 {
                    SOON => return pc.on(2),
                    _ if !literal(second) || !literal(first) && first.tag() != Tag::Call => {
                        return go(self, 2, 0);
                    }
                    QUOTIENT => self.quotient(op, d, lv, first, second),
                    _ if op == MOD => self.digits(op, d, lv, first, second),
                    _ => self.at_literals(op, d, lv, first, second),
                };
                (answer, 4)
            }
            MAKE => {
                let (it, own) = (Header(w(1)), Val(w(2)));
                let parts = Vec::from_iter((0..n).map(|k| part(self, k)));
                let v = self.make(it.kind(), own.tag(), it.aux(), own.flags(), parts);
                (v, 2 + pairs)
            }
            SUC => {
                self.push(first);
                (self.con(ConId(w(1) as u32), self.pushed(to)), 1)
            }
            FOLD => {
                self.sp = self.lay_out(pc, fp, 3, 0) + n;
                let (d, lv) = (DefId(w(1) as u32), Lenv::of(Val(w(2))));
                (self.call(d, lv, self.pushed(to)), 2 + pairs)
            }
            i @ (PROJ | PICK) => match self.at_hand(first) {
                Some(r) if r.tag() == Tag::Rec => {
                    let all = self.terms.labels(Labels(self.aux(r)));
                    let k = all.iter().position(|l| l.0 == w(1) as u32);
                    let k = k.expect("a field");
                    self.meter.tick(k as u64 / 64);
                    self.text
                        .at(at + 2)
                        .set(u64::from(self.aux(r)) << 32 | k as u64);
                    (self.part(r, k), 2)
                }
                _ if i == PROJ => (self.mk_frame(Kind::Proj, w(1) as u32, first, []), 2),
                _ => (self.proj(first, Name(w(1) as u32)), 2),
            },
            UNROLL => {
                self.sp = self.lay_out(pc, fp, 2, 0) + n;
                let due = self.recurs_at(x(self, w(1) >> 32));
                (self.try_unroll(w(1) as u32, to, due), 1 + pairs)
            }
            HYP_OF => {
                let row = self.con_row(ConId(self.aux(first)));
                let info = &self.g.data(row.data).info().cons[row.at as usize];
                let (cases, k) = (x(self, w(1)), (w(1) >> 32) as usize);
                let v = self.hypothesis(cases, row.data, info, self.parts(first), k);
                (v, 1)
            }
            _ => {
                let (t, how, lv) = (Tm(w(1) as u32), w(1) >> 32, Val(w(2)));
                let plain = |m: &Self, f: Val| f.tag() == Tag::Lam && !m.is_line_of_values(f);
                let v = if how > LATER && plain(self, part(self, (how - LATER - 1) as usize)) {
                    let reads = self.terms.flags(t) & term::SYM != 0;
                    let parts = Vec::from_iter((0..n).map(|k| part(self, k)));
                    let parts = [lv].into_iter().chain(parts);
                    self.make(
                        Kind::Thunk,
                        Tag::Cell,
                        t.0,
                        if reads { SYM } else { 0 },
                        parts,
                    )
                } else {
                    let env = self.lay(t, false, Lenv::of(lv), |m, k, _| part(m, k));
                    match how {
                        EVAL => self.eval(env, t),
                        _ => self.later(env, t),
                    }
                };
                (v, 2 + pairs)
            }
        };
        mem.at(to).set(made.0);
        at + 1 + size
    }
}

/// The instructions. Each gives where to go on.
impl<'h> Machine<'h> {
    /// Until place 0.
    fn steps(&mut self, (mut at, mut fp): Out<'h>) -> Val {
        let text = self.text;
        loop {
            let pc = At(at, text.at(at).get());
            self.tick();
            macro_rules! natives { ($($op:ident)*) => { match pc.1 & 255 {
                0 => {
                    assert!(at == 0);
                    return Val(fp[0].get());
                }
                APPLY => self.applied((fp[0].get() >> 1) as usize),
                CHOOSE => self.chosen((fp[0].get() >> 1) as usize),
                GIVE => self.give(self.operand(fp, pc.a())),
                FORCE => self.force_operand(pc, fp),
                CALL => self.call_body(pc, fp),
                RECUR => self.recur(pc, fp),
                ENTER => self.enter_function(pc, fp),
                CASE => self.case(pc, fp),
                NUMERAL | ENDS => self.numeral(pc, fp),
                JUMP => self.jump(pc, fp),
                ORDER => self.compare(pc, fp),
                MAKE => self.object(pc, fp),
                HYP => self.hyp(pc, fp),
                PROJ | PICK => self.field(pc, fp),
                $(i if i == NATIVE + native::$op as u64 => self.native(native::$op, pc, fp),)*
                _ => self.other(pc, fp),
            } } }
            (at, fp) = natives!(ADD MUL SUB DIV MOD POW MIN MAX AND OR XOR SHL SHR);
        }
    }

    /// Word k of the instruction.
    #[inline(always)]
    fn w(&self, pc: At, k: u16) -> u64 {
        self.text.from(pc.0)[usize::from(k)].get()
    }

    #[inline(always)]
    fn put(&mut self, v: Val, pc: At, size: u16, fp: &'h Window) -> Out<'h> {
        fp[usize::from(pc.to())].set(v.0);
        (pc.on(size), fp)
    }

    #[inline(never)]
    fn other(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let next = self.seldom(pc, fp);
        (next, fp)
    }

    #[inline(always)]
    fn give(&mut self, v: Val) -> Out<'h> {
        let mem = self.memory();
        loop {
            let record = mem.from(self.r.wp);
            let [first, below, began, last] = [0, 1, 2, 3].map(|k| record[k].get());
            let cost = (began >> 16).wrapping_sub(self.meter.left()) % (1 << 48);
            let worth = || cost >> (self.text.at(last as usize).get() % KEPT / 32) >= WORTH[0];
            if first == UPDATE && cost < WORTH[1] {
                self.set_cell(Val(last), v);
            } else if first == BASE {
                record[0].set(v.0);
                return (0, record);
            } else if first == UPDATE || last != 0 && worth() {
                self.worth_it(first == UPDATE, last, v, cost);
            }
            self.r.wp = below as u32 as usize;
            if first & 3 == RETURN {
                record[0].set(v.0);
                (self.r.floor, self.r.once) = ((below >> 32) as usize, began >> 12 & 15);
                let fp = mem.from(first as u32 as usize >> 2);
                return (code_of(first), fp);
            }
        }
    }

    #[inline(always)]
    fn force_operand(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let v = self.furthest(self.operand(fp, pc.a()));
        if v.waits() {
            return self.compute_here(pc, fp, v);
        }
        if pc.last() {
            return self.give(v);
        }
        self.put(v, pc, 1, fp)
    }

    #[inline(never)]
    fn compute_here(&mut self, pc: At, fp: &'h Window, v: Val) -> Out<'h> {
        if !pc.last() {
            let at = self.memory().place(fp);
            self.ret(pc.on(1), at, at.wrapping_add(pc.to().into()), (0, 0));
        }
        self.look(v)
    }

    #[inline(never)]
    fn call_body(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let live = self.memory().place(fp).wrapping_add(pc.to().into());
        let target = self.target(self.w(pc, 1) as u32 as usize + 3, 0, live);
        self.called((pc, 2), fp, target)
    }

    #[inline(never)]
    fn recur(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let (mem, entry) = (self.memory(), self.w(pc, 1) as u32 as usize);
        let (cons, live) = (
            self.text.at(entry + 2).get(),
            mem.place(fp).wrapping_add(pc.to().into()),
        );
        let (k, held) = self.select(cons, self.operand(fp, (self.w(pc, 3) >> 32) as u32));
        if k as u64 == cons >> 32 {
            if self.w(pc, 2) == u64::MAX {
                return self.enter_function(pc, fp);
            }
            let target = self.target(pc.on(2), 0, live);
            return (code_of(target), fp);
        }
        let target = self.target(entry + 3 + k, k, live);
        let next = self.called((pc, 3), fp, target);
        if next.0 as u64 == target >> 32 {
            next.1[usize::from(pc.a() as u16)].set(held.0);
        }
        next
    }

    #[inline(never)]
    fn enter_function(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let (n, above) = (pc.a() as u16, self.lay_out(pc, fp, 3, 2 * RECORD));
        if pc.last() {
            self.down(above, n);
        } else {
            let (next, at) = (
                pc.on(n.div_ceil(2).wrapping_add(3)),
                self.memory().place(fp),
            );
            self.ret(next, at, above.wrapping_sub(2 * RECORD), (0, 0));
        }
        self.applied(n.into())
    }

    #[inline(always)]
    fn case(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let (v, suc) = (self.operand(fp, pc.a()), self.zero.0.wrapping_add(1));
        let (c, held) = if v.0 & 31 == Tag::Con as u64 {
            (self.aux(v), v.0)
        } else if v.0 & 1 == 1 {
            (suc.wrapping_sub(u32::from(v.0 == 1)), v.0.wrapping_sub(2))
        } else {
            (v.payload() as u32, v.0)
        };
        let k = c
            .wrapping_sub(self.w(pc, 1) as u32)
            .min((self.w(pc, 1) >> 32) as u32) as u16;
        let target = self.w(pc, k.wrapping_add(2));
        let plain = v.0 & 31 == Tag::Con0 as u64 || v.0 & 31 == Tag::Con as u64 && c != suc;
        if target >> 32 == 0 || !plain && v.0 & 1 == 0 {
            return self.other(pc, fp);
        }
        fp[usize::from(pc.to())].set(held);
        (code_of(target), fp)
    }

    #[inline(always)]
    fn jump(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        match self.w(pc, 1) {
            ..0x1_0000_0000 => self.other(pc, fp),
            target => (code_of(target), fp),
        }
    }

    #[inline(always)]
    fn numeral(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let v = self.operand(fp, pc.a());
        if v.0 & 1 == 1 || v.0 & 31 == Tag::Lit as u64 {
            return (pc.on(2), fp);
        }
        self.other(pc, fp)
    }

    #[inline(always)]
    fn native(&mut self, op: u8, pc: At, fp: &'h Window) -> Out<'h> {
        let word = self.w(pc, 1);
        let [p, q] = [pc.a(), word as u32].map(|x| self.operand(fp, x).0);
        match short_answer(op, p >> 1, q >> 1) {
            Some(n) if p & q & 1 == 1 => self.put(Val(n << 1 | 1), pc, (word >> 40) as u16, fp),
            _ => self.other(pc, fp),
        }
    }

    #[inline(always)]
    fn compare(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let [p, q] = [pc.a(), self.w(pc, 1) as u32].map(|x| self.operand(fp, x).0);
        let target = self.w(pc, 5 + u16::from(p >= q) + u16::from(p > q));
        if p & q & 1 == 1 && target >> 32 != 0 {
            return (code_of(target), fp);
        }
        self.other(pc, fp)
    }

    #[inline(never)]
    fn object(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let (n, xs) = (pc.a(), self.text.from(pc.on(3)));
        if n >> 14 != 0 {
            return self.other(pc, fp);
        }
        let part = |m: &Self, k| m.operand(fp, half(xs, k));
        let v = self.make_of(self.w(pc, 1), self.w(pc, 2), n as u16, part);
        self.put(v, pc, (n as u16).div_ceil(2) + 3, fp)
    }

    #[inline(never)]
    fn hyp(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let [on, cases] = [pc.a(), self.w(pc, 1) as u32].map(|x| self.operand(fp, x));
        let v = self.mk_frame(Kind::Elim, (self.w(pc, 1) >> 32) as u32, on, [cases]);
        self.put(v, pc, 2, fp)
    }

    /// If it is where it was last seen.
    #[inline(always)]
    fn field(&mut self, pc: At, fp: &'h Window) -> Out<'h> {
        let r = self.operand(fp, pc.a());
        let r = if r.waits() { self.cell(r) } else { r };
        let seen = self.w(pc, 2);
        if r.0 & 31 == Tag::Rec as u64 && u64::from(self.aux(r)) == seen >> 32 {
            return self.put(self.part(r, seen as u32 as usize), pc, 3, fp);
        }
        self.other(pc, fp)
    }
}
