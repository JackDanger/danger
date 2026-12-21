// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values for variables of any class, all at once, put into a value. A variable that stays keeps its type, but for its dimensions.

use crate::hash::Map;
use crate::machine::{Exact, Machine};
use crate::read::Ren;
use crate::term::{BlankId, Tm};
use crate::value::*;

/// What is put for which level, and what has been made of the values met so far.
#[derive(Default)]
pub struct Puts {
    of: Map<u32, Val>,
    /// of the term variables among these
    binders: Map<u32, u32>,
    added: usize,
    /// the flags of the values that it may change, and of what it puts
    dom: u64,
    range: u64,
    /// the least term variable for which it puts something
    least: u32,
    done: Map<Val, Val>,
    /// no value in `done` names a term variable from this level on, or a dimension beyond these flags
    met: (u32, u64),
}

impl Puts {
    pub fn len(&self) -> usize {
        self.added
    }

    pub fn is_empty(&self) -> bool {
        self.added == 0
    }

    /// (A list may hold another variable of that level, which nothing reads.)
    fn is_for(&self, m: &Machine, x: Val) -> bool {
        self.binders.get(&m.aux(x)) == Some(&m.binder_of(x))
    }

    /// `x` is the variable itself, for which nothing is put yet.
    pub fn add(&mut self, m: &Machine, x: Val, to: Val) {
        let (level, flag) = m.level_of(x);
        if self.dom & OPEN == 0 {
            self.least = u32::MAX;
        }
        let seen = if flag == OPEN {
            self.least = self.least.min(level);
            level < self.met.0
        } else {
            self.met.1 & flag != 0
        };
        if seen {
            (self.done, self.met) = Default::default();
        }
        self.added += 1;
        self.of.insert(level, to);
        if flag == OPEN {
            self.binders.insert(level, m.binder_of(x));
        }
        self.dom |= flag;
        self.range |= to.flags();
    }
}

/// For each value met, a level that is above all term variables in it.
#[derive(Default)]
pub struct Reach(Map<Val, u32>);

impl<'h> Machine<'h> {
    /// Of a variable of any class: its level, and the flag that it gives.
    fn level_of(&self, x: Val) -> (u32, u64) {
        match x.as_imm() {
            Some((_, level)) => (level, atom_bit(level)),
            None if x.tag() == Tag::Dim => (x.atom().expect("a variable"), x.flags()),
            None => (self.aux(x), OPEN),
        }
    }

    pub fn reach(&mut self, v: Val, known: &mut Reach) -> u32 {
        if v.flags() & OPEN == 0 {
            return 0;
        }
        if v.tag() == Tag::Var {
            return self.aux(v) + 1;
        }
        if let Some(&it) = known.0.get(&v) {
            return it;
        }
        self.meter.probe();
        self.meter.walk(1);
        if self.kind(v) != Kind::Link {
            let it = self
                .parts(v)
                .iter()
                .fold(0, |it, p| it.max(self.reach(p, known)));
            known.0.insert(v, it);
            return it;
        }
        let (mut links, mut list) = (Vec::new(), v);
        while self.kind_of(list) == Some(Kind::Link) && !known.0.contains_key(&list) {
            links.push(list);
            list = self.part(list, 0);
        }
        let mut it = self.reach(list, known);
        for link in links.into_iter().rev() {
            it = it.max(self.reach(self.part(link, 1), known));
            known.0.insert(link, it);
        }
        it
    }

    /// Whether one of the variables for which `p` puts something stands in the value, as it is spelled with its solved blanks filled in.
    pub fn names_one_of(
        &mut self,
        v: Val,
        p: &Puts,
        known: &mut Reach,
        seen: &mut crate::hash::Set<Val>,
    ) -> bool {
        let hit = v.flags() & p.dom;
        if hit == 0 || hit == OPEN && self.reach(v, known) <= p.least {
            return false;
        }
        if v.tag() <= Tag::Dim || v.tag() == Tag::Var && hit & ATOMS == 0 {
            return p.of.contains_key(&self.level_of(v).0);
        }
        if !seen.insert(v) {
            return false;
        }
        self.meter.probe();
        self.meter.walk(1);
        let now = self.peek(v);
        if now != v {
            return self.names_one_of(now, p, known, seen);
        }
        match self.kind(v) {
            Kind::Var if p.is_for(self, v) => true,
            Kind::Moved => {
                let v = self.open(v);
                self.names_one_of(v, p, known, seen)
            }
            Kind::DimClo => {
                let z = self.fresh(v.flags() | p.dom);
                let v = self.inst_dim_clo(v, Val::dim(z));
                self.names_one_of(v, p, known, seen)
            }
            Kind::Link => {
                let all = self.entries_from(v, 0);
                all.into_iter()
                    .any(|x| self.names_one_of(x, p, known, seen))
            }
            _ => self
                .parts(v)
                .iter()
                .any(|x| self.names_one_of(x, p, known, seen)),
        }
    }

    pub fn put(&mut self, v: Val, p: &mut Puts, known: &mut Reach) -> Val {
        let hit = v.flags() & p.dom;
        if hit == 0 {
            return v;
        }
        if v.tag() <= Tag::Dim {
            return *p.of.get(&self.level_of(v).0).unwrap_or(&v);
        }
        let reach = self.reach(v, known);
        if hit == OPEN && reach <= p.least {
            return v;
        }
        if let Some(&done) = p.done.get(&v) {
            return done;
        }
        let done = self.put_anew(v, hit, p, known);
        p.met = (p.met.0.max(reach), p.met.1 | v.flags());
        p.done.insert(v, done);
        done
    }

    fn put_anew(&mut self, v: Val, hit: u64, p: &mut Puts, known: &mut Reach) -> Val {
        use Kind::*;
        self.meter.probe();
        self.meter.walk(1);
        let (kind, aux, parts, mark) = (self.kind(v), self.aux(v), self.parts(v), self.sp);
        match kind {
            Var => match p.of.get(&aux).filter(|_| p.is_for(self, v)) {
                Some(&to) => return to,
                None if hit & ATOMS == 0 => return v,
                None => {}
            },
            Moved => {
                let v = self.open(v);
                return self.put(v, p, known);
            }
            DimClo => {
                let z = self.fresh(v.flags() | p.dom | p.range);
                let body = self.inst_dim_clo(v, Val::dim(z));
                let body = self.put(body, p, known);
                // (the binder is to be a function of the body: see `fresh_for`)
                let own = self.fresh_beside(body, z);
                let s = self.substitution(&mut [(z, Val::dim(own))], crate::held::Held::NONE);
                let body = self.subst(body, s);
                return self.dim_clo(own, body, crate::cof::Subst::ID);
            }
            Link => return self.put_in_list(v, p, known),
            Blank => {
                // (a solution may hold a list in which the blank is a let's value)
                let mut at = self.place_of(v);
                at.list = self.put(at.list, p, known);
                return self.blank(BlankId(aux), at);
            }
            _ => {}
        }
        for part in parts.iter() {
            let part = self.put(part, p, known);
            self.push(part);
        }
        let new = self.pushed(mark);
        let done = match kind {
            _ if new.same(parts) => v,
            Elim => self.elim(aux, new.get(1), new.from(2), new.get(0)),
            _ => self.remade(v, new),
        };
        self.sp = mark;
        done
    }

    fn put_in_list(&mut self, mut list: Val, p: &mut Puts, known: &mut Reach) -> Val {
        let mut links = Vec::new();
        while self.kind_of(list) == Some(Kind::Link) && !p.done.contains_key(&list) {
            let hit = list.flags() & p.dom;
            if hit == 0 || hit == OPEN && self.reach(list, known) <= p.least {
                break;
            }
            self.meter.walk(1);
            links.push(list);
            list = self.part(list, 0);
        }
        list = self.put(list, p, known);
        list = self.open(list);
        for old in links.into_iter().rev() {
            let v = self.put(self.part(old, 1), p, known);
            list = self.link(list, v, self.aux(old) >> 24);
            p.done.insert(old, list);
        }
        list
    }

    /// The term that stands under `from` variables, under `r.dst` others: `r` says where each level goes. None: it names a level that
    /// goes nowhere, and not as a place at which a blank stands.
    pub fn relocate(&mut self, t: Tm, from: u32, r: &Ren, done: &mut Exact<2>) -> Option<Tm> {
        match from <= r.prefix {
            true => Some(self.shift(t, r.dst - from)),
            false => {
                if done.len() > 1 << 18 {
                    done.clear();
                }
                let to = |l| r.extra.get(l).filter(|&to| to < r.dst);
                let place = |m: &mut Self, l| to(l).map(|to| m.out().var(r.dst - 1 - to));
                self.moved_with(t, [from, r.dst, r.prefix], &place, (r.stamp, done))
            }
        }
    }

    /// A dimension that is not free in `v`, or is `z`; from `EXACT` on it is greater than all others.
    fn fresh_beside(&mut self, v: Val, z: Atom) -> Atom {
        match z < EXACT {
            true => z,
            false => self.fresh_for(v).max(z),
        }
    }
}
