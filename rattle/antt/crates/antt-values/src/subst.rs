// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Substitution into values. Every rule that it can make fire is asked again.

use crate::blank::Open;
use crate::cof::{Subst, WRITTEN};
use crate::globals::{ConId, DefId};
use crate::hash::{Map, Set};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::scope::{Scope, TYPED};
use crate::term::{self, BlankId, Name, Tm};
use crate::value::*;

/// How many objects one call goes through before the rest is put off.
const AT_ONCE: u32 = 64;

impl<'h> Machine<'h> {
    #[inline]
    pub fn subst(&mut self, v: Val, s: Subst) -> Val {
        self.moved(v, s, &mut { AT_ONCE })
    }

    /// The same, with nothing run until it is asked for. A variable stays a variable.
    pub fn subst_later(&mut self, v: Val, s: Subst) -> Val {
        let variable = self.kind_of(v) == Some(Kind::Var);
        self.moved(v, s, &mut variable.into())
    }

    pub fn subst_lv(&mut self, lv: Lenv, s: Subst) -> Lenv {
        let more = self.held_by(s);
        let held = self.join(lv.held(), more);
        Lenv::new(lv.levels(), held)
    }

    /// First `a`, then `b`.
    pub fn compose(&mut self, a: Subst, b: Subst) -> Subst {
        let mut map = Vec::from_iter(self.entries(a).map(|(x, to)| (x, self.subst_atom(to, b))));
        let known = map.len();
        for e in self.entries(b) {
            self.tick();
            if map[..known].binary_search_by_key(&e.0, |d| d.0).is_err() {
                map.push(e);
            }
        }
        let (first, then) = (self.held_by(a), self.held_by(b));
        let held = self.join(first, then);
        self.substitution(&mut map, held)
    }

    /// No free variable from `EXACT` on is greater than this.
    pub fn greatest_atom(&mut self, v: Val) -> Atom {
        if v.flags() & atom_bit(EXACT) == 0 {
            return EXACT - 1;
        }
        if v.tag() <= Tag::Dim {
            return v
                .as_imm()
                .map_or_else(|| v.atom().expect("a variable"), |imm| imm.1);
        }
        if let Some(known) = self.conv.atoms.get(v, v) {
            return (known.0 >> 1) as Atom;
        }
        self.meter.probe();
        self.tick();
        let (parts, z) = (self.parts(v), self.aux(v));
        let greatest = match self.kind(v) {
            Kind::DimClo if z >= EXACT => self.greatest_atom(parts.get(1)).max(z - 1),
            Kind::Link => {
                (self.last_of(v).into_iter()).fold(0, |x, p| x.max(self.greatest_atom(p)))
            }
            _ => parts.iter().fold(0, |x, p| x.max(self.greatest_atom(p))),
        };
        self.conv.atoms.put(v, v, Val::nat(greatest.into()));
        greatest
    }

    /// The dimension and cofibration variables that are free in it.
    pub fn atoms_in(&mut self, v: Val) -> Vec<Val> {
        let (mut work, mut seen, mut found) = (vec![(v, Vec::new())], Set::default(), Vec::new());
        while let Some((v, mut bound)) = work.pop() {
            if v.flags() & ATOMS == 0 || !seen.insert((v, bound.last().copied())) {
                continue;
            }
            self.tick();
            if v.tag() <= Tag::Dim {
                let x = v.as_imm().map(|imm| imm.1).or_else(|| v.atom());
                found.extend(x.filter(|x| !bound.contains(x)).map(|_| v));
                continue;
            }
            if self.kind(v) == Kind::DimClo {
                bound.push(self.aux(v));
            }
            work.extend(self.parts(v).iter().map(|p| (p, bound.clone())));
        }
        found
    }

    /// No free variable from `EXACT` on is less than this.
    fn least_atom(&mut self, v: Val) -> Atom {
        if v.flags() & atom_bit(EXACT) == 0 {
            return Atom::MAX;
        }
        if v.tag() <= Tag::Dim {
            return self.greatest_atom(v);
        }
        if let Some(known) = self.conv.atoms.get(v, Val::TOP) {
            return (known.0 >> 1) as Atom;
        }
        self.meter.probe();
        self.tick();
        let least = match self.kind(v) {
            Kind::DimClo => EXACT,
            Kind::Link => {
                (self.last_of(v).into_iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p)))
            }
            _ => (self.parts(v).iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p))),
        };
        self.conv.atoms.put(v, Val::TOP, Val::nat(least.into()));
        least
    }

    /// A variable that is not free in `v`, and a function of `v`. From `EXACT` on it is greater than all that are.
    pub fn fresh_for(&mut self, v: Val) -> Atom {
        match (v.flags() >> 6).trailing_ones() {
            free @ ..EXACT => free,
            _ => self
                .greatest_atom(v)
                .checked_add(1)
                .unwrap_or_else(|| limit(Limit::Ids)),
        }
    }

    /// At least what of `s` the value can see, if it has these flags and this greatest variable.
    fn restrict(&mut self, s: Subst, v: Val, flags: u64, greatest: Atom) -> Subst {
        let near = s.dom & atom_bit(EXACT) != 0
            && (self.entries(s).find(|e| e.0 >= EXACT)).is_some_and(|e| e.0 <= greatest)
            && self
                .entries(s)
                .next_back()
                .is_some_and(|e| e.0 >= self.least_atom(v));
        let flags = if near {
            flags
        } else {
            flags & !atom_bit(EXACT)
        };
        if s.dom & flags == 0 {
            return Subst::ID;
        }
        // (a long one is not written again for each value)
        if s.dom & !flags == 0 || self.header(s.word).len() > 64 {
            return s;
        }
        let mut map = Vec::from_iter(self.entries(s).filter(|e| atom_bit(e.0) & flags != 0));
        let held = if flags & SYM != 0 {
            self.held_by(s)
        } else {
            Held::NONE
        };
        self.substitution(&mut map, held)
    }

    /// An object that stands for a value with these flags under `s`.
    fn pending(&mut self, kind: Kind, aux: u32, v: Val, flags: u64, s: Subst) -> Val {
        let gone = s.dom & ATOMS & !atom_bit(EXACT);
        let atoms = (flags & !gone | s.word.flags()) & ATOMS;
        Val(self.mk(kind, aux, [v, s.word]).0 & !ATOMS | atoms)
    }

    /// `v` as a function of `z`, which `fresh_for` gave for all else in `v`; `s` waits for the argument, so that nothing is captured.
    pub fn dim_clo(&mut self, z: Atom, v: Val, s: Subst) -> Val {
        let flags = v.flags() & !if z <= EXACT { atom_bit(z) } else { 0 };
        if v.flags() & atom_bit(z) == 0 && v.tag() != Tag::Dim && !self.is_cof(v) {
            let v = self.subst(v, s);
            return self.mk(Kind::Delay, CONSTANT, [v]);
        }
        let greatest = if z < EXACT {
            self.greatest_atom(v)
        } else {
            z - 1
        };
        let s = self.restrict(s, v, flags, greatest);
        self.pending(Kind::DimClo, z, v, flags, s)
    }

    /// Applying it only substitutes.
    pub(crate) fn is_line_of_values(&self, f: Val) -> bool {
        let kind = self.kind(f);
        kind == Kind::DimClo || kind == Kind::Delay && self.part(f, 0).tag() != Tag::Cell
    }

    pub(crate) fn inst_dim_clo(&mut self, clo: Val, r: Val) -> Val {
        let (z, v, s) = (
            self.aux(clo),
            self.part(clo, 0),
            self.subst_of(self.part(clo, 1)),
        );
        if v.tag() == Tag::Dim {
            return if v == Val::dim(z) {
                r
            } else {
                self.subst_atom(v, s)
            };
        }
        let s = match s {
            Subst::ID => self.substitution(&mut [(z, r)], Held::NONE),
            _ => {
                let mut map = Vec::from_iter(self.entries(s).filter(|e| e.0 != z).chain([(z, r)]));
                self.substitution(&mut map, self.held_by(s))
            }
        };
        self.subst(v, s)
    }

    /// A `Moved` cell's value.
    #[inline(never)]
    pub(crate) fn carry_out(&mut self, cell: Val) -> Val {
        let s = self.subst_of(self.part(cell, 1));
        self.rebuild(self.part(cell, 0), s, &mut { AT_ONCE })
    }

    #[inline]
    fn moved(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
        let seen = v.flags() & s.dom != 0;
        if seen { self.moved_slow(v, s, fuel) } else { v }
    }

    fn moved_slow(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
        if v.tag() <= Tag::Dim {
            return self.subst_atom(v, s);
        }
        let greatest = self.greatest_atom(v);
        let s = self.restrict(s, v, v.flags(), greatest);
        if s == Subst::ID {
            return v;
        }
        let cell = self.pending(Kind::Moved, 0, v, v.flags(), s);
        if self.cell(cell) != Val::NONE {
            return self.cell(cell);
        }
        // (a line of dimensions is applied at sight, and puts the substitution off by itself; a variable stays one)
        if *fuel == 0
            && !self.is_cof(v)
            && self.as_written(v).is_none()
            && !matches!(self.kind(v), Kind::DimClo | Kind::Link | Kind::Var)
        {
            return cell;
        }
        *fuel = fuel.saturating_sub(1);
        let done = self.rebuild(v, s, fuel);
        self.set_cell(cell, done);
        done
    }

    fn rebuild(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
        use Kind::*;
        self.meter.probe();
        self.tick();
        let (kind, aux, parts, mark) = (self.kind(v), self.aux(v), self.parts(v), self.sp);
        match kind {
            DimClo | Moved if kind == DimClo || self.cell(v) == Val::NONE => {
                let both = self.compose(self.subst_of(parts.get(1)), s);
                return match kind {
                    DimClo => self.dim_clo(aux, parts.get(0), both),
                    _ => self.moved(parts.get(0), both, &mut 1.max(*fuel)),
                };
            }
            Link => {
                return self.map_list(v, (s.dom, true), &mut |m, x| m.moved_argument(x, s, fuel));
            }
            Blank => {
                let at = self.subst_scope(self.place_of(v), s);
                return self.blank(term::BlankId(aux), at);
            }
            Thunk | Moved | Put if self.cell(v) != Val::NONE && aux < WRITTEN => {
                return self.moved(self.cell(v), s, fuel);
            }
            _ => {}
        }
        let reads_symbols = self.reads_symbols(v);
        for (k, part) in parts.iter().enumerate() {
            let part = match (kind, k) {
                (_, 0) if reads_symbols => self.subst_lv(Lenv::of(part), s).word(),
                (Elim, 1) => self.moved(part, s, &mut 1.max(*fuel)),
                (App | Call | Rigid | Clo | Line | Thunk | Unmet | Pi | RecTy | Ext | Cases, _)
                | (Put | ProofSort, 1..)
                | (Sub, 3) => self.moved_argument(part, s, fuel),
                _ => self.moved(part, s, fuel),
            };
            self.push(part);
        }
        let new = self.pushed(mark);
        let done = self.remade(v, new);
        self.sp = mark;
        // what the old one came to is not computed again, if it is a word that holds no other
        let known = if v.waits() { self.cell(v) } else { Val::NONE };
        let bare = matches!(known.tag(), Tag::Nat | Tag::Con0) || known.as_universe().is_some();
        let again = match kind {
            Coe | HCom => {
                let kept = done.waits() && self.parts(done).iter().take(4).eq(new.to(4).iter());
                kept && self.kind(done) == kind && Self::live(new.from(4)).is_none()
            }
            _ => v.waits() && self.same_call(v, done),
        };
        if again && bare && self.cell(done) == Val::NONE {
            self.set_cell(done, known);
        }
        done
    }

    /// What is no face: an atom that comes to hold is still shown.
    #[inline]
    fn moved_argument(&mut self, v: Val, s: Subst, fuel: &mut u32) -> Val {
        match self.moved(v, s, fuel) {
            Val::TOP if self.names_lines && v.tag() == Tag::Imm && v != Val::TOP => {
                self.holds_as(v)
            }
            new => new,
        }
    }

    fn reads_symbols(&self, v: Val) -> bool {
        use Kind::*;
        let (kind, aux) = (self.kind(v), self.aux(v));
        0 != match kind {
            _ if kind.is_closure() => self.terms.flags(Tm(aux)) & term::SYM,
            ElimPart | DataPart | RecordPart | Data | Record | Rigid | Call | Op => self.sym(aux),
            PathConPart | PathCon => self.sym(self.con_ref(ConId(aux)).data.0),
            _ => 0,
        }
    }

    /// The like of `v` with other parts.
    pub(crate) fn remade(&mut self, v: Val, new: Run<'h>) -> Val {
        use Kind::*;
        let (kind, aux) = (self.kind(v), self.aux(v));
        let p = |k| new.get(k);
        match kind {
            Con => self.con(ConId(aux), new),
            CofEq => self.cof_eq(p(0), p(1)),
            CofAnd => self.cof_and(p(0), p(1)),
            CofOr => self.cof_or(p(0), p(1)),
            PathCon => self.path_con(ConId(aux), Lenv::of(p(0)), new.from(1)),
            V => self.v_type(p(0), p(1), p(2), p(3)),
            VIn => self.vin_of([0, 1, 2, 3, 4, 5].map(p)),
            Box => self.box_of([0, 1, 2, 3].map(p), new.from(4)),
            HComType | FHCom | StuckHCom | HCom => self.hcom(p(0), p(1), p(2), p(3), new.from(4)),
            StuckCoe | Coe => self.coe(p(0), p(1), p(2), p(3)),
            FCoe => self.fcoe(p(0), p(1), p(2), p(3)),
            StuckTCoe | TCoe => self.tcoe(p(0), p(1), p(2), new.from(4), p(3)),
            Var => self.var_of(aux as usize, p(0), self.binder_of(v)),
            Rigid | Call | Op => self.call(DefId(aux), Lenv::of(p(0)), new.from(1)),
            Put if aux == TYPED => self.typed(p(0), p(1)),
            Put if aux == WRITTEN => self.written_cof([p(0), p(1), p(2), p(3)]),
            Put if aux > 0 => self.proj(p(0), Name(aux - 1)),
            App | Put => self.apps(p(0), new.from(1).iter()),
            Proj => self.proj(p(0), Name(aux)),
            Elim => self.mk_frame(Elim, aux, p(0), new.from(1).iter()),
            ExtApp | OutS | VProj | Cap => self.cube_frame(kind, p(0), new),
            _ => {
                let own = v.flags() & META | if self.reads_symbols(v) { SYM } else { 0 };
                let like = self.make(kind, kind.tag(), aux, own, new.iter());
                if kind != Unmet {
                    return like;
                }
                let mark = self.sp;
                let (env, t) = self.enter(like);
                let now = self.eval_cube(env, t);
                self.sp = mark;
                now
            }
        }
    }

    /// The like of an object with these parts.
    pub fn with_parts(&mut self, v: Val, parts: &[Val]) -> Val {
        let parts = self.run_of(parts);
        self.remade(v, parts)
    }

    /// The value with the second of each pair in the place of the first, a variable or a stuck value. A new variable with no
    /// type takes the old one's.
    pub fn replaced(&mut self, v: Val, by: &[(Val, Val)]) -> Val {
        // (what waits for a blank stands only in what has one open)
        let waits = by.iter().all(|it| self.blocker(it.0).is_some());
        let dom = by.iter().fold(0, |all, it| all | it.0.flags()) & (OPEN | META);
        let dom = if waits { META } else { dom };
        self.replace(v, by, dom, &mut Map::default())
    }

    /// One variable, or one blank at one place, under the same applications and projections, wherever these lie.
    pub fn is_like(&self, a: Val, b: Val) -> bool {
        self.is_like_in(a, b, &mut 256)
    }

    /// `places`: how many places and frames may be gone into.
    fn is_like_in(&self, a: Val, b: Val, places: &mut u32) -> bool {
        self.meter.probe();
        a == b
            || a.stuck() && b.stuck() && self.header(a) == self.header(b) && {
                let (x, y) = (self.parts(a), self.parts(b));
                match self.kind(a) {
                    Kind::Var => [0, self.binder_of(b)].contains(&self.binder_of(a)),
                    Kind::Blank if *places > 0 && x.get(1) == y.get(1) => {
                        *places -= 1;
                        let from = self.count(self.common(x.get(0), y.get(0)));
                        let [p, q] =
                            [x, y].map(|it| self.placed(BlankId(self.aux(a)), it.get(0), from));
                        p.len() == q.len()
                            && (p.into_iter().zip(q))
                                .all(|(p, q)| self.is_like_in(p.1, q.1, places))
                    }
                    Kind::App | Kind::Proj if *places > 0 => {
                        *places -= 1;
                        (x.iter().zip(y.iter())).all(|(x, y)| self.is_like_in(x, y, places))
                    }
                    _ => false,
                }
            }
    }

    fn replace(&mut self, v: Val, by: &[(Val, Val)], dom: u64, done: &mut Map<Val, Val>) -> Val {
        self.meter.probe();
        if v.flags() & dom == 0 || v.tag() <= Tag::Lit {
            return v;
        }
        if dom == META && self.kind(v) != Kind::Link && self.open_in(v) != Open::Terms {
            return v;
        }
        let is = |it: &&(Val, Val)| self.is_like(it.0, v);
        if let Some(known) = by.iter().find(is).map(|it| it.1).or(done.get(&v).copied()) {
            if [v, known].map(Val::tag) == [Tag::Var; 2] && self.part(known, 0) == Val::NONE {
                let ty = self.replace(self.part(v, 0), by, dom, done);
                return self.var_of(self.aux(known) as usize, ty, self.binder_of(known));
            }
            return known;
        }
        // (a variable goes by its level)
        if v.tag() == Tag::Var && by.iter().all(|it| it.0.tag() != Tag::Var) {
            return v;
        }
        self.deeper();
        // (a list may lead back to it through the value of a let, which stays as it is there)
        done.insert(v, v);
        // (what is put off may stand under a face)
        let put_off = v.tag() == Tag::Cell && self.is_put_off(v);
        let (opened, mark) = (if put_off { v } else { self.open(v) }, self.sp);
        let new = match self.kind(v) {
            _ if opened != v => self.replace(opened, by, dom, done),
            // (a solution may hold a list in which the blank is a let's value)
            Kind::Link => self.map_list(v, (dom, true), &mut |m, x| match x.stale()
                && m.kind(x) == Kind::Blank
                && m.peek(x) != x
            {
                true => m.replace_in_place(x, by, dom, done),
                false => m.replace(x, by, dom, done),
            }),
            Kind::Blank => self.replace_in_place(v, by, dom, done),
            _ => {
                for part in self.parts(v).iter() {
                    let part = self.replace(part, by, dom, done);
                    self.push(part);
                }
                self.remade(v, self.pushed(mark))
            }
        };
        self.sp = mark;
        done.insert(v, new);
        new
    }

    fn replace_in_place(
        &mut self,
        blank: Val,
        by: &[(Val, Val)],
        dom: u64,
        done: &mut Map<Val, Val>,
    ) -> Val {
        let at = self.place_of(blank);
        let list = self.replace(at.list, by, dom, done);
        self.blank(term::BlankId(self.aux(blank)), Scope { list, ..at })
    }

    /// Two calls of one definition under a few frames on which no face can act.
    fn same_call(&self, mut a: Val, mut b: Val) -> bool {
        for _ in 0..8 {
            if !b.waits() || self.header(a) != self.header(b) {
                return false;
            }
            match self.kind(a) {
                Kind::Call => return true,
                Kind::App | Kind::Proj | Kind::Elim => (a, b) = (self.part(a, 0), self.part(b, 0)),
                _ => return false,
            }
            if !a.waits() {
                return false;
            }
        }
        false
    }
}
