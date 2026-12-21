// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Substitution into values. Every rule that it can make fire is asked again.

use crate::cof::Subst;
use crate::globals::{ConId, DefId};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{self, Name, Tm};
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
    fn compose(&mut self, a: Subst, b: Subst) -> Subst {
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
    pub(crate) fn greatest_atom(&mut self, v: Val) -> Atom {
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
        self.meter.many(parts.len());
        let greatest = match self.kind(v) {
            Kind::DimClo if z >= EXACT => self.greatest_atom(parts.get(1)).max(z - 1),
            _ => parts.iter().fold(0, |x, p| x.max(self.greatest_atom(p))),
        };
        self.conv.atoms.put(v, v, Val::nat(greatest.into()));
        greatest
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
        self.meter.many(self.header(v).len());
        let least = match self.kind(v) {
            Kind::DimClo => EXACT,
            _ => (self.parts(v).iter()).fold(Atom::MAX, |x, p| x.min(self.least_atom(p))),
        };
        self.conv.atoms.put(v, Val::TOP, Val::nat(least.into()));
        least
    }

    /// A dimension that is not free in `v`, and a function of `v`. From `EXACT` on it is greater than all that are.
    pub(crate) fn fresh_for(&mut self, v: Val) -> Atom {
        match (v.flags() >> 6).trailing_ones() {
            free @ ..EXACT => free,
            _ => (self.greatest_atom(v).checked_add(2)).unwrap_or_else(|| limit(Limit::Ids)) & !1,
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
        if s.dom & flags == 0 && !cfg!(antt_plain_way) {
            return Subst::ID;
        }
        // (a long one is not written again for each value)
        if s.dom & !flags == 0 || self.header(s.word).len() > 64 || cfg!(antt_plain_way) {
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
    pub(crate) fn dim_clo(&mut self, z: Atom, v: Val, s: Subst) -> Val {
        // (z is EXACT only if no other variable shares its bit)
        let flags = v.flags() & !if z <= EXACT { atom_bit(z) } else { 0 };
        if v.flags() & atom_bit(z) == 0
            && v.tag() != Tag::Dim
            && !self.is_cof(v)
            && !cfg!(antt_plain_way)
        {
            let v = self.subst(v, s);
            return self.mk(Kind::Delay, 0, [v]);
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
        let seen =
            v.flags() & s.dom != 0 || cfg!(antt_plain_way) && s.dom != 0 && v.tag() > Tag::Lit;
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
        // (a line of dimensions is applied at sight, and puts the substitution off by itself)
        if *fuel == 0 && !self.is_cof(v) && self.kind(v) != Kind::DimClo {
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
        let known = v.tag() == Tag::Cell && self.cell(v) != Val::NONE && !cfg!(antt_plain_way);
        match kind {
            DimClo | Moved if kind == DimClo || !known => {
                let both = self.compose(self.subst_of(parts.get(1)), s);
                return match kind {
                    DimClo => self.dim_clo(aux, parts.get(0), both),
                    _ => self.moved(parts.get(0), both, &mut 1.max(*fuel)),
                };
            }
            // (it stands for its value, which holds wherever it stands and names nothing more)
            Thunk | Moved | Put if known => {
                return self.moved(self.cell(v), s, fuel);
            }
            _ => {}
        }
        let reads_symbols = match kind {
            Clo | Line | Cases | RecTy | Ext | Pi | Thunk => self.terms.flags(Tm(aux)) & term::SYM,
            ElimPart | DataPart | RecordPart | Data | Record | Rigid | Call | Op => self.g.sym(aux),
            PathConPart | PathCon => self.g.sym(self.g.con(ConId(aux)).data.0),
            _ => 0,
        } != 0;
        self.meter.words(parts.len());
        for (k, part) in parts.iter().enumerate() {
            let part = match (kind, k) {
                (_, 0) if reads_symbols => self.subst_lv(Lenv::of(part), s).word(),
                (Elim, 1) => self.moved(part, s, &mut 1.max(*fuel)),
                _ => self.moved(part, s, fuel),
            };
            self.push(part);
        }
        let new = self.pushed(mark);
        let p = |k| new.get(k);
        let done = match kind {
            Con => self.con(ConId(aux), new),
            CofEq => self.cof_eq(p(0), p(1)),
            CofAnd => self.cof_and(p(0), p(1)),
            CofOr => self.cof_or(p(0), p(1)),
            PathCon => self.path_con(ConId(aux), Lenv::of(p(0)), new.from(1)),
            V => self.v_type(p(0), p(1), p(2), p(3)),
            VIn => self.vin(p(0), p(1), p(2)),
            Box => self.mk_box(p(0), p(1), p(2), new.from(3)),
            HComType | FHCom | StuckHCom | HCom => self.hcom(p(0), p(1), p(2), p(3), new.from(4)),
            StuckCoe | Coe => self.coe(p(0), p(1), p(2), p(3)),
            FCoe => self.fcoe(p(0), p(1), p(2), p(3)),
            StuckTCoe | TCoe => self.tcoe(p(0), p(1), p(2), new.from(4), p(3)),
            Var => self.var(aux as usize, p(0)),
            Rigid | Call | Op => self.call(DefId(aux), Lenv::of(p(0)), new.from(1)),
            Put if aux > 0 => self.proj(p(0), Name(aux - 1)),
            App | Put => self.apps(p(0), new.from(1).iter()),
            Proj => self.proj(p(0), Name(aux)),
            Elim => self.mk_frame(Elim, aux, p(0), new.from(1).iter()),
            ExtApp | OutS | VProj | Cap => self.cube_frame(kind, p(0), new),
            _ => {
                let own = if reads_symbols { SYM } else { 0 };
                self.make(kind, kind.tag(), aux, own, new.iter())
            }
        };
        self.sp = mark;
        // what has come to a literal, a constructor without fields or a universe is that under any substitution
        let known = if v.waits() { self.cell(v) } else { Val::NONE };
        let atom = known.tag() <= Tag::Lit && known.flags() == 0 && known != Val::NONE;
        let again = atom && done.waits() && self.header(done) == self.header(v);
        if again && self.cell(done) == Val::NONE && !cfg!(antt_plain_way) {
            self.set_cell(done, known);
        }
        done
    }
}
