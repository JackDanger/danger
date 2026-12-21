// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a premise speaks of less than its goal (s4 §4.11a, K5): its terms are sought among the goal's and their parts.
//!
//! What they are found as is handed down, so a chain of look-ups walks down one finite tree, however loosely terms are compared.

use crate::keys::{Key, OWN};
use crate::{Cx, El};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::value::{META, SYM};
use antt_values::{Binder, BitSet, Entry, Kind, Lenv, Levels, Machine, Node, Run, Tag, Val, View};
use std::collections::VecDeque;

/// From this level on lie the binders that a comparison goes under.
const COMPARED: u32 = 2 * OWN;

/// So many nodes are looked at before terms are compared, which tells the same.
const NEAR: usize = 16;

/// What a statement speaks of, and beneath how many paths.
pub struct Statement {
    terms: Vec<Val>,
    /// two for each, and one for a decision
    pub paths: u32,
    /// its arguments in `⦃ ⦄`
    others: Vec<Val>,
    /// the variables that it binds
    own: Vec<Val>,
    /// those of its terms that were put together from parts of others, and may have no type
    made: Vec<Val>,
}

impl Statement {
    /// With what was found for its terms, and for those in `⦃ ⦄`.
    pub fn found_as(mut self, found: [Option<Found>; 2]) -> Statement {
        for (all, found) in [&mut self.terms, &mut self.others].into_iter().zip(found) {
            if let Some((Leads::Down | Leads::Level, found, made)) = found {
                *all = found;
                self.made.extend(made);
            }
        }
        self
    }

    /// What it has in `⦃ ⦄`.
    pub fn others(&self) -> Statement {
        Statement {
            terms: self.others.clone(),
            paths: 0,
            others: Vec::new(),
            own: self.own.clone(),
            made: self.made.clone(),
        }
    }
}

/// How a premise stands to its goal; short of `Aside`, with what its terms have been found as, and [`Statement::made`].
pub type Found = (Leads, Vec<Val>, Vec<Val>);

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Leads {
    Down,
    /// it speaks of just the same
    Level,
    Aside,
}

struct Walk {
    /// The variables from this level on, below [`COMPARED`], are look-ups', or bound above a part. Each stands for any other.
    bound: u32,
    /// those that the premise binds
    own: Vec<Val>,
    made: Vec<Val>,
    /// calls are run; or at least those that have run before
    computed: bool,
    again: bool,
    /// they are compared at some levels
    texts: bool,
    /// how many binders a comparison has gone under on both sides, each at a level of its own
    under: u32,
    /// by `computed`, `again` and the answer; of a wide numeral, whether it is one more than the other
    compared: [[[Set<(Val, Val)>; 2]; 2]; 2],
}

impl Walk {
    fn new(bound: u32, own: &[Val], computed: bool) -> Walk {
        Walk {
            bound,
            own: own.to_vec(),
            made: Vec::new(),
            computed,
            again: true,
            texts: false,
            under: 0,
            compared: Default::default(),
        }
    }

    fn known(&self, pair: (Val, Val)) -> Option<bool> {
        let all = &self.compared[usize::from(self.computed)][usize::from(self.again)];
        [true, false]
            .into_iter()
            .find(|&it| all[usize::from(it)].contains(&pair))
    }

    fn keeps(&mut self, pair: (Val, Val), same: bool) -> bool {
        let all = &mut self.compared[usize::from(self.computed)][usize::from(self.again)];
        all[usize::from(same)].insert(pair);
        same
    }
}

impl El<'_, '_> {
    /// Of a plain path type: the type and the two ends.
    fn plain_path(&mut self, ty: Val) -> Option<[Val; 3]> {
        let View::Ext(1, family, &[[phi, a], [psi, b]]) = self.m.view(ty) else {
            return None;
        };
        let scope = self.m.scope_of(ty);
        let constant = [family, a, b].iter().all(|&t| !self.m.names_inner(t, 1));
        let mut at = |r, t| self.m.eval_with(scope, &[r], t);
        let ends = at(Val::ZERO, phi) == Val::TOP && at(Val::ONE, psi) == Val::TOP;
        (constant && ends).then(|| [family, a, b].map(|t| at(Val::ZERO, t)))
    }

    /// The head form is a plain path type, or the decision of one: that path type.
    fn path_in(&mut self, mut form: Val) -> Option<Val> {
        if let (View::Data(d, .., parts), Some(prim)) = (self.m.view(form), self.sees.prim())
            && d == self.m.data_id(prim.dec.data)
        {
            form = self.m.force(parts.get(0));
        }
        self.plain_path(form).map(|_| form)
    }

    /// Its binders bind the levels from `depth` on. Those from `bound` on are a look-up's, and as ends of paths they do not count.
    pub fn statement(&mut self, ty: Val, [bound, depth]: [u32; 2]) -> Statement {
        let (mut core, mut own) = (self.m.force(ty), Vec::new());
        loop {
            core = match self.m.view(core) {
                View::Pi(dom, _) if self.is_a_term(dom) => {
                    let dom = self.m.pi_dom(core);
                    let x = self.m.fresh_variable(depth + own.len() as u32, dom).1;
                    own.push(x);
                    self.m.pi_cod(core, x)
                }
                View::Sub(base, ..) => base,
                _ => break,
            };
            core = self.m.force(core);
        }
        self.statement_behind(own, core, bound)
    }

    /// The same of a type whose binders have been entered.
    pub fn statement_behind(&mut self, own: Vec<Val>, mut core: Val, bound: u32) -> Statement {
        let path = self.path_in(core).unwrap_or(core);
        let (mut terms, mut paths, mut form) = (Vec::new(), u32::from(path != core), path);
        core = path;
        while let Some([family, a, b]) = self.plain_path(form) {
            for end in [a, b] {
                let names = self.m.reach(end, &mut self.ends.reach) > bound;
                let form = if names { self.m.force(end) } else { end };
                if !matches!(self.m.view(form), View::Var(x) if x >= bound) {
                    terms.push(end);
                }
            }
            (paths, core) = (paths + 2, family);
            form = self.m.force(core);
        }
        let apart = self.arguments_apart(core).filter(|_| paths == 0);
        let [all, others] = apart.unwrap_or([vec![core], Vec::new()]);
        terms.extend(all);
        Statement {
            terms,
            paths,
            others,
            own,
            made: Vec::new(),
        }
    }

    /// Of a name or variable; those in `⦃ ⦄` second, if it has others.
    fn arguments_apart(&mut self, form: Val) -> Option<[Vec<Val>; 2]> {
        let (of, args) = match self.m.view(form) {
            View::Record(r, _, args) => (Some(Key::Record(r.0)), args),
            View::Data(d, sort, _, args) => (Some(Key::Data(d.0, sort)), args),
            View::Rigid(d, _, args) => (Some(Key::Def(d.0)), args),
            View::App(_, args) => (None, args),
            _ => return None,
        };
        let others = of.map_or(BitSet::NONE, |of| self.others_of(of.word()).clone());
        let mut both = [Vec::new(), Vec::new()];
        for (k, it) in args.iter().enumerate() {
            both[usize::from(others.has(k))].push(it);
        }
        if both[0].is_empty() {
            both.reverse();
        }
        Some(both)
    }

    /// The parts of a type that binds. `step`: from the level of one field to that of the next.
    pub fn under_former(&mut self, [depth, step]: [u32; 2], v: Val) -> Vec<Val> {
        match self.m.view(v) {
            View::Pi(dom, _) if !matches!(self.m.node(dom), Node::PrfSort(_)) => {
                let dom = self.m.pi_dom(v);
                let x = match self.m.variable(depth, dom) {
                    (Entry::Var, x) => x,
                    _ => self.m.fresh_variable(depth, dom).1,
                };
                vec![dom, self.m.pi_cod(v, x)]
            }
            View::RecTy(_, fields) => {
                let (mut earlier, mut all) = (Vec::new(), Vec::new());
                for k in 0..fields.len() {
                    all.push(self.m.entry_type(v, FIELDS, k, |_, j| earlier[j]));
                    earlier.push(self.m.variable(depth + step * k as u32, all[k]).1);
                }
                all
            }
            View::Ext(..) if let Some(parts) = self.plain_path(v) => parts.into(),
            _ => Vec::new(),
        }
    }

    /// What a function that is no constant short of arguments binds.
    fn argument_for(&mut self, depth: u32, f: Val) -> Option<Val> {
        match (self.m.view(f), self.m.kind_of(f)?) {
            (View::Lam(Binder::Term, _), _) => Some(self.m.var(depth as usize, Val::NONE)),
            (View::Lam(Binder::Dim, _), _) | (_, Kind::Line | Kind::DimClo) => {
                Some(Val::dim(depth))
            }
            (View::Lam(Binder::Cof, _), _) => Some(Val::cof_var(depth)),
            (_, Kind::Native) => self.m.takes_a_dimension(f).then(|| Val::dim(depth)),
            _ => None,
        }
    }

    /// The parts of a head form in which terms are looked for: not what is applied, nor anything in what computes,
    /// nor what stands on a face.
    fn parts_written(&mut self, depth: u32, v: Val) -> Vec<Val> {
        self.m.meter.probe();
        let kind = self.m.kind_of(v);
        let Some(kind) = kind.filter(|_| v.tag() > Tag::Lit && !v.waits()) else {
            return Vec::new();
        };
        let parts = self.m.parts(v);
        if let Some(&known) = self.ends.lines.get(&v) {
            return vec![known];
        }
        // (two dimensions are not taken for one, on which a face may hold)
        let dimension = |el: &mut Self| el.m.fresh_variable(depth, Val::INTERVAL).1;
        use Kind::*;
        match kind {
            _ if let Some(x) = self.argument_for(depth, v) => {
                if x.tag() == Tag::Var {
                    return vec![self.m.app(v, x)];
                }
                let sort = if x.tag() == Tag::Dim {
                    Val::INTERVAL
                } else {
                    Val::COF_SORT
                };
                let x = self.m.fresh_variable(depth, sort).1;
                let body = self.m.app(v, x);
                vec![*self.ends.lines.entry(v).or_insert(body)]
            }
            Cases | ElimPart => {
                let x = self.m.var(depth as usize, Val::NONE);
                vec![self.m.app(v, x)]
            }
            Proj | ExtApp | OutS | InS | ExtLam | Sub => vec![parts.get(0)],
            Elim => {
                let mut cases = parts.get(1);
                if self.m.kind(cases) == Cases {
                    cases = self.m.elim_part(cases, None);
                }
                let shared = self.m.parts(cases).from(2);
                [vec![parts.get(0)], parts.from(2).to_vec(), shared.to_vec()].concat()
            }
            Con | Rec => parts.to_vec(),
            Data | DataPart | StuckCoe | StuckTCoe | FCoe => parts.from(2).to_vec(),
            Record | RecordPart | PathCon | PathConPart | Rigid => parts.from(1).to_vec(),
            App => {
                let f = self.m.open(parts.get(0));
                [parts.from(1).to_vec(), self.parts_written(depth, f)].concat()
            }
            StuckHCom | FHCom | HComType => parts.to(4).from(2).to_vec(),
            Ext if let (None, View::Ext(n, ..)) = (self.plain_path(v), self.m.view(v)) => {
                let dims = Vec::from_iter((0..n).map(|_| dimension(self)));
                let dims = self.m.run_of(&dims);
                let family = self.m.family(v, dims);
                vec![*self.ends.lines.entry(v).or_insert(family)]
            }
            _ => self.under_former([depth, 0], v),
        }
    }

    /// What its terms have been found as; nothing, if these are the very values.
    pub fn found_elsewhere(&mut self, it: &Statement, (_, found, made): &Found) -> Vec<Val> {
        let is = |el: &mut Self, t, at| el.comes_of(t, at) || el.comes_of(at, t);
        let mut left = found.to_vec();
        for &t in &it.terms {
            let t = self.m.open(t);
            if let Some(k) = left.iter().position(|&at| is(self, t, at)) {
                left.remove(k);
            }
        }
        let all = (found.iter().filter(|_| !left.is_empty())).chain(made);
        all.map(|&at| if it.own.contains(&at) { Val::STAR } else { at })
            .collect()
    }

    /// Its head form, or else as far as it has been computed before.
    fn as_far_as(&mut self, computed: bool, v: Val) -> Val {
        let mut v = if computed { self.m.force(v) } else { v };
        v = self.m.open(v);
        while v.waits()
            && let Some(next) = self.m.taken_to(v).into_iter().find_map(Val::some)
        {
            v = self.m.open(next);
        }
        v
    }

    /// It is `of`, or what that has been taken to.
    fn comes_of(&mut self, it: Val, mut of: Val) -> bool {
        while of != it && of.waits() {
            let [whole, step] = self.m.taken_to(of);
            let Some(next) = (step.some().filter(|_| whole != it)).or(whole.some()) else {
                break;
            };
            of = self.m.open(next);
        }
        of == it
    }

    /// The two are written alike, or come to be as they compute.
    fn alike(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
        let [a, b] = [a, b].map(|v| self.m.open(v));
        // (to run the parts of an elimination that waits is to run it once more at each level)
        let mut eliminates = |mut v: Val| {
            while v.waits() && matches!(self.m.kind(v), Kind::Proj | Kind::App) {
                v = self.m.open(self.m.part(v, 0));
            }
            v.waits() && v.tag() != Tag::Call
        };
        let (computed, again) = (w.computed, w.again);
        if eliminates(a) || eliminates(b) {
            (w.computed, w.again) = (false, false);
        }
        let written = self.alike_at_sight(w, a, b);
        (w.computed, w.again) = (computed, again);
        written
            || again && (a.waits() || b.waits()) && {
                let [x, y] = [a, b].map(|v| self.as_far_as(computed, v));
                (x, y) != (a, b) && self.alike_at_sight(w, x, y)
            }
    }

    fn alike_at_sight(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
        self.m.meter.probe();
        let [a, b] = [a, b].map(|v| match self.m.kind_of(v) {
            Some(Kind::Cases) if a != b => self.m.elim_part(v, None),
            _ => v,
        });
        if let (View::Type(k), View::Type(l)) = (self.m.view(a), self.m.view(b)) {
            return w.texts || self.m.solved_level(k) == self.m.solved_level(l);
        }
        if let (View::Var(x), View::Var(y)) = (self.m.view(a), self.m.view(b)) {
            return x == y || w.bound <= x.min(y) && x.max(y) < COMPARED;
        }
        for [literal, other] in [[a, b], [b, a]] {
            if let (true, View::Con(c, xs)) = (Machine::is_literal(literal), self.m.view(other)) {
                // (a wide numeral is dear to peel)
                if matches!(self.m.view(literal), View::Big) {
                    return self.m.peel(Val::nat(1)).0 == c && {
                        let x = self.m.open(xs.get(0));
                        w.known((literal, x)).unwrap_or_else(|| {
                            let is = self.m.is_one_more(literal, x);
                            w.keeps((literal, x), is)
                        })
                    };
                }
                let (its, ys) = self.m.peel(literal);
                return its == c
                    && xs.iter().zip(ys.iter()).all(|(x, y)| {
                        let x = self.m.open(x);
                        self.m.same_literal(x, y)
                    });
            }
        }
        if a == b || a.tag().min(b.tag()) <= Tag::Lit {
            return self.m.same_literal(a, b);
        }
        w.known((a, b)).unwrap_or_else(|| {
            let same = self.alike_part_by_part(w, a, b);
            w.keeps((a, b), same)
        })
    }

    fn alike_part_by_part(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
        self.m.deeper();
        let level = COMPARED + w.under;
        let [x, y] = [a, b].map(|f| self.argument_for(level, f));
        let takes =
            |f: Val| f.stuck() || matches!(self.m.kind(f), Kind::DataPart | Kind::RecordPart);
        if let Some(x) = x.filter(|_| x == y || takes(b)).or(y.filter(|_| takes(a))) {
            let [at_a, at_b] = [a, b].map(|f| self.m.app(f, x));
            w.under += 1;
            let same = self.alike(w, at_a, at_b);
            w.under -= 1;
            return same;
        }
        if let (View::Lam(Binder::Proof(phi), _), View::Lam(Binder::Proof(psi), _)) =
            (self.m.view(a), self.m.view(b))
        {
            let [phi, psi] =
                [(a, phi), (b, psi)].map(|(v, t)| self.m.eval_in(self.m.scope_of(v), t));
            return self.alike(w, phi, psi) && self.alike_on(w, phi, [a, b]);
        }
        let (kind, other) = (self.m.kind(a), self.m.kind(b));
        let paths =
            kind == Kind::Ext && self.plain_path(a).is_some() && self.plain_path(b).is_some();
        if let (View::Ext(n, family, faces), View::Ext(m, its, theirs), false) =
            (self.m.view(a), self.m.view(b), paths)
        {
            let dims = Vec::from_iter((level..level + n).map(Val::dim));
            let at = |el: &mut Self, s, t| {
                [(a, s), (b, t)].map(|(v, t)| el.m.later_with(el.m.scope_of(v), &dims, t))
            };
            w.under += n;
            let same = (n, faces.len()) == (m, theirs.len())
                && {
                    let [x, y] = at(self, family, its);
                    self.alike(w, x, y)
                }
                && faces.iter().zip(theirs).all(|(&[phi, u], &[psi, v])| {
                    let ([phi, psi], [u, v]) = (at(self, phi, psi), at(self, u, v));
                    self.alike(w, phi, psi) && self.alike_on(w, phi, [u, v])
                });
            w.under -= n;
            return same;
        }
        let binds = paths || matches!(kind, Kind::Pi | Kind::RecTy);
        // (the call of a name with no body may have been run)
        if let [
            View::Call(f, _, xs) | View::Rigid(f, _, xs),
            View::Call(g, _, ys) | View::Rigid(g, _, ys),
        ] = [a, b].map(|it| self.m.view(it))
        {
            return (f, xs.len()) == (g, ys.len())
                && (w.texts || self.m.levels_at(a) == self.m.levels_at(b))
                && (xs.iter().zip(ys.iter())).all(|(x, y)| self.alike(w, x, y));
        }
        // (the header of a path's λ holds the name of its dimension)
        let told = binds || kind == Kind::ExtLam || self.m.header(a) == self.m.header(b);
        if kind != other || kind == Kind::Native || !told {
            return false;
        }
        use Kind::{Box, Cap, FHCom, HCom, HComType, StuckHCom, Sub};
        if let HCom | StuckHCom | FHCom | HComType | Cap | Box | Sub = kind {
            // (a box's fourth part is for readings alone)
            let [front, sides] = match kind {
                Sub => [1, 1],
                Box => [3, 4],
                _ => [4, 4],
            };
            return (0..front).all(|k| self.alike(w, self.m.part(a, k), self.m.part(b, k)))
                && self.sides_alike(w, sides, [a, b]);
        }
        if let Kind::V | Kind::VIn | Kind::VProj = kind {
            // (its dimension, what is there everywhere, and what is there where that is 0)
            let (r, all, partial): (_, &[_], &[_]) = match kind {
                Kind::V => (0, &[0, 2], &[1, 3]),
                Kind::VIn => (0, &[0, 2], &[1]),
                _ => (1, &[0, 1, 3], &[2, 4]),
            };
            let face = self.m.cof_eq(self.m.part(a, r), Val::ZERO);
            let at = |el: &Self, k| [a, b].map(|it| el.m.part(it, k));
            return all
                .iter()
                .all(|&k| self.alike(w, at(self, k)[0], at(self, k)[1]))
                && partial.iter().all(|&k| self.alike_on(w, face, at(self, k)));
        }
        let leveled = !binds && self.m.has_lenv(a);
        let [mut xs, mut ys] = [a, b].map(|v| match binds {
            true => self.under_former([level, 1], v),
            false => self.m.parts(v).from(leveled.into()).to_vec(),
        });
        // (the cases may have been written at another sort, and are dear to write out)
        if kind == Kind::Elim && xs[1] != ys[1] && self.alike(w, xs[0], ys[0]) {
            let both = [xs[1], ys[1]].map(|it| self.m.elim_part(it, None));
            let sort = (self.m.part(both[0], 1) != self.m.part(both[1], 1)).then(|| self.m.aux(a));
            [xs[1], ys[1]] = both.map(|it| self.m.elim_part(it, sort));
        }
        // (what it holds may have a value on a face alone)
        let unread = !binds && (kind.is_closure() || kind == Kind::Delay);
        let bound = u32::from(binds) * xs.len() as u32;
        w.under += bound;
        let same = !(binds && xs.is_empty())
            && xs.len() == ys.len()
            && (!leveled || w.texts || self.m.levels_at(a) == self.m.levels_at(b))
            && (kind != Kind::RecTy || self.m.labels(a) == self.m.labels(b))
            && (xs.into_iter().zip(ys)).all(|(x, y)| x == y || !unread && self.alike(w, x, y));
        w.under -= bound;
        same
    }

    /// From this part on: faces, each with what has a value there alone.
    fn sides_alike(&mut self, w: &mut Walk, from: usize, [a, b]: [Val; 2]) -> bool {
        self.m.meter.probe();
        let [xs, ys] = [a, b].map(|v| self.m.parts(v));
        xs.len() == ys.len()
            && (from..xs.len()).step_by(2).all(|k| {
                self.alike(w, xs.get(k), ys.get(k))
                    && self.alike_on(w, xs.get(k), [xs, ys].map(|it| it.get(k + 1)))
            })
    }

    fn alike_on(&mut self, w: &mut Walk, phi: Val, both: [Val; 2]) -> bool {
        let phi = self.m.force(phi);
        self.branches(phi).into_iter().all(|s| {
            let [x, y] = both.map(|it| {
                let it = self.m.subst(it, s);
                let it = self.m.open(it);
                match self.m.view(it) {
                    View::Lam(Binder::Proof(_), _) => self.m.app(it, Val::STAR),
                    _ => it,
                }
            });
            let delays = [x, y].map(|it| self.m.kind_of(it) == Some(Kind::Delay));
            let [x, y] = match delays {
                [true, true] => [x, y].map(|it| self.m.part(it, 0)),
                _ => [x, y],
            };
            self.alike(w, x, y)
        })
    }

    pub fn written_alike(&mut self, cx: Cx, a: Val, b: Val) -> bool {
        let w = &mut Walk::new(cx.depth(), &[], false);
        w.again = false;
        self.alike(w, a, b)
    }

    /// It is more than a variable of a look-up's.
    fn has_weight(&mut self, w: &Walk, v: Val) -> bool {
        let v = self.as_far_as(w.computed, v);
        !v.waits() && !matches!(self.m.view(v), View::Var(x) if x >= w.bound)
    }

    /// If it says itself that it takes an argument: what has been found alike may take more.
    fn applied_once_more(&mut self, w: &Walk, f: Val) -> Option<Val> {
        let f = self.as_far_as(w.computed, f);
        let any = self.m.var(w.bound as usize, Val::NONE);
        (!f.waits() && !w.made.contains(&f)).then_some(())?;
        if f.neutral() {
            let head = self.m.stuck_head(f);
            self.has_weight(w, head).then_some(())?;
            let ty = self.m.type_of(f);
            let ty = self.m.force(ty);
            matches!(self.m.view(ty), View::Pi(dom, _) if self.is_a_term(dom)).then_some(())?;
        }
        let a_line = (self.argument_for(w.bound, f)).is_some_and(|x| x.tag() != Tag::Var);
        (f.neutral() || f.tag() == Tag::Lam && !a_line).then(|| self.m.app(f, any))
    }

    /// The goal's terms that are not kept, the premise's that keep none, and those that are kept, with its own variables at the front.
    fn not_kept(&mut self, w: &mut Walk, both: [&[Val]; 2]) -> [Vec<Val>; 3] {
        let all = Vec::from_iter(both[1].iter().map(|&t| self.m.open(t)));
        let (mut kept, mut rest): (Vec<_>, _) = all.into_iter().partition(|t| w.own.contains(t));
        let (mut gone, computed) = (both[0].to_vec(), w.computed);
        // (what is kept as it is written is not run for the others)
        for runs in [false, true].into_iter().take(1 + usize::from(computed)) {
            w.computed = runs;
            rest.retain(|&t| {
                let at = gone.iter().position(|&it| self.alike(w, t, it));
                at.map(|k| kept.push(gone.remove(k))).is_none()
            });
        }
        [gone, rest, kept]
    }

    /// At some levels.
    pub fn speak_alike(&mut self, depth: u32, [end, its]: [&Statement; 2]) -> bool {
        let w = &mut Walk::new(depth, &its.own, true);
        w.texts = true;
        end.terms.len() == its.terms.len()
            && self.not_kept(w, [&end.terms, &its.terms])[0].is_empty()
    }

    /// A match takes its values out of the goal, where they are found with no comparison.
    /// `computed`: a call of the premise's that is not kept as it is written is sought in its head form.
    fn found_by_nodes(
        &mut self,
        w: &mut Walk,
        both: [&[Val]; 2],
        computed: bool,
    ) -> Option<(Leads, Vec<Val>)> {
        let [mut gone, mut rest] =
            both.map(|it| Vec::from_iter(it.iter().map(|&v| self.m.open(v))));
        // (a variable of the premise's may be one node with a variable of the goal's)
        (!rest.iter().any(|t| w.own.contains(t))).then_some(())?;
        let mut found = Vec::new();
        rest.retain_mut(|t| {
            let runs = computed && t.waits();
            let mut kept = gone.iter().position(|&it| runs && self.alike(w, *t, it));
            if runs && kept.is_none() {
                *t = self.m.force(*t);
            }
            kept = kept.or_else(|| gone.iter().position(|&it| self.comes_of(*t, it)));
            kept.map(|k| found.push(gone.remove(k))).is_none()
        });
        let mut work = VecDeque::from_iter(gone.iter().map(|&it| (it, false)));
        let mut seen = Set::default();
        while !rest.is_empty()
            && seen.len() < NEAR
            && let Some((v, proper)) = work.pop_front()
        {
            self.m.meter.walk(1);
            let v = self.m.open(v);
            rest.retain(|&t| {
                let is = proper && self.comes_of(t, v);
                found.extend(is.then_some(v));
                !is
            });
            if !rest.is_empty() && seen.insert(v) {
                let v = self.as_far_as(false, v);
                let parts = self.parts_written(w.bound, v);
                work.extend(parts.into_iter().map(|it| (it, true)));
            }
        }
        (rest.is_empty() && !gone.is_empty()).then_some((Leads::Down, found))
    }

    /// The variables from level `bound` on are look-ups'.
    pub fn leads(&mut self, bound: u32, both: [&Statement; 2], computed: bool) -> Found {
        let w = &mut Walk::new(bound, &both[1].own, false);
        w.made.clone_from(&both[0].made);
        let both = both.map(|it| &it.terms[..]);
        let (leads, found) = self.found_by_nodes(w, both, computed).unwrap_or_else(|| {
            w.computed = computed;
            self.leads_if(w, both, false)
        });
        w.made.retain(|it| found.contains(it));
        (leads, found, std::mem::take(&mut w.made))
    }

    /// `within`: they are arguments of one head.
    fn leads_if(&mut self, w: &mut Walk, both: [&[Val]; 2], within: bool) -> (Leads, Vec<Val>) {
        self.m.meter.probe();
        let ([gone, mut rest, mut found], computed) = (self.not_kept(w, both), w.computed);
        let mut own = both[1].iter().any(|&t| w.own.contains(&self.m.open(t)));
        // (a look-up's variable is below the same terms as one of the premise's)
        for x in rest.extract_if(.., |t| t.tag() == Tag::Var && self.m.aux(*t) >= w.bound) {
            own = true;
            found.push(x);
        }
        let light = own && !gone.iter().any(|&t| self.has_weight(w, t));
        if gone.is_empty() && rest.is_empty() && !own || light && within {
            return (Leads::Level, found);
        } else if gone.is_empty() || light {
            return (Leads::Aside, found);
        }
        // a term may be found without the premise's variables at its end
        let mut sought = Vec::from_iter(rest.into_iter().map(|t| {
            let mut forms = vec![(t, Run::EMPTY)];
            let heads = [self.m.open(t), self.as_far_as(false, t)];
            for form in heads
                .into_iter()
                .take(2 - usize::from(heads[0] == heads[1]))
            {
                let (head, args) = match self.m.view(form) {
                    View::App(_, args) => (None, args),
                    View::Call(d, lv, args) | View::Rigid(d, lv, args) => {
                        (Some((Node::Def(d, lv.levels()), lv)), args)
                    }
                    View::Data(d, sort, lv, args) => {
                        (Some((Node::Data(d, sort, lv.levels()), lv)), args)
                    }
                    View::Record(r, lv, args) => (Some((Node::Record(r, lv.levels()), lv)), args),
                    _ => continue,
                };
                for k in (0..args.len()).rev() {
                    let last = self.m.open(args.get(k));
                    if !matches!(self.m.view(last), View::Var(x) if x >= w.bound) {
                        break;
                    }
                    let f = head.map_or(self.m.part(form, 0), |(node, lv)| {
                        let f = self.m.reference(node);
                        self.m.closed(Lenv::new(Levels::NONE, lv.held()), f)
                    });
                    forms.push((self.m.apps(f, args.to(k).iter()), args.from(k)));
                }
            }
            forms
        }));
        let all = gone.iter().filter(|_| !sought.is_empty());
        let mut work = Vec::from_iter(all.map(|&it| (it, false)));
        let mut seen = Set::default();
        while !sought.is_empty() && !work.is_empty() {
            let here = work.drain(..).map(|(v, proper)| (self.m.open(v), proper));
            let here = Vec::from_iter(here.filter(|it| seen.insert(*it)));
            // (among the parts at one depth, what is written alike is found before anything is run)
            let how = (computed, w.again);
            for how in [(false, false), how].into_iter().skip((!computed).into()) {
                (w.computed, w.again) = how;
                for &(v, proper) in &here {
                    self.m.deeper();
                    sought.retain(|forms| {
                        let at = forms[usize::from(!proper)..].iter().find_map(|&(f, more)| {
                            self.alike(w, f, v).then_some(())?;
                            more.iter().try_fold(v, |f, _| self.applied_once_more(w, f))
                        });
                        found.extend(at);
                        at.is_none()
                    });
                }
            }
            for (v, _) in here.into_iter().take_while(|_| !sought.is_empty()) {
                let v = self.as_far_as(computed, v);
                let parts = self.parts_written(w.bound, v);
                work.extend(parts.into_iter().map(|it| (it, true)));
            }
        }
        // of two with one head that is smaller whose arguments are
        sought.retain(|forms| {
            let it = self.as_far_as(computed, forms[0].0);
            !gone.iter().filter(|_| !within).any(|&of| {
                let of = self.as_far_as(computed, of);
                use Kind::{Con, Data, Rec, Record, Rigid};
                let kind = self.m.kind_of(it);
                matches!(kind, Some(Con | Data | Rec | Record | Rigid))
                    && kind == self.m.kind_of(of)
                    && self.m.header(it) == self.m.header(of)
                    && (kind != Some(Data) || self.m.part(it, 1) == self.m.part(of, 1))
                    && {
                        let [xs, ys] = [it, of].map(|it| self.parts_written(w.bound, it));
                        let (mut down, mut all) = (false, self.m.parts(of).to_vec());
                        let any = self.m.var(w.bound as usize, Val::NONE);
                        all.truncate(all.len() - xs.len());
                        let each = xs.into_iter().zip(ys).all(|(x, y)| {
                            let near = self.found_by_nodes(w, [&[y], &[x]], false);
                            let (leads, found) =
                                near.unwrap_or_else(|| self.leads_if(w, [&[y], &[x]], true));
                            down |= leads == Leads::Down;
                            all.push(match leads {
                                Leads::Down if w.own.contains(&found[0]) => any,
                                Leads::Down => found[0],
                                _ => y,
                            });
                            leads != Leads::Aside
                        });
                        each && down && {
                            let (kind, aux) = (self.m.kind(of), self.m.aux(of));
                            let own = of.flags() & (SYM | META);
                            found.push(self.m.make(kind, of.tag(), aux, own, all));
                            w.made.extend(found.last().filter(|&&made| made != it));
                            true
                        }
                    }
            })
        });
        match sought.is_empty() {
            true => (Leads::Down, found),
            false => (Leads::Aside, found),
        }
    }
}
