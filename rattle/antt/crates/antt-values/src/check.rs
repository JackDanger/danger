// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules: introductions are checked, eliminations inferred. A text is taken to be of the grammar of raw terms: a place
//! for a dimension or a cofibration holds one, and a reference has its levels; where it is not, the code may panic.
//!
//! A premise under a hypothesis runs once for each clause that can hold, with its solution put into all that is in hand.

use crate::bitset::BitSet;
use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{DataId, Extension, RecId};
use crate::hash::Set;
use crate::level::MAX_WRITTEN;
use crate::limit::{No, Res, want};
use crate::machine::Machine;
use crate::term::{self, Binder, Labels, Level, Name, Node, Tm};
use crate::value::*;
use crate::{scope, view};

/// A context. Its entries lie on a stack: to extend a context ends every longer one that was made from it.
#[derive(Clone, Copy)]
struct Cx {
    /// the values; level parameters stand for themselves
    env: Env,
    /// of the types and values of its entries, as they were bound
    flags: u64,
    /// names the hypotheses that were put into it, which left the entries below `changed` as they were
    faces: Val,
    changed: usize,
}

/// A variable's type, and a word that names the context up to it as it was bound.
#[derive(Clone, Copy)]
pub struct Entry {
    ty: Val,
    name: Val,
}

/// What tells the premise that a refusal comes of from the others of its rule, for words.
#[derive(Clone, Copy)]
pub struct RefusedBy {
    /// of an application: how many arguments lie behind the part that is refused; of a λ: how many stand over it
    pub behind: u32,
    /// the face of a tube or side that differs from the cap, and `Tm(0)`; or the later and the earlier of two that overlap
    pub faces: [Tm; 2],
    /// a pretype that stands for a term, and its depth
    pub pretype: Option<(Tm, u32)>,
    /// the premise is one of the type that the text carries
    pub carried: bool,
    /// of a λ under `behind` others: the domain that asks for another binder
    pub domain: Val,
    /// two parts of a system of types, by their numbers, whose sorts differ: each a level, or none for a pretype
    pub sorts: Option<[(usize, Option<Level>); 2]>,
    /// the line of a formal coercion at a new dimension, and where it begins
    line: [Val; 2],
    /// the depth at which the two sides were compared, and their type if they are no types
    pub compared: (u32, Val),
    /// the type at which a constructor has other indices
    pub at: Val,
}

impl RefusedBy {
    pub(crate) const NOTHING: RefusedBy = RefusedBy {
        behind: 0,
        faces: [Tm(0); 2],
        pretype: None,
        carried: false,
        domain: Val::NONE,
        sorts: None,
        line: [Val::NONE; 2],
        compared: (0, Val::NONE),
        at: Val::NONE,
    };
}

/// What stands where a type stands: a type in a universe, a pretype, or one of 𝕀, 𝔽 and [φ].
#[derive(Clone, Copy, PartialEq)]
enum Sort {
    Kan(Level),
    Pre,
    Binder,
}

/// A judgment on a smaller text is not remembered.
const WORTH: u8 = 6;
/// One that has cost so much is found again until the task ends.
const DEAR: u64 = 1 << 14;
const MISMATCH: &str = "TypeMismatch";
const BOUNDARY: &str = "BoundaryMismatch";
const NO_TYPE: No = No("ExpectedType");

/// For each entry of a telescope, whether a later one names it, or a text after them. `free`: the variables of a text.
pub(crate) fn named_later(
    tele: &[Tm],
    after: &[Tm],
    mut free: impl FnMut(Tm) -> BitSet,
) -> Vec<bool> {
    let mut named = vec![false; tele.len()];
    let after = after.iter().map(|t| (tele.len(), t));
    for (k, &t) in tele.iter().enumerate().chain(after) {
        (free(t).iter().take_while(|&x| x < k)).for_each(|x| named[k - 1 - x] = true);
    }
    named
}

/// The binder that a Π's domain asks of a λ.
pub(crate) fn binder_for(terms: &term::Terms, dom: Tm) -> Binder {
    match terms.node(dom) {
        Node::Interval => Binder::Dim,
        Node::CofSort => Binder::Cof,
        Node::PrfSort(phi) => Binder::Proof(phi),
        _ => Binder::Term,
    }
}

const EMPTY: Cx = Cx {
    env: Env {
        top: 0,
        lv: Lenv::NONE,
    },
    flags: 0,
    faces: Val::NONE,
    changed: usize::MAX,
};

impl<'h> Machine<'h> {
    /// The rule in a context of the elaborator's, of which only what differs from the last one is laid.
    fn laid_in<T>(&mut self, cx: scope::Cx, rule: impl FnOnce(&mut Self, Cx) -> Res<T>) -> Res<T> {
        let [env, tys] = std::mem::replace(&mut self.checked_in, [Val::NONE; 2]);
        (self.refused, self.refused_at) = ((Tm(0), cx.depth, [Val::NONE; 2]), (0, Val::NONE));
        self.refused_within.clear();
        self.refused_after.clear();
        self.refused_by = RefusedBy::NOTHING;
        let same = [(env, cx.env.list), (tys, cx.tys)].map(|(a, b)| self.count(self.common(a, b)));
        let from = same[0].min(same[1]);
        let mut inner = Cx {
            env: Env {
                top: from as usize,
                lv: cx.env.lv,
            },
            flags: (self.cut(env, from).flags()) | self.cut(tys, from).flags(),
            ..EMPTY
        };
        let [values, types] = [cx.env.list, cx.tys].map(|it| self.entries_from(it, from));
        for (v, ty) in values.into_iter().zip(types) {
            let proof = self.kind_of(ty) == Some(Kind::ProofSort);
            inner = self.ck_define(inner, if proof { Val::STAR } else { ty }, v);
        }
        self.slot(usize::MAX).set(cx.env.list.0);
        let (mark, answer) = (self.sp, rule(self, inner));
        self.sp = mark;
        let answer = answer?;
        self.checked_in = [cx.env.list, cx.tys];
        Ok(answer)
    }

    /// The kernel's rules on a term of this context, in which blanks count as constants of their types.
    pub fn check_in(&mut self, cx: scope::Cx, t: Tm, ty: Val) -> Res {
        self.laid_in(cx, |m, cx| m.check(cx, t, ty))
    }

    pub fn infer_in(&mut self, cx: scope::Cx, t: Tm) -> Res<Val> {
        self.laid_in(cx, |m, cx| m.infer(cx, t))
    }

    pub fn sort_in(&mut self, cx: scope::Cx, t: Tm) -> Res<view::Sort> {
        Ok(match self.laid_in(cx, |m, cx| m.ck_sort_of(cx, t))? {
            Sort::Kan(l) => view::Sort::Kan(l),
            Sort::Pre => view::Sort::Pre,
            Sort::Binder => view::Sort::Binder,
        })
    }

    fn ck_define(&mut self, cx: Cx, ty: Val, value: Val) -> Cx {
        self.entries.truncate(cx.env.top);
        let below = self.entries.last().map_or(Val::NONE, |e| e.name);
        let name = self.mk(Kind::Entry, 0, [below, ty, value]);
        let flags = cx.flags | ty.flags() | value.flags();
        self.entries.push(Entry { ty, name });
        self.cp = cx.env.top;
        let env = self.cx_bind(cx.env, value);
        Cx { env, flags, ..cx }
    }

    /// One more variable of this type or binder sort.
    fn ck_assume(&mut self, cx: Cx, ty: Val) -> (Cx, Val) {
        let x = match ty {
            Val::INTERVAL => Val::dim(cx.env.top as u32),
            Val::COF_SORT => Val::cof_var(cx.env.top as u32),
            Val::STAR => ty,
            _ => self.var(cx.env.top, ty),
        };
        (self.ck_define(cx, ty, x), x)
    }

    fn assume_dims(&mut self, cx: Cx, n: u32) -> Cx {
        (0..n).fold(cx, |cx, _| self.ck_assume(cx, Val::INTERVAL).0)
    }

    fn type_of_index(&self, cx: Cx, ix: u32) -> Val {
        self.entries[cx.env.top - 1 - ix as usize].ty
    }

    /// The premise under the hypothesis φ. It reads of the context only what these texts name, each under no more
    /// variables or, if marked, one; and it uses the context that it is handed, not `cx`.
    fn ck_under(
        &mut self,
        cx: Cx,
        phi: Val,
        reads: &[(Tm, bool)],
        mut premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
    ) -> Res {
        let (terms, top, clauses) = (self.terms, cx.env.top, self.clauses(phi));
        let wide = |&(t, bound): &(Tm, bool)| match terms.flags(t) & term::FUZZY {
            0 => 0,
            _ => terms.loose(t) as usize - usize::from(bound),
        };
        let all_from = top - reads.iter().map(wide).max().unwrap_or(0);
        let exact = reads
            .iter()
            .filter(|read| wide(read) == 0 && phi != Val::TOP);
        let exact = exact.flat_map(|&(t, bound)| self.free(t, bound).map(|x| top - 1 - x as usize));
        let mut named = Vec::from_iter(exact.filter(|&k| k < all_from));
        named.sort_unstable();
        named.dedup();
        for s in clauses {
            // the entries that it changes are changed in place, and put back if the premise holds; after a refusal
            // they stay, for `refused_in`
            let mut old = Vec::new();
            self.meter.tick((named.len() + top - all_from) as u64 / 4);
            for k in named.iter().copied().chain(all_from..top) {
                let was = [self.entries[k].ty, Val(self.slot(k).get())];
                if (was[0].flags() | was[1].flags()) & s.dom == 0 {
                    continue;
                }
                let [ty, value] = was.map(|v| self.subst_later(v, s));
                if [ty, value] != was {
                    old.push((k, was));
                    self.entries[k].ty = ty;
                    self.slot(k).set(value.0);
                }
            }
            let mut inner = cx;
            inner.env.lv = self.subst_lv(cx.env.lv, s);
            if let Some(&(first, _)) = old.first() {
                inner.faces = self.mk(Kind::Entry, 1, [cx.faces, s.word, Val::nat(top as u64)]);
                inner.changed = first.min(cx.changed);
            }
            let root = Val(self.slot(usize::MAX).get());
            let moved = self.subst(root, s);
            self.slot(usize::MAX).set(moved.0);
            premise(self, inner, s)?;
            self.slot(usize::MAX).set(root.0);
            for (k, [ty, value]) in old {
                self.entries[k].ty = ty;
                self.slot(k).set(value.0);
            }
        }
        Ok(())
    }

    /// The premise under the hypothesis that is written φ.
    fn under_text(
        &mut self,
        cx: Cx,
        phi: Tm,
        reads: &[(Tm, bool)],
        premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
    ) -> Res {
        let phi = self.atomic(cx.env, phi);
        self.ck_under(cx, phi, reads, premise)
    }

    /// The premise for every two rows, where the faces in their first places both hold. It reads the rows' other
    /// places, of which the second is `bound` or not, and `more`.
    fn overlaps<const N: usize>(
        &mut self,
        cx: Cx,
        rows: &[[Tm; N]],
        (bound, more): (bool, Tm),
        mut premise: impl FnMut(&mut Self, Cx, Subst, [Tm; N], [Tm; N]) -> Res,
    ) -> Res {
        let faces = Vec::from_iter(rows.iter().map(|row| self.atomic(cx.env, row[0])));
        for k in 0..rows.len() {
            for j in 0..k {
                self.tick();
                let both = self.cof_and(faces[k], faces[j]);
                let [a, b] =
                    [k, j].map(|k| [(rows[k][1], bound), (rows[k][N - 1], bound && N == 2)]);
                let reads = [a[0], a[1], b[0], b[1], (more, false)];
                let held = self.ck_under(cx, both, &reads, |m, cx, s| {
                    premise(m, cx, s, rows[k], rows[j])
                });
                self.notes(held, |it| it.faces = [rows[k][0], rows[j][0]])?;
            }
        }
        Ok(())
    }

    /// The line that is part `body` of the form `t`, with its name where values are read.
    fn line_of_form(&mut self, cx: Cx, t: Tm, body: Tm) -> Val {
        match self.names_lines {
            true => self.line_of(cx.env, t, body),
            false => self.line(cx.env, body),
        }
    }

    /// The value of a text that stands under one more variable.
    fn eval_at(&mut self, cx: Cx, t: Tm, x: Val) -> Val {
        let line = self.line(cx.env, t);
        self.app(line, x)
    }

    fn agrees(&mut self, cx: Cx, [ty, a, b]: [Val; 3], kind: &'static str) -> Res {
        let held = want(self.conv(cx.env.top, ty, a, b), kind);
        held.inspect_err(|_| (self.refused.2, self.refused_at) = ([a, b], (cx.env.top as u32, ty)))
    }

    /// If the refusal comes up here, and no text further in is blamed for it.
    #[inline(always)]
    fn notes<T>(&mut self, answer: Res<T>, note: impl FnOnce(&mut RefusedBy)) -> Res<T> {
        if answer.is_err() && self.refused.0 == Tm(0) {
            note(&mut self.refused_by);
        }
        answer
    }

    /// If the refusal has come out of `t`, which stands behind these texts. (Dimensions and faces of a form do not count.)
    #[inline(always)]
    fn stands_behind<'t, T>(
        &mut self,
        before: impl IntoIterator<Item = &'t Tm>,
        t: Tm,
        answer: Res<T>,
    ) -> Res<T> {
        if answer.is_err() {
            let equal = before.into_iter().filter(|it| **it == t);
            (self.refused_after).push((self.refused_within.len(), equal.count()));
        }
        answer
    }

    /// `check` of a text that stands behind these.
    #[inline(always)]
    fn check_behind<'t>(
        &mut self,
        before: impl IntoIterator<Item = &'t Tm>,
        cx: Cx,
        t: Tm,
        ty: Val,
    ) -> Res {
        let fits = self.check(cx, t, ty);
        self.stands_behind(before, t, fits)
    }

    pub fn refused_by(&self) -> RefusedBy {
        RefusedBy {
            compared: self.refused_at,
            ..self.refused_by
        }
    }

    /// Of a constructor that was refused for its indices: the first that differs, by its number, as it is built and as it is asked.
    pub fn index_that_differs(&mut self) -> Option<(usize, [Val; 2])> {
        let (ty, mark) = (self.refused_by.at.some()?, self.sp);
        let (data, parts) = (self.data(DataId(self.aux(ty))), self.parts(ty));
        let tele = &data.sorts[parts.get(1).as_nat()? as usize].indices;
        let [built, asked] = self.refused.2.map(|it| self.parts(it));
        let differs = (0..tele.len()).find(|&k| {
            let params = parts.from(2).to(data.params.len());
            let env = self.frame(Lenv::of(parts.get(0)), params.iter());
            let depth = self.refused.1 as usize;
            let same = self.conv_tele(depth, env, &tele[..=k], built, asked);
            self.sp = mark;
            !same
        });
        differs.map(|k| (k, [built.get(k), asked.get(k)]))
    }

    /// Of a formal coercion that was refused for its parameters: the number of the first that varies.
    pub fn parameter_that_varies(&mut self) -> Option<usize> {
        let ([generic, start], mark) = (self.refused_by.line, self.sp);
        let params = &self.data(DataId(self.aux(generic.some()?))).params;
        let [all, start] = [generic, start].map(|it| self.parts(it));
        (0..params.len()).find(|&k| {
            let env = self.frame(Lenv::of(all.get(0)), []);
            let depth = self.refused.1 as usize + 1;
            let same = self.conv_tele(depth, env, &params[..=k], all.from(2), start.from(2));
            self.sp = mark;
            !same
        })
    }

    /// A refusal shows this type.
    fn shows<T>(&mut self, ty: Val, answer: Res<T>) -> Res<T> {
        answer.inspect_err(|_| self.refused.2[0] = ty)
    }

    /// The context in which what the last refusal shows can be read back, which extends that of the refused text; and that
    /// text's type, if it is no type.
    pub fn refused_in(&mut self) -> (scope::Cx, Val) {
        let depth = self.refused.1.max(self.refused_at.0) as usize;
        let types = Vec::from_iter(self.entries[..depth].iter().map(|it| it.ty));
        let empty = scope::Cx::empty(Lenv::NONE);
        (
            (types.into_iter()).fold(empty, |cx, ty| self.assume(cx, ty).0),
            self.refused_at.1,
        )
    }

    /// The values of the context that was handed in, under the faces around the last refusal.
    pub fn refused_under(&self) -> Val {
        Val(self.slot(usize::MAX).get())
    }

    /// The first text at which a refusal comes up is the one that is refused.
    #[inline(always)]
    fn blames<T>(&mut self, cx: Cx, t: Tm, ty: Val, answer: Res<T>) -> Res<T> {
        if answer.is_err() {
            self.refused_within.push((t, cx.env.top as u32));
        }
        if answer.is_err() && self.refused.0 == Tm(0) {
            (self.refused.0, self.refused.1) = (t, cx.env.top as u32);
            self.refused.2[0] = self.refused.2[0].some().unwrap_or(ty);
        }
        answer
    }

    fn agree(&mut self, cx: Cx, ty: Val, a: Tm, b: Tm) -> Res {
        let (a, b) = (self.eval(cx.env, a), self.eval(cx.env, b));
        self.agrees(cx, [ty, a, b], BOUNDARY)
    }

    /// The judgment on `t` in this context, as an object whose cell keeps the answer. It is named by the context up to the
    /// innermost variable that the text may name, the hypotheses if they changed an entry there, the expected type or a
    /// mark of the mode, and the symbols that hold if the text reads them.
    fn asked(&mut self, cx: Cx, t: Tm, mode: Val) -> Val {
        let (name, faces) = match self.terms.mask(t) {
            0 => (Val::NONE, Val::NONE),
            mask => {
                let last = cx.env.top - 1 - mask.trailing_zeros() as usize;
                (
                    self.entries[last].name,
                    if last < cx.changed {
                        Val::NONE
                    } else {
                        cx.faces
                    },
                )
            }
        };
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).word();
        self.mk(Kind::Asked, t.0, [name, faces, mode, held])
    }

    /// The cell of this judgment. In a tactic's task, an answer found while two elements of an empty type count as equal has its own cell,
    /// so that a check by spelling doesn't take it.
    fn apart(&mut self, asked: Val) -> Val {
        let with_eta = self.by_identity && !self.reads_empty_types && self.has_met_an_empty_type();
        if !with_eta || self.cell(asked) != Val::NONE {
            return asked;
        }
        let [a, b, c, d] = [0, 1, 2, 3].map(|k| self.part(asked, k));
        self.mk(Kind::Asked, self.aux(asked), [a, b, c, d, Val::STAR])
    }

    /// The rule's answer, once for each judgment.
    #[inline(always)]
    fn once(
        &mut self,
        cx: Cx,
        t: Tm,
        mode: Val,
        rule: impl FnOnce(&mut Self) -> Res<Val>,
    ) -> Res<Val> {
        self.tick();
        if self.terms.weight(t) < WORTH {
            let answer = rule(self);
            return self.blames(cx, t, mode, answer);
        }
        let spelled = self.asked(cx, t, mode);
        let mut asked = self.apart(spelled);
        if self.cell(asked) == Val::NONE {
            let before = self.meter.spent();
            let answer = rule(self);
            let answer = self.blames(cx, t, mode, answer)?;
            asked = self.apart(spelled);
            self.set_cell(asked, answer);
            if self.meter.spent() >= before + DEAR {
                self.keep(asked);
            }
        }
        Ok(self.cell(asked))
    }

    /// The level of the types so far (`Some(None)`: there is none yet) with one more. `None`: one of them is no Kan type.
    fn with_level(&mut self, so_far: Option<Option<Level>>, more: Sort) -> Option<Option<Level>> {
        match (so_far?, more) {
            (None, Sort::Kan(l)) => Some(Some(l)),
            (Some(k), Sort::Kan(l)) => Some(Some(self.terms.build(&mut self.pen).level_max(k, l))),
            _ => None,
        }
    }

    fn ck_sort_of(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        self.meter.probe();
        let form = |m: &mut Self| match m.sort_of_form(cx, t)? {
            Sort::Kan(l) => Ok(m.universe_at(l)),
            _ => Ok(Val::STAR),
        };
        let answer = match self.terms.node(t) {
            Node::Interval | Node::CofSort | Node::PrfSort(_) => return Ok(Sort::Binder),
            Node::Moved(inner, at) => {
                let t = self.instantiate(inner, at);
                return self.ck_sort_of(cx, t);
            }
            Node::Pi(..) | Node::Sub(..) | Node::Sys(_) | Node::Let(..) => {
                self.once(cx, t, Val::STAR, form)?
            }
            _ => {
                let ty = self.infer(cx, t)?;
                self.former(ty)
            }
        };
        match answer.as_imm() {
            Some((Imm::Type, l)) => Ok(Sort::Kan(self.solved_level(Level(l)))),
            Some((Imm::Star, _)) => Ok(Sort::Pre),
            _ => self.blames(cx, t, answer, Err(NO_TYPE)),
        }
    }

    fn sort_of_form(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        match self.terms.node(t) {
            Node::Pi(a, b) => {
                if let Node::PrfSort(phi) = self.terms.node(a) {
                    self.under_text(cx, phi, &[(b, true)], |m, cx, _| {
                        let (cx, _) = m.ck_assume(cx, Val::STAR);
                        m.type_or_pretype(cx, b).map(drop)
                    })?;
                    return Ok(Sort::Pre);
                }
                // down the telescope, as far as a hypothesis or a closed rest
                let (mut cx, mut t, mut level) = (cx, t, Some(None));
                while let Node::Pi(a, b) = self.terms.node(t)
                    && !matches!(self.terms.node(a), Node::PrfSort(_))
                {
                    let dom = self.ck_sort_of(cx, a)?;
                    level = self.with_level(level, dom);
                    let a = self.eval(cx.env, a);
                    (cx, t) = (self.ck_assume(cx, a).0, b);
                    if self.terms.loose(t) == 0 {
                        break;
                    }
                }
                let cod = self.type_or_pretype(cx, t)?;
                Ok(self
                    .with_level(level, cod)
                    .flatten()
                    .map_or(Sort::Pre, Sort::Kan))
            }
            Node::Sub(a, phi, u) => {
                self.type_or_pretype(cx, a)?;
                self.under_text(cx, phi, &[(t, false)], |m, cx, _| {
                    let of = m.eval(cx.env, a);
                    m.check_behind([&a], cx, u, of)
                })?;
                Ok(Sort::Pre)
            }
            Node::Let(a, x, body) => {
                let cx = self.let_bound(cx, a, x)?;
                self.type_or_pretype(cx, body)
            }
            Node::Sys(faces) => {
                self.covered(cx, faces)?;
                let mut sort = None;
                let told = |(k, it)| (k, if let Sort::Kan(l) = it { Some(l) } else { None });
                for (k, &[phi, a]) in faces.iter().enumerate() {
                    let mut own = None;
                    self.under_text(cx, phi, &[(a, false)], |m, cx, _| {
                        let this = m.type_or_pretype(cx, a);
                        let this = m.stands_behind(faces[..k].iter().map(|it| &it[1]), a, this)?;
                        let first = *own.get_or_insert(this);
                        let one = want(first == this, NO_TYPE.0);
                        m.notes(one, |it| it.sorts = Some([(k, first), (k, this)].map(told)))
                    })?;
                    for &[psi, b] in &faces[..k] {
                        self.tick();
                        let both = [phi, psi].map(|t| self.atomic(cx.env, t));
                        let both = self.cof_and(both[0], both[1]);
                        let held =
                            self.ck_under(cx, both, &[(a, false), (b, false)], |m, cx, _| {
                                let (a, b) = (m.eval(cx.env, a), m.eval(cx.env, b));
                                m.agrees(cx, [Val::NONE, a, b], BOUNDARY)
                            });
                        self.notes(held, |it| it.faces = [phi, psi])?;
                    }
                    if let (Some(first @ (_, its)), Some(own)) = (sort, own) {
                        let one = want(own == its, NO_TYPE.0);
                        self.notes(one, |it| it.sorts = Some([first, (k, own)].map(told)))?;
                    }
                    sort = sort.or(own.map(|it| (k, it)));
                }
                Ok(sort.expect("a face that holds has a clause").1)
            }
            _ => unreachable!(),
        }
    }

    fn type_or_pretype(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        let sort = self.ck_sort_of(cx, t)?;
        self.blames(
            cx,
            t,
            Val::STAR,
            want(sort != Sort::Binder, NO_TYPE.0).map(|()| sort),
        )
    }

    fn kan_type(&mut self, cx: Cx, t: Tm) -> Res<Level> {
        match self.ck_sort_of(cx, t)? {
            Sort::Kan(l) => Ok(l),
            _ => self.blames(cx, t, Val::STAR, Err(NO_TYPE)),
        }
    }

    /// A Kan type for `coe` or `hcom`; the refusal is `NotKan`.
    fn kan_operand(&mut self, cx: Cx, t: Tm) -> Res {
        match self.kan_type(cx, t) {
            Err(NO_TYPE) => Err(No("NotKan")),
            found => found.map(drop),
        }
    }

    fn let_bound(&mut self, cx: Cx, a: Tm, x: Tm) -> Res<Cx> {
        self.type_or_pretype(cx, a)?;
        let (text, a) = (a, self.eval(cx.env, a));
        self.check_behind([&text], cx, x, a)?;
        let x = self.later(cx.env, x);
        Ok(self.ck_define(cx, a, x))
    }

    /// The closed type of a declared constant, and what it is read under.
    fn constant(&mut self, cx: Cx, t: Tm) -> Option<(Lenv, Tm)> {
        let info = |m: &Self, d| m.data(d).info();
        let (levels, ty) = match self.terms.node(t) {
            Node::Def(d, ls) => (ls, self.type_text(d)),
            Node::Data(d, sort, ls) => (ls, info(self, d).sorts[sort as usize].former_ty),
            Node::Elim(d, sort, ls, ..) => (ls, self.elim_type(d, sort)),
            Node::Record(r, ls) => (ls, self.record(r).derived.get()?.former_ty),
            Node::PathCon(c, ls) => {
                let c = self.con_ref(c);
                (ls, info(self, c.data).cons[c.at as usize].path.as_ref()?.ty)
            }
            _ => return None,
        };
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).held();
        Some((Lenv::new(levels, held), ty))
    }

    /// The levels at which the term names a constant can be written.
    pub fn small_levels(&self, t: Tm) -> Res {
        let all = (self.terms.levels_at(t)).map_or(&[][..], |it| self.terms.levels(it));
        let small = |&l: &Level| self.terms.level_constant(l) <= MAX_WRITTEN;
        want(all.iter().all(small), "LevelTooLarge")
    }

    fn infer(&mut self, cx: Cx, t: Tm) -> Res<Val> {
        self.meter.probe();
        match self.terms.node(t) {
            Node::Var(ix) => {
                let ty = self.type_of_index(cx, ix);
                let term = !matches!(ty, Val::INTERVAL | Val::COF_SORT | Val::STAR);
                self.blames(
                    cx,
                    t,
                    Val::NONE,
                    want(term, "ExpectedDimension").map(|()| ty),
                )
            }
            Node::App(f, args) => self.once(cx, t, Val::NONE, |m| m.infer_app(cx, f, args)),
            Node::Pi(..) => match self.ck_sort_of(cx, t)? {
                Sort::Kan(l) => Ok(self.universe_at(l)),
                _ => self.notes(Err(No(MISMATCH)), |it| {
                    it.pretype = Some((t, cx.env.top as u32))
                }),
            },
            _ => self.once(cx, t, Val::NONE, |m| m.infer_other(cx, t)),
        }
    }

    /// A Π type laid open on the stack.
    fn open_pi(&mut self, ty: Val) -> Res<(Env, Tm)> {
        let ty = self.former(ty);
        self.shows(ty, want(ty.tag() == Tag::Pi, "ExpectedFunction"))?;
        Ok(self.enter(ty))
    }

    fn infer_app(&mut self, cx: Cx, f: Tm, args: &'h [Tm]) -> Res<Val> {
        let mark = self.sp;
        self.small_levels(f)?;
        let (mut env, mut ty) = match self.constant(cx, f) {
            Some((lv, ty)) => (self.frame(lv, []), ty),
            None => {
                let ty = self.infer(cx, f)?;
                let opened = self.open_pi(ty);
                self.notes(opened, |it| it.behind = args.len() as u32)?
            }
        };
        for (k, &a) in args.iter().enumerate() {
            let behind = (args.len() - k) as u32;
            let (dom, cod) = loop {
                if let Node::Pi(dom, cod) = self.terms.node(ty) {
                    break (dom, cod);
                }
                let more = self.eval(env, ty);
                self.sp = mark;
                let opened = self.open_pi(more);
                (env, ty) = self.notes(opened, |it| it.behind = behind)?;
            };
            // (a blank is given nothing for what has died around it)
            if !matches!((self.node(f), self.node(a)), (Node::Blank(_), Node::Star)) {
                let fits = self.argument(cx, a, env, dom);
                let fits = self.stands_behind([&f].into_iter().chain(&args[..k]), a, fits);
                self.notes(fits, |it| it.behind = behind - 1)?;
            }
            let named = self.terms.mask(cod) & 1 == 1;
            let a = if named {
                self.later(cx.env, a)
            } else {
                Val::NONE
            };
            (env, ty) = (self.bind(env, a), cod);
        }
        let ty = self.eval(env, ty);
        self.sp = mark;
        Ok(ty)
    }

    /// An argument at the domain that is written `dom` in `env`.
    #[inline(always)]
    fn argument(&mut self, cx: Cx, a: Tm, env: Env, dom: Tm) -> Res {
        use Node::*;
        let of = |sort| matches!(self.terms.node(a), Var(ix) if self.type_of_index(cx, ix) == sort);
        let dom = match self.terms.node(dom) {
            Var(x) => self.fetch(env, x),
            Interval => {
                let end = matches!(self.terms.node(a), Zero | One);
                let held = want(end || of(Val::INTERVAL), "ExpectedDimension");
                return self.blames(cx, a, Val::INTERVAL, held);
            }
            CofSort => {
                let former = matches!(
                    self.terms.node(a),
                    Eq(..) | And(..) | Or(..) | Top | Bot | Sym(_)
                );
                let held = want(former || of(Val::COF_SORT), "ExpectedCofibration");
                return self.blames(cx, a, Val::COF_SORT, held);
            }
            PrfSort(phi) => {
                let star = want(matches!(self.terms.node(a), Star), MISMATCH);
                self.blames(cx, a, Val::INTERVAL, star)?;
                return want(self.atomic(env, phi) == Val::TOP, "CofibrationNotEntailed");
            }
            _ => self.eval(env, dom),
        };
        self.check(cx, a, dom)
    }

    /// A record type's fields laid open on the stack.
    pub(crate) fn open_record(&mut self, ty: Val) -> Res<(Env, Labels, &'h [Tm])> {
        let ty = self.former(ty);
        match self.kind_of(ty) {
            Some(Kind::RecTy) => {
                let (env, t) = self.enter(ty);
                let Node::RecTy(labels, fields) = self.terms.node(t) else {
                    unreachable!()
                };
                Ok((env, labels, fields))
            }
            Some(Kind::Record) => {
                let (record, parts) = (self.record(RecId(self.aux(ty))), self.parts(ty));
                let env = self.frame(Lenv::of(parts.get(0)), parts.from(1).iter());
                Ok((env, record.labels, &record.fields))
            }
            _ => Err(No("ExpectedRecord")),
        }
    }

    fn infer_proj(&mut self, cx: Cx, r: Tm, label: Name) -> Res<Val> {
        let (ty, mark) = (self.infer(cx, r)?, self.sp);
        let opened = self.open_record(ty);
        let labels = self.shows(ty, opened)?.1;
        self.sp = mark;
        let (ty, labels) = (self.force(ty), self.terms.labels(labels));
        let k = labels.iter().position(|&l| l == label);
        let (k, mut record) = (self.shows(ty, k.ok_or(No("UnknownField")))?, Val::NONE);
        self.meter.tick(k as u64 / 16);
        Ok(self.entry_type(ty, FIELDS, k, |m, j| {
            if record == Val::NONE {
                record = m.eval(cx.env, r);
            }
            m.proj(record, labels[j])
        }))
    }

    fn infer_other(&mut self, cx: Cx, t: Tm) -> Res<Val> {
        let bound = |m: &mut Self, x| {
            let sort = m.literal_sort(x).expect("a literal of a bound sort");
            let sym = m.sym(sort.0);
            let (lv, own) = (Self::trim(cx.env.lv, sym), if sym == 0 { 0 } else { SYM });
            m.make(Kind::Data, Tag::Data, sort.0, own, [lv.word(), Val::nat(0)])
        };
        Ok(match self.terms.node(t) {
            Node::Proj(r, label) => self.infer_proj(cx, r, label)?,
            Node::Type(l) => {
                want(self.terms.level_constant(l) <= MAX_WRITTEN, "LevelTooLarge")?;
                let l = self.level_succ(l);
                self.universe_at(l)
            }
            Node::Blank(id) => {
                let at = self.place_in(cx.env, t);
                (self.blank_type_at(id, at).some()).ok_or(No("CannotInfer"))?
            }
            Node::Both(first, _) => self.infer(cx, first)?,
            Node::Moved(inner, at) => {
                let t = self.instantiate(inner, at);
                self.infer(cx, t)?
            }
            Node::Nat(_) | Node::Big(_) => bound(self, Extension::Nat),
            Node::Char(_) => bound(self, Extension::Char),
            Node::Str(_) => bound(self, Extension::String),
            Node::Let(a, x, body) => {
                let cx = self.let_bound(cx, a, x)?;
                self.infer(cx, body)?
            }
            Node::The(a, x) => {
                self.type_or_pretype(cx, a)?;
                let (text, a) = (a, self.eval(cx.env, a));
                self.check_behind([&text], cx, x, a)?;
                a
            }
            Node::RecTy(labels, fields) => {
                let names = self.terms.labels(labels);
                let count = |_: &mut _| Set::from_iter(names).len() as u32;
                let distinct = (self.terms.build(&mut self.pen)).again([7, labels.0, 0], count);
                want(distinct as usize == names.len(), "InvalidRecordType")?;
                let (mut cx, mut level) = (cx, self.terms.build(&mut self.pen).level_nat(0));
                for &a in fields {
                    let l = self.kan_type(cx, a)?;
                    level = self.terms.build(&mut self.pen).level_max(level, l);
                    let a = self.eval(cx.env, a);
                    cx = self.ck_assume(cx, a).0;
                }
                self.universe_at(level)
            }
            _ => match self.small_levels(t).map(|()| self.constant(cx, t))? {
                Some((lv, ty)) => self.closed(lv, ty),
                None => self.infer_cube(cx, t)?,
            },
        })
    }

    fn check(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
        self.meter.probe();
        use Node::*;
        let found = match self.terms.node(t) {
            Var(ix) if self.type_of_index(cx, ix) == ty => return Ok(()),
            Both(first, _) => return self.check(cx, first, ty),
            Moved(inner, at) => {
                let t = self.instantiate(inner, at);
                return self.check(cx, t, ty);
            }
            Lam(..) | Let(..) | Con(..) | Rec(..) | ExtLam(_) | InS(_) | Sys(_) | VIn(_)
            | Box(..) => {
                let rule = |m: &mut Self| m.check_form(cx, t, ty).map(|()| Val::STAR);
                return self.once(cx, t, ty, rule).map(drop);
            }
            _ => self.infer(cx, t)?,
        };
        let held = self.agrees(cx, [Val::NONE, found, ty], MISMATCH);
        self.blames(cx, t, Val::NONE, held)
    }

    fn check_form(&mut self, mut cx: Cx, mut t: Tm, ty: Val) -> Res {
        let mark = self.sp;
        match self.terms.node(t) {
            Node::Lam(Binder::Proof(written), body) => {
                let ty = self.former(ty);
                want(ty.tag() == Tag::Pi, "ExpectedFunction")?;
                let dom = self.pi_dom(ty);
                want(
                    self.kind_of(dom) == Some(Kind::ProofSort),
                    "ExpectedFunction",
                )?;
                let written = self.atomic(cx.env, written);
                want(self.equivalent(written, self.part(dom, 0)), MISMATCH)?;
                self.ck_under(cx, written, &[(body, true)], |m, cx, s| {
                    let ty = m.subst(ty, s);
                    let (cod, cx) = (m.pi_cod(ty, Val::STAR), m.ck_assume(cx, Val::STAR).0);
                    m.check(cx, body, cod)
                })
            }
            Node::Lam(..) => {
                let ((mut env, mut pi), outer) = (self.open_pi(ty)?, cx.env.top);
                while let (Node::Lam(binder, body), Node::Pi(dom, cod)) =
                    (self.terms.node(t), self.terms.node(pi))
                {
                    if let Binder::Proof(_) = binder {
                        break;
                    }
                    let fits = want(binder == binder_for(self.terms, dom), "ExpectedFunction");
                    let (dom, behind) = (self.eval(env, dom), cx.env.top - outer);
                    self.notes(fits, |it| (it.domain, it.behind) = (dom, behind as u32))?;
                    let (inner, x) = self.ck_assume(cx, dom);
                    (cx, env, t, pi) = (inner, self.bind(env, x), body, cod);
                }
                let cod = self.eval(env, pi);
                self.sp = mark;
                self.check(cx, t, cod)
            }
            Node::Let(..) => {
                while let Node::Let(a, x, body) = self.terms.node(t) {
                    (cx, t) = (self.let_bound(cx, a, x)?, body);
                }
                self.check(cx, t, ty)
            }
            Node::Rec(labels, fields) => {
                let (env, own, tele) = self.open_record(ty)?;
                want(labels == own, "FieldMismatch")?;
                // (the frame is given up before the last field, in which records may nest)
                let (named, n) = (self.named_later(tele), tele.len().saturating_sub(1));
                let env = self.tuple(cx, &fields[..n], env, &tele[..n], &named)?;
                let last = tele.last().map(|&a| self.eval(env, a));
                self.sp = mark;
                last.map_or(Ok(()), |a| {
                    self.check_behind(&fields[..n], cx, fields[n], a)
                })
            }
            Node::Con(c, fields) => {
                let (ty, con) = (self.former(ty), self.con_ref(c));
                want(
                    ty.tag() == Tag::Data && self.aux(ty) == con.data.0,
                    "ExpectedDataType",
                )?;
                let (data, parts) = (self.data(con.data), self.parts(ty));
                let (sort, lv) = (data.cons[con.at as usize].sort, Lenv::of(parts.get(0)));
                want(parts.get(1) == Val::nat(sort.into()), "ExpectedDataType")?;
                let info = &data.info().cons[con.at as usize];
                let (params, indices) = (
                    parts.from(2).to(data.params.len()),
                    parts.from(2 + data.params.len()),
                );
                let env = self.frame(lv, params.iter());
                let env = self.tuple(cx, fields, env, &info.fields, &info.named)?;
                let target = self.values(crate::eval::Args::Terms(env, &info.target));
                let env = self.frame(lv, params.iter());
                let tele = &data.sorts[sort as usize].indices;
                if !self.conv_tele(cx.env.top, env, tele, target, indices) {
                    self.refused.2 = [target, indices].map(|it| self.mk_tuple(it.iter()));
                    self.refused_by.at = ty;
                    return Err(No("IndexMismatch"));
                }
                self.sp = mark;
                Ok(())
            }
            _ => self.check_cube(cx, t, ty),
        }
    }

    /// Terms against a telescope that lies open on the stack, which they extend; `named` says whose value is wanted.
    fn tuple(
        &mut self,
        cx: Cx,
        terms: &[Tm],
        mut env: Env,
        tele: &[Tm],
        named: &[bool],
    ) -> Res<Env> {
        assert!(terms.len() == tele.len());
        for (k, ((&t, &a), &named)) in terms.iter().zip(tele).zip(named).enumerate() {
            let a = self.eval(env, a);
            self.check_behind(&terms[..k], cx, t, a)?;
            let value = if named {
                self.later(cx.env, t)
            } else {
                Val::NONE
            };
            env = self.bind(env, value);
        }
        Ok(env)
    }

    fn covered(&mut self, cx: Cx, faces: &[[Tm; 2]]) -> Res {
        want(
            faces.iter().any(|f| self.atomic(cx.env, f[0]) == Val::TOP),
            "CofibrationNotEntailed",
        )
    }

    /// Each component has the type under its face, and every two agree where both faces hold.
    /// `before`: what is written before them.
    fn partial_element(&mut self, cx: Cx, before: &[Tm], faces: &[[Tm; 2]], ty: Val) -> Res {
        for (k, &[phi, u]) in faces.iter().enumerate() {
            self.under_text(cx, phi, &[(u, false)], |m, cx, s| {
                let ty = m.subst(ty, s);
                let earlier = faces[..k].iter().map(|it| &it[1]);
                m.check_behind(before.iter().chain(earlier), cx, u, ty)
            })?;
        }
        let none = self.terms.build(&mut self.pen).mk(Node::Top);
        self.overlaps(cx, faces, (false, none), |m, cx, s, [_, u], [_, v]| {
            let ty = m.subst(ty, s);
            m.agree(cx, ty, u, v)
        })
    }

    /// The tubes in the second places of the rows have the type, meet the cap at r, and agree with each other.
    fn tubes<const N: usize>(&mut self, cx: Cx, r: Tm, ty: Val, rows: &[[Tm; N]], cap: Tm) -> Res {
        for (k, row) in rows.iter().enumerate() {
            let reads = [(row[1], true), (r, false), (cap, false)];
            self.under_text(cx, row[0], &reads, |m, cx, s| {
                let (ty, inner) = (m.subst(ty, s), m.assume_dims(cx, 1));
                m.check_behind(rows[..k].iter().map(|it| &it[1]), inner, row[1], ty)?;
                let (r, cap) = (m.eval(cx.env, r), m.eval(cx.env, cap));
                let at_r = m.eval_at(cx, row[1], r);
                let held = m.agrees(cx, [ty, at_r, cap], BOUNDARY);
                m.notes(held, |it| it.faces[0] = row[0])
            })?;
        }
        self.overlaps(cx, rows, (true, r), |m, cx, s, a, b| {
            let (ty, cx) = (m.subst(ty, s), m.assume_dims(cx, 1));
            m.agree(cx, ty, a[1], b[1])
        })
    }

    fn under_zero(
        &mut self,
        cx: Cx,
        r: Tm,
        reads: &[Tm],
        premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
    ) -> Res {
        let r = self.eval(cx.env, r);
        let phi = self.cof_eq(r, Val::ZERO);
        let reads = Vec::from_iter(reads.iter().map(|&t| (t, false)));
        self.ck_under(cx, phi, &reads, premise)
    }

    /// V r A B e is a type: its level, and the type.
    fn v_formation(&mut self, cx: Cx, [r, a, b, e]: [Tm; 4]) -> Res<(Level, Val)> {
        let level = self.kan_type(cx, b);
        let level = self.stands_behind([&a], b, level)?;
        self.under_zero(cx, r, &[a, b, e], |m, cx, _| {
            m.check(cx, a, m.universe_at(level))?;
            let ends = (m.eval(cx.env, a), m.eval(cx.env, b));
            // (its level shows only where values are read)
            let equiv = match m.names_lines {
                true => m.equiv_at(level, ends.0, ends.1),
                false => m.equiv_type(ends.0, ends.1),
            };
            m.check_behind(&[a, b], cx, e, equiv)
        })?;
        let (r, b) = (self.eval(cx.env, r), self.eval(cx.env, b));
        let (a, e) = (self.delay(cx.env, a), self.delay(cx.env, e));
        Ok((level, self.v_type(r, a, b, e)))
    }

    /// The composite of the lines in the second places of the rows, over the type A.
    fn composite<const N: usize>(
        &mut self,
        (cx, t): (Cx, Tm),
        [r, s, a]: [Tm; 3],
        rows: &[[Tm; N]],
    ) -> Res<Val> {
        let level = self.kan_type(cx, a)?;
        // (theory.md, section 5: the bound reaches this level, which no text writes)
        let writable = self.terms.level_constant(level) <= MAX_WRITTEN;
        want(writable, "LevelTooLarge")?;
        let universe = self.universe_at(level);
        let held = self.tubes(cx, r, universe, rows, a);
        self.notes(held, |it| it.carried = true)?;
        let mark = self.sp;
        let [r, s, a] = [r, s, a].map(|t| self.eval(cx.env, t));
        for row in rows {
            let (phi, line) = (
                self.atomic(cx.env, row[0]),
                self.line_of_form(cx, t, row[1]),
            );
            self.frame(Lenv::NONE, [phi, line]);
        }
        let ty = self.hcom(r, s, universe, a, self.pushed(mark));
        self.sp = mark;
        Ok(ty)
    }

    /// An extension type laid open on the stack, at these dimensions: its family and faces.
    fn open_ext(&mut self, ty: Val, dims: &[Val]) -> Res<(Env, Tm, &'h [[Tm; 2]])> {
        let (env, t) = self.enter(ty);
        let Node::Ext(n, family, faces) = self.terms.node(t) else {
            unreachable!()
        };
        want(n as usize == dims.len(), "ExpectedPath")?;
        Ok((self.frame(env.lv, dims.iter().copied()), family, faces))
    }

    fn infer_cube(&mut self, cx: Cx, t: Tm) -> Res<Val> {
        let (terms, mark) = (self.terms, self.sp);
        Ok(match terms.node(t) {
            Node::Ext(n, family, faces) => {
                let own =
                    |f: &[Tm; 2]| terms.loose(f[0]) <= n && terms.flags(f[0]) & term::SYM == 0;
                want(faces.iter().all(own), "ExtBoundaryScope")?;
                let cx = self.assume_dims(cx, n);
                let level = self.kan_type(cx, family)?;
                for face in faces {
                    let phi = self.atomic(cx.env, face[0]);
                    let live = want(self.clauses(phi).len() > 0, "ExtBoundaryScope");
                    self.notes(live, |it| it.faces[0] = face[0])?;
                }
                let of = self.eval(cx.env, family);
                self.partial_element(cx, &[family], faces, of)?;
                self.universe_at(level)
            }
            Node::ExtApp(e, dims) => {
                let ty = self.infer(cx, e)?;
                let ty = self.former(ty);
                self.shows(
                    ty,
                    want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath"),
                )?;
                let dims = Vec::from_iter(dims.iter().map(|&r| self.eval(cx.env, r)));
                let opened = self.open_ext(ty, &dims);
                let (env, family, _) = self.shows(ty, opened)?;
                let family = self.eval(env, family);
                self.sp = mark;
                family
            }
            Node::OutS(x) => {
                let ty = self.infer(cx, x)?;
                let ty = self.former(ty);
                self.shows(ty, want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH))?;
                self.part(ty, 0)
            }
            Node::Coe([r, s, line, x]) | Node::FCoe([r, s, line, x]) => {
                let inner = self.assume_dims(cx, 1);
                match terms.node(t) {
                    Node::Coe(_) => self.kan_operand(inner, line)?,
                    _ => _ = self.kan_type(inner, line)?,
                }
                let (r, s) = (self.eval(cx.env, r), self.eval(cx.env, s));
                let start = self.eval_at(cx, line, r);
                if let Node::FCoe(_) = terms.node(t) {
                    let generic = self.eval(inner.env, line);
                    let (generic, start) = (self.former(generic), self.former(start));
                    want(
                        generic.tag() == Tag::Data && start.tag() == Tag::Data,
                        "ExpectedDataType",
                    )?;
                    let (params, all) = (
                        &self.data(DataId(self.aux(generic))).params,
                        self.parts(generic),
                    );
                    want(
                        all.len() > 2 + params.len() && self.aux(generic) == self.aux(start),
                        "ExpectedDataType",
                    )?;
                    let of = |parts: Run<'h>| parts.from(2).to(params.len());
                    let env = self.frame(Lenv::of(all.get(0)), []);
                    let same =
                        self.conv_tele(inner.env.top, env, params, of(all), of(self.parts(start)));
                    self.notes(want(same, MISMATCH), |it| it.line = [generic, start])?;
                    self.sp = mark;
                }
                self.check(cx, x, start)?;
                self.eval_at(cx, line, s)
            }
            Node::TCoe([r, s, line, x], indices) => {
                let (head, params) = crate::data::spine(terms, line);
                let Node::Data(d, sort, _) = terms.node(head) else {
                    return Err(No("ExpectedDataType"));
                };
                let data = self.data(d);
                let tele = &data.sorts[sort as usize].indices;
                let fits = params.len() == data.params.len() && !tele.is_empty();
                want(fits, "ExpectedDataType")?;
                let inner = self.assume_dims(cx, 1);
                self.infer(inner, line)?;
                want(indices.len() == tele.len(), "IndexMismatch")?;
                let (r, s) = (self.eval(cx.env, r), self.eval(cx.env, s));
                let start = self.eval_at(cx, line, r);
                assert!(self.kind_of(start) == Some(Kind::DataPart));
                let parts = self.parts(start);
                let env = self.frame(Lenv::of(parts.get(0)), parts.from(2).iter());
                let from = self.sp;
                let fit = self.tuple(cx, indices, env, tele, &vec![true; tele.len()]);
                // (the term stands before them)
                if fit.is_err() && self.refused_within.last().map(|it| it.0) == Some(x) {
                    (self.refused_after.last_mut()).expect("an index").1 += 1;
                }
                fit?;
                let indices = self.pushed(from);
                let start = self.apps(start, indices.iter());
                self.check(cx, x, start)?;
                let line = self.line_of_form(cx, t, line);
                let ty = self.tcoe_type(r, s, line, indices);
                self.sp = mark;
                ty
            }
            Node::HCom([r, _, a, cap], tubes) => {
                self.kan_operand(cx, a)?;
                let (text, a) = (a, self.eval(cx.env, a));
                self.check_behind([&text], cx, cap, a)?;
                self.tubes(cx, r, a, tubes, cap)?;
                a
            }
            Node::V(v) => {
                let level = self.v_formation(cx, v)?.0;
                self.universe_at(level)
            }
            Node::VProj([r, a, b, e, x]) => {
                let (_, ty) = self.v_formation(cx, [r, a, b, e])?;
                self.check_behind(&[a, b, e], cx, x, ty)?;
                self.eval(cx.env, b)
            }
            Node::Cap([r, s, a, x], tubes) => {
                let ty = self.composite((cx, t), [r, s, a], tubes)?;
                self.check_behind([&a], cx, x, ty)?;
                self.eval(cx.env, a)
            }
            Node::Zero | Node::One => return Err(No("ExpectedDimension")),
            Node::Eq(..) | Node::And(..) | Node::Or(..) | Node::Top | Node::Bot | Node::Sym(_) => {
                return Err(No("ExpectedCofibration"));
            }
            _ => return Err(No("CannotInfer")),
        })
    }

    fn check_cube(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
        let mark = self.sp;
        match self.terms.node(t) {
            Node::Sys(faces) => {
                self.covered(cx, faces)?;
                self.partial_element(cx, &[], faces, ty)
            }
            Node::InS(x) => {
                let ty = self.former(ty);
                want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH)?;
                let [base, phi, u] = [0, 1, 2].map(|k| self.part(ty, k));
                self.check(cx, x, base)?;
                self.ck_under(cx, phi, &[(x, false)], |m, cx, s| {
                    let (base, u, x) = (m.subst(base, s), m.subst(u, s), m.eval(cx.env, x));
                    let u = m.app(u, Val::STAR);
                    m.agrees(cx, [base, x, u], BOUNDARY)
                })
            }
            Node::ExtLam(_) => {
                let ty = self.former(ty);
                want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath")?;
                let Node::Ext(n, ..) = self.terms.node(self.text_in(ty)) else {
                    unreachable!()
                };
                let (mut cx, mut body, mut dims) = (cx, t, Vec::new());
                for _ in 0..n {
                    let Node::ExtLam(inner) = self.terms.node(body) else {
                        return Err(No("ExpectedPath"));
                    };
                    let (next, i) = self.ck_assume(cx, Val::INTERVAL);
                    (cx, body) = (next, inner);
                    dims.push(i);
                }
                let (env, family, faces) = self.open_ext(ty, &dims)?;
                let family = self.eval(env, family);
                let face = |&[phi, u]: &[Tm; 2]| (self.atomic(env, phi), self.delay(env, u));
                let faces = Vec::from_iter(faces.iter().map(face));
                self.sp = mark;
                self.check(cx, body, family)?;
                faces.into_iter().try_for_each(|(phi, u)| {
                    self.ck_under(cx, phi, &[(body, false)], |m, cx, s| {
                        let (family, u, ours) =
                            (m.subst(family, s), m.subst(u, s), m.eval(cx.env, body));
                        let u = m.app(u, Val::STAR);
                        m.agrees(cx, [family, ours, u], BOUNDARY)
                    })
                })
            }
            Node::VIn([r, a, b, e, u, v]) => {
                let (_, found) = self.v_formation(cx, [r, a, b, e])?;
                self.carries(cx, t, found, ty)?;
                let base = self.eval(cx.env, b);
                self.check_behind(&[a, b, e, u], cx, v, base)?;
                self.under_zero(cx, r, &[t], |m, cx, _| {
                    let of = m.eval(cx.env, a);
                    m.check_behind(&[a, b, e], cx, u, of)?;
                    let [b, e, u, v] = [b, e, u, v].map(|t| m.eval(cx.env, t));
                    let image = m.equiv_app(e, u);
                    m.agrees(cx, [b, image, v], BOUNDARY)
                })
            }
            Node::Box([r, s, a, cap], sides) => {
                let found = self.composite((cx, t), [r, s, a], sides)?;
                self.carries(cx, t, found, ty)?;
                let base = self.eval(cx.env, a);
                self.check_behind([&a], cx, cap, base)?;
                for (k, &[phi, line, side]) in sides.iter().enumerate() {
                    let before = [a, cap];
                    let before = || before.iter().chain(sides[..k].iter().map(|it| &it[2]));
                    let [r0, s0, a0, cap0, side0] = [r, s, a, cap, side].map(|t| (t, false));
                    let reads = [r0, s0, a0, cap0, side0, (line, true)];
                    self.under_text(cx, phi, &reads, |m, cx, _| {
                        let [r, s, a, cap] = [r, s, a, cap].map(|t| m.eval(cx.env, t));
                        let line = m.line_of_form(cx, t, line);
                        let at_s = m.app(line, s);
                        m.check_behind(before(), cx, side, at_s)?;
                        let side = m.eval(cx.env, side);
                        let back = m.coe(s, r, line, side);
                        let held = m.agrees(cx, [a, back, cap], BOUNDARY);
                        m.notes(held, |it| it.faces[0] = phi)
                    })?;
                }
                self.overlaps(cx, sides, (true, s), |m, cx, _, [_, line, u], [.., v]| {
                    let s = m.eval(cx.env, s);
                    let at_s = m.eval_at(cx, line, s);
                    m.agree(cx, at_s, u, v)
                })
            }
            _ => unreachable!(),
        }
    }

    /// The type that a `vin` or a `box` carries is the one that is asked.
    fn carries(&mut self, cx: Cx, t: Tm, found: Val, ty: Val) -> Res {
        if self.conv_ty(cx.env.top, found, ty) {
            return Ok(());
        }
        self.refused.2 = [found, ty];
        let ty = self.force(ty);
        let (ends, kind, computes, other) = match self.terms.node(t) {
            Node::VIn([r, ..]) => {
                let r = self.eval(cx.env, r);
                let computes = r.atom().is_none() && self.kind_of(ty) != Some(Kind::V);
                (vec![r], Kind::V, computes, "ExpectedVType")
            }
            Node::Box([r, s, ..], sides) => {
                let [r, s] = [r, s].map(|t| self.eval(cx.env, t));
                let face = sides.iter().any(|x| self.atomic(cx.env, x[0]) == Val::TOP);
                (
                    vec![r, s],
                    Kind::HComType,
                    r == s || face,
                    "ExpectedComposite",
                )
            }
            _ => unreachable!(),
        };
        let same = self.kind_of(ty) == Some(kind) && self.parts(ty).to(ends.len()).iter().eq(ends);
        want(!same, "AnnotationMismatch")?;
        Err(No(if computes { MISMATCH } else { other }))
    }
}
