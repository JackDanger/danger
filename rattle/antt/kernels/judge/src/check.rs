// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules: introductions are checked, eliminations inferred. The loader has held every text to the grammar of raw
//! terms, so a place for a dimension or a cofibration holds one, and every reference has its levels.
//!
//! A premise under a hypothesis runs once for each clause that can hold, with its solution put into all that is in hand.

use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{Data, DataId, Decl, Extension, Field, ItemId, RecId};
use crate::hash::Set;
use crate::level::MAX_WRITTEN;
use crate::limit::{No, Res, want};
use crate::machine::Machine;
use crate::reads::Read;
use crate::term::{self, Binder, Labels, Level, Levels, Name, Node, Tm};
use crate::value::*;

/// A context. Its entries lie on a stack: to extend a context ends every longer one that was made from it.
#[derive(Clone, Copy)]
struct Cx {
    /// the values; level parameters stand for themselves
    env: Env,
    /// of the types and values of its entries, as they were bound
    flags: u64,
    /// names the hypotheses that were put into it, which left the entries below `changed` as they were
    faces: Val,
    changed: u32,
    /// how many entries there are but for the proofs at the end
    below: u32,
}

/// A variable's type, and a word that names the context up to it as it was bound.
#[derive(Clone, Copy)]
pub struct Entry {
    ty: Val,
    name: Val,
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

/// For each entry of a telescope, whether a later one names it, or the text after them, which has the mask `after`.
pub fn named_later(terms: &term::Terms, tele: &[Tm], mut after: u64) -> Vec<bool> {
    let mut named = vec![false; tele.len()];
    for (k, &t) in tele.iter().enumerate().rev() {
        named[k] = after & 1 == 1 || cfg!(antt_plain_way);
        // the last bit stands for all later variables
        after = (after as i64 >> 1) as u64 | terms.mask(t);
    }
    named
}

/// The binder that a Π's domain asks of a λ.
fn binder_for(terms: &term::Terms, dom: Tm) -> Binder {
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
    changed: u32::MAX,
    below: 0,
};

/// Types a data or record declaration.
pub fn item(m: &mut Machine, item: ItemId) -> Res {
    match &m.g.item(item.0).decl {
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
            let cx = m.telescope(EMPTY, &record.params, None)?;
            m.telescope(cx, &record.fields, Some(record.universe))
                .map(drop)
        }
        Decl::Data(data) => m.data(EMPTY, data),
    }
}

pub fn definition(m: &mut Machine, ty: Tm, body: Option<Tm>) -> Res {
    match body {
        // a fault of the type is the first
        Some(body) => m.definition(EMPTY, ty, body, false).map_err(|no| {
            let of_type = m.type_or_pretype(EMPTY, ty).err();
            of_type.unwrap_or(no)
        }),
        None => m.type_or_pretype(EMPTY, ty).map(drop),
    }
}

/// Checks `t` against `ty`, which the caller knows to be a type or pretype.
pub fn element(m: &mut Machine, ty: Tm, t: Tm) -> Res {
    m.definition(EMPTY, ty, t, !cfg!(antt_plain_way))
}

/// A subtype whose base is known to be a type or pretype is a pretype.
pub fn subtype(m: &mut Machine, ty: Tm) -> Res {
    m.partial(EMPTY, ty)
}

/// Whether `a` and `b` are equal as elements of `ty`, or else as types. Each side is typed first.
pub fn equal(m: &mut Machine, a: Tm, b: Tm, ty: Option<Tm>) -> Res<bool> {
    let Some(ty) = ty else {
        m.type_or_pretype(EMPTY, a)?;
        m.type_or_pretype(EMPTY, b)?;
        let [a, b] = [a, b].map(|t| m.eval(EMPTY.env, t));
        return Ok(m.conv_ty(0, a, b));
    };
    m.type_or_pretype(EMPTY, ty)?;
    let ty = m.eval(EMPTY.env, ty);
    m.check(EMPTY, a, ty)?;
    m.check(EMPTY, b, ty)?;
    let [a, b] = [a, b].map(|t| m.eval(EMPTY.env, t));
    Ok(m.conv(0, ty, a, b))
}

impl<'h> Machine<'h> {
    // Contexts.

    fn define(&mut self, cx: Cx, ty: Val, value: Val) -> Cx {
        self.entries.truncate(cx.env.top);
        let below = self.entries.last().map_or(Val::NONE, |e| e.name);
        let name = self.mk(Kind::Entry, 0, [below, ty, value]);
        let flags = cx.flags | ty.flags() | value.flags();
        self.entries.push(Entry { ty, name });
        self.cp = cx.env.top;
        let env = self.cx_bind(cx.env, value);
        let below = if ty == Val::STAR {
            cx.below
        } else {
            env.top as u32
        };
        Cx {
            env,
            flags,
            below,
            ..cx
        }
    }

    /// One more variable of this type or binder sort.
    fn assume(&mut self, cx: Cx, ty: Val) -> (Cx, Val) {
        let x = match ty {
            Val::INTERVAL => Val::dim(fresh(cx.flags, cx.env.top, ty)),
            Val::COF_SORT => Val::imm(Imm::CofVar, fresh(cx.flags, cx.env.top, ty)),
            Val::STAR => ty,
            _ => self.var(cx.env.top, ty),
        };
        (self.define(cx, ty, x), x)
    }

    fn assume_dims(&mut self, cx: Cx, n: u32) -> Cx {
        self.meter.many(n as usize);
        (0..n).fold(cx, |cx, _| self.assume(cx, Val::INTERVAL).0)
    }

    fn type_of_index(&self, cx: Cx, ix: u32) -> Val {
        self.entries[cx.env.top - 1 - ix as usize].ty
    }

    /// The premise under the hypothesis φ. It reads of the context only what these texts name, each under no more
    /// variables or, if marked, one; and it uses the context that it is handed, not `cx`.
    #[inline(never)]
    fn under(
        &mut self,
        cx: Cx,
        phi: Val,
        reads: &[(Tm, bool)],
        mut premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
    ) -> Res {
        let (terms, top, clauses) = (self.terms, cx.env.top, self.clauses(phi));
        let wide = |&(t, bound): &(Tm, bool)| match terms.flags(t) & term::FUZZY {
            _ if cfg!(antt_plain_way) => top,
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
            // the context is not used again
            let mut old = Vec::new();
            self.meter.tick((named.len() + top - all_from) as u64 / 4);
            for k in named.iter().copied().chain(all_from..top) {
                let was = [self.entries[k].ty, Val(self.slot(k).get())];
                if (was[0].flags() | was[1].flags()) & s.dom == 0 && !cfg!(antt_plain_way) {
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
                // (proofs do not count: they may be bound before or after)
                let (mut before, below) = (cx.faces, Val::nat(cx.below.into()));
                inner.faces = if s.dom == SYM {
                    // (a face of symbols alone goes by all that hold now, so one by one and together give one key)
                    if before != Val::NONE && self.aux(before) == 2 && self.part(before, 2) == below
                    {
                        before = self.part(before, 0);
                    }
                    self.mk(Kind::Entry, 2, [before, inner.env.lv.word(), below])
                } else {
                    self.mk(Kind::Entry, 1, [before, s.word, below])
                };
                inner.changed = cx.changed.min(first as u32);
            }
            premise(self, inner, s)?;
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
        let phi = self.eval(cx.env, phi);
        self.under(cx, phi, reads, premise)
    }

    /// Goes past the hypothesis with which type and term begin, and on while each is a symbol: the context with their
    /// proofs, their conjunction, and the rests of both.
    fn hypotheses(&mut self, mut cx: Cx, mut ty: Tm, mut t: Tm) -> (Cx, Val, [Tm; 2]) {
        let (mut all, first) = (Val::TOP, ty);
        let symbol = |m: &Self, phi| matches!(m.terms.node(phi), Node::Sym(_));
        while let Node::Pi(a, b) = self.terms.node(ty)
            && let Node::PrfSort(phi) = self.terms.node(a)
            && (ty == first || symbol(self, phi))
            && let Node::Lam(binder, body) = self.terms.node(t)
            && binder == Binder::Proof(phi)
        {
            let face = self.eval(cx.env, phi);
            (all, ty, t) = (self.cof_and(all, face), b, body);
            cx = self.assume(cx, Val::STAR).0;
            if !symbol(self, phi) {
                break;
            }
        }
        (cx, all, [ty, t])
    }

    /// The premise for every two rows, where the faces in their first places both hold. It reads the rows' other
    /// places, of which the second is `bound` or not, and `more`.
    #[inline(never)]
    fn overlaps<const N: usize>(
        &mut self,
        cx: Cx,
        rows: &[[Tm; N]],
        (bound, more): (bool, Tm),
        mut premise: impl FnMut(&mut Self, Cx, Subst, [Tm; N], [Tm; N]) -> Res,
    ) -> Res {
        let faces = Vec::from_iter(rows.iter().map(|row| self.eval(cx.env, row[0])));
        for k in 0..rows.len() {
            for j in 0..k {
                self.tick();
                let both = self.cof_and(faces[k], faces[j]);
                let [a, b] =
                    [k, j].map(|k| [(rows[k][1], bound), (rows[k][N - 1], bound && N == 2)]);
                let reads = [a[0], a[1], b[0], b[1], (more, false)];
                self.under(cx, both, &reads, |m, cx, s| {
                    premise(m, cx, s, rows[k], rows[j])
                })?;
            }
        }
        Ok(())
    }

    /// The value of a text that stands under one more variable.
    fn eval_at(&mut self, cx: Cx, t: Tm, x: Val) -> Val {
        let line = self.line(cx.env, t);
        self.app(line, x)
    }

    fn agree(&mut self, cx: Cx, ty: Val, a: Tm, b: Tm) -> Res {
        let (a, b) = (self.eval(cx.env, a), self.eval(cx.env, b));
        want(self.conv(cx.env.top, ty, a, b), BOUNDARY)
    }

    /// The judgment on `t` in this context, as an object whose cell keeps the answer. It is named by the context up to the
    /// innermost variable that the text may name, the hypotheses if they changed an entry there, the expected type or a
    /// mark of the mode, and the symbols that hold if the text reads them.
    #[inline(never)]
    fn asked(&mut self, cx: Cx, t: Tm, mode: Val) -> Val {
        let (name, faces) = match self.terms.mask(t) {
            0 => (Val::NONE, Val::NONE),
            mask => {
                let last = cx.env.top - 1 - mask.trailing_zeros() as usize;
                (
                    self.entries[last].name,
                    if last < cx.changed as usize {
                        Val::NONE
                    } else {
                        cx.faces
                    },
                )
            }
        };
        let (flags, kind) = (self.terms.flags(t), Kind::Asked);
        let own = if flags & term::SYM != 0 { SYM } else { 0 };
        let held = Self::trim(cx.env.lv, flags).word();
        self.make(kind, kind.tag(), t.0, own, [name, faces, mode, held])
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
            return rule(self);
        }
        let asked = self.asked(cx, t, mode);
        if self.cell(asked) == Val::NONE {
            let before = self.meter.spent();
            let answer = rule(self)?;
            self.set_cell(asked, answer);
            if self.meter.spent() >= before + DEAR {
                self.keep(asked, 0);
            }
        }
        Ok(self.cell(asked))
    }

    // Sorts.

    /// The level of the types so far (`Some(None)`: there is none yet) with one more. `None`: one of them is no Kan type.
    fn with_level(&mut self, so_far: Option<Option<Level>>, more: Sort) -> Option<Option<Level>> {
        match (so_far?, more) {
            (None, Sort::Kan(l)) => Some(Some(l)),
            (Some(k), Sort::Kan(l)) => Some(Some(self.level_max(k, l))),
            _ => None,
        }
    }

    fn sort_of(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        self.meter.probe();
        let form = |m: &mut Self| match m.sort_of_form(cx, t)? {
            Sort::Kan(l) => Ok(Val::imm(Imm::Type, l.0)),
            _ => Ok(Val::STAR),
        };
        let answer = match self.terms.node(t) {
            Node::Interval | Node::CofSort | Node::PrfSort(_) => return Ok(Sort::Binder),
            Node::Pi(..) | Node::Sub(..) | Node::Sys(_) | Node::Let(..) | Node::Moved(..) => {
                self.once(cx, t, Val::STAR, form)?
            }
            _ => {
                let ty = self.infer(cx, t)?;
                self.force(ty)
            }
        };
        match answer.as_imm() {
            Some((Imm::Type, l)) => Ok(Sort::Kan(Level(l))),
            Some((Imm::Star, _)) => Ok(Sort::Pre),
            _ => Err(NO_TYPE),
        }
    }

    #[inline(never)]
    fn sort_of_form(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        match self.terms.node(t) {
            Node::Pi(a, b) => {
                if let Node::PrfSort(phi) = self.terms.node(a) {
                    self.under_text(cx, phi, &[(b, true)], |m, cx, _| {
                        let (cx, _) = m.assume(cx, Val::STAR);
                        m.type_or_pretype(cx, b).map(drop)
                    })?;
                    return Ok(Sort::Pre);
                }
                // down the telescope, as far as a hypothesis or a closed rest
                let (mut cx, mut t, mut level) = (cx, t, Some(None));
                while let Node::Pi(a, b) = self.terms.node(t)
                    && !matches!(self.terms.node(a), Node::PrfSort(_))
                {
                    let dom = self.sort_of(cx, a)?;
                    level = self.with_level(level, dom);
                    let a = self.eval(cx.env, a);
                    (cx, t) = (self.assume(cx, a).0, b);
                    if self.terms.closed(t) {
                        break;
                    }
                }
                let cod = self.type_or_pretype(cx, t)?;
                Ok(self
                    .with_level(level, cod)
                    .flatten()
                    .map_or(Sort::Pre, Sort::Kan))
            }
            Node::Sub(a, ..) => {
                self.type_or_pretype(cx, a)?;
                self.partial(cx, t).map(|()| Sort::Pre)
            }
            Node::Let(a, x, body) => {
                let cx = self.let_bound(cx, a, x)?;
                self.type_or_pretype(cx, body)
            }
            Node::Moved(inner, at) => {
                let cx = self.moved_here(cx, at);
                self.type_or_pretype(cx, inner)
            }
            Node::Sys(faces) => {
                self.covered(cx, faces)?;
                let mut sort = None;
                for (k, &[phi, a]) in faces.iter().enumerate() {
                    let mut own = None;
                    self.under_text(cx, phi, &[(a, false)], |m, cx, _| {
                        let this = m.type_or_pretype(cx, a)?;
                        want(*own.get_or_insert(this) == this, NO_TYPE.0)
                    })?;
                    for &[psi, b] in &faces[..k] {
                        self.tick();
                        let [phi, psi] = [phi, psi].map(|t| self.eval(cx.env, t));
                        let both = self.cof_and(phi, psi);
                        self.under(cx, both, &[(a, false), (b, false)], |m, cx, _| {
                            let (a, b) = (m.eval(cx.env, a), m.eval(cx.env, b));
                            want(m.conv_ty(cx.env.top, a, b), BOUNDARY)
                        })?;
                    }
                    want(own.is_none() || sort.is_none() || own == sort, NO_TYPE.0)?;
                    sort = sort.or(own);
                }
                Ok(sort.expect("a face that holds has a clause"))
            }
            _ => unreachable!(),
        }
    }

    /// Of `Sub A φ u`: u has the type A under φ.
    fn partial(&mut self, cx: Cx, t: Tm) -> Res {
        let Node::Sub(a, phi, u) = self.terms.node(t) else {
            unreachable!()
        };
        self.under_text(cx, phi, &[(t, false)], |m, cx, _| {
            let a = m.eval(cx.env, a);
            m.check(cx, u, a)
        })
    }

    fn type_or_pretype(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        let sort = self.sort_of(cx, t)?;
        want(sort != Sort::Binder, NO_TYPE.0).map(|()| sort)
    }

    fn kan_type(&mut self, cx: Cx, t: Tm) -> Res<Level> {
        match self.sort_of(cx, t)? {
            Sort::Kan(l) => Ok(l),
            _ => Err(NO_TYPE),
        }
    }

    /// A Kan type for `coe` or `hcom`; the refusal is `NotKan`.
    fn kan_operand(&mut self, cx: Cx, t: Tm) -> Res {
        match self.kan_type(cx, t) {
            Err(NO_TYPE) => Err(No("NotKan")),
            found => found.map(drop),
        }
    }

    /// Each entry is a type, which fits in the universe if one is given.
    fn telescope(&mut self, mut cx: Cx, tele: &[Tm], universe: Option<Level>) -> Res<Cx> {
        for &a in tele {
            let l = self.kan_type(cx, a)?;
            want(
                universe.is_none_or(|u| self.terms.fits_in(l, u)),
                "InvalidSignature",
            )?;
            let a = self.eval(cx.env, a);
            cx = self.assume(cx, a).0;
        }
        Ok(cx)
    }

    #[inline(never)]
    fn let_bound(&mut self, cx: Cx, a: Tm, x: Tm) -> Res<Cx> {
        self.type_or_pretype(cx, a)?;
        let a = self.eval(cx.env, a);
        self.check(cx, x, a)?;
        let x = self.later(cx.env, x);
        Ok(self.define(cx, a, x))
    }

    /// `t` is an element of `ty`, a type or pretype, which is not checked if `known`. A binder that both begin with is gone under once.
    fn definition(&mut self, mut cx: Cx, mut ty: Tm, mut t: Tm, known: bool) -> Res {
        while let (Node::Pi(a, b), Node::Lam(binder, body)) =
            (self.terms.node(ty), self.terms.node(t))
            && binder == binder_for(self.terms, a)
            && !cfg!(antt_plain_way)
        {
            if let Binder::Proof(_) = binder {
                self.meter.probe();
                let (cx, phi, [b, body]) = self.hypotheses(cx, ty, t);
                return self.under(cx, phi, &[(b, false), (body, false)], |m, cx, _| {
                    m.definition(cx, b, body, known)
                });
            }
            if !known {
                self.sort_of(cx, a)?;
            }
            let a = self.eval(cx.env, a);
            (cx, ty, t) = (self.assume(cx, a).0, b, body);
        }
        if !known {
            self.type_or_pretype(cx, ty)?;
        }
        let ty = self.eval(cx.env, ty);
        self.check(cx, t, ty)
    }

    // Inference.

    /// The closed type of a declared constant, and what it is read under.
    fn constant(&mut self, cx: Cx, t: Tm) -> Option<(Lenv, Tm)> {
        let info = |d| self.data_decl(d).info();
        let (levels, ty) = match self.terms.node(t) {
            Node::Def(d, ls) => {
                self.reads.note(Read::Text, d.0);
                (ls, self.g.def(d).reference_type(self.terms))
            }
            Node::Data(d, sort, ls) => (ls, info(d).sorts[sort as usize].former_ty),
            Node::Elim(d, sort, ls, ..) => (ls, self.elim_type(d, sort)),
            Node::Record(r, ls) => (ls, self.record_decl(r).derived.get()?.former_ty),
            Node::PathCon(c, ls) => {
                let c = self.g.con(c);
                (ls, info(c.data).cons[c.at as usize].path.as_ref()?.ty)
            }
            _ => return None,
        };
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).held();
        Some((Lenv::new(levels, held), ty))
    }

    fn infer(&mut self, cx: Cx, t: Tm) -> Res<Val> {
        self.meter.probe();
        match self.terms.node(t) {
            Node::Var(ix) => {
                let ty = self.type_of_index(cx, ix);
                let term = !matches!(ty, Val::INTERVAL | Val::COF_SORT | Val::STAR);
                want(term, "ExpectedDimension").map(|()| ty)
            }
            Node::App(f, args) => self.once(cx, t, Val::NONE, |m| m.infer_app(cx, f, args)),
            Node::Pi(..) => match self.sort_of(cx, t)? {
                Sort::Kan(l) => Ok(Val::imm(Imm::Type, l.0)),
                _ => Err(No(MISMATCH)),
            },
            _ => self.once(cx, t, Val::NONE, |m| m.infer_other(cx, t)),
        }
    }

    /// A Π type laid open on the stack.
    fn open_pi(&mut self, ty: Val) -> Res<(Env, Tm)> {
        let ty = self.force(ty);
        want(ty.tag() == Tag::Pi, "ExpectedFunction")?;
        Ok(self.enter(ty))
    }

    fn infer_app(&mut self, cx: Cx, f: Tm, args: &'h [Tm]) -> Res<Val> {
        let mark = self.sp;
        self.terms.ahead(args);
        let (mut env, mut ty) = match self.constant(cx, f) {
            Some((lv, ty)) => (self.frame(lv, []), ty),
            None => {
                let ty = self.infer(cx, f)?;
                self.open_pi(ty)?
            }
        };
        for &a in args {
            let (dom, cod) = loop {
                if let Node::Pi(dom, cod) = self.terms.node(ty) {
                    break (dom, cod);
                }
                let more = self.eval(env, ty);
                self.sp = mark;
                (env, ty) = self.open_pi(more)?;
            };
            self.argument(cx, a, env, dom)?;
            let named = self.terms.mask(cod) & 1 == 1 || cfg!(antt_plain_way);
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
                return want(end || of(Val::INTERVAL), "ExpectedDimension");
            }
            CofSort => {
                let former = matches!(
                    self.terms.node(a),
                    Eq(..) | And(..) | Or(..) | Top | Bot | Sym(_)
                );
                return want(former || of(Val::COF_SORT), "ExpectedCofibration");
            }
            PrfSort(phi) => {
                want(matches!(self.terms.node(a), Star), MISMATCH)?;
                return want(self.eval(env, phi) == Val::TOP, "CofibrationNotEntailed");
            }
            _ => self.eval(env, dom),
        };
        self.check(cx, a, dom)
    }

    /// A record type's fields laid open on the stack.
    pub(crate) fn open_record(&mut self, ty: Val) -> Res<(Env, Labels, &'h [Tm])> {
        let ty = self.force(ty);
        match self.kind_of(ty) {
            Some(Kind::RecTy) => {
                let (env, t) = self.enter(ty);
                let Node::RecTy(labels, fields) = self.terms.node(t) else {
                    unreachable!()
                };
                Ok((env, labels, fields))
            }
            Some(Kind::Record) => {
                let (record, parts) = (self.record_decl(RecId(self.aux(ty))), self.parts(ty));
                let env = self.frame(Lenv::of(parts.get(0)), parts.from(1).iter());
                Ok((env, record.labels, &record.fields))
            }
            _ => Err(No("ExpectedRecord")),
        }
    }

    fn infer_proj(&mut self, cx: Cx, r: Tm, label: Name) -> Res<Val> {
        let (ty, mark) = (self.infer(cx, r)?, self.sp);
        let labels = self.open_record(ty)?.1;
        self.sp = mark;
        let (ty, labels) = (self.force(ty), self.terms.labels(labels));
        let k = labels.iter().position(|&l| l == label);
        let (k, mut record) = (k.ok_or(No("UnknownField"))?, Val::NONE);
        self.meter.tick(k as u64 / 16);
        Ok(self.entry_type(ty, FIELDS, k, |m, j| {
            if record == Val::NONE {
                record = m.eval(cx.env, r);
            }
            m.proj(record, labels[j])
        }))
    }

    #[inline(never)]
    fn infer_other(&mut self, cx: Cx, t: Tm) -> Res<Val> {
        let universe = |l: Level| Val::imm(Imm::Type, l.0);
        let bound = |m: &mut Self, x| {
            let sort = m.g.sort_of(x).expect("a literal of a bound sort");
            let sym = m.g.sym(sort.0);
            let (lv, own) = (Self::trim(cx.env.lv, sym), if sym == 0 { 0 } else { SYM });
            m.make(Kind::Data, Tag::Data, sort.0, own, [lv.word(), Val::nat(0)])
        };
        Ok(match self.terms.node(t) {
            Node::Proj(r, label) => self.infer_proj(cx, r, label)?,
            Node::Type(l) => {
                self.count_levels(&[l], Levels::NONE);
                universe(self.terms.build(&mut self.pen).level_succ(l))
            }
            Node::Nat(_) | Node::Big(_) => bound(self, Extension::Nat),
            Node::Char(_) => {
                want(self.writes_scalars(t), "InvalidLiteral")?;
                bound(self, Extension::Char)
            }
            Node::Str(_) => {
                want(self.writes_scalars(t), "InvalidLiteral")?;
                bound(self, Extension::String)
            }
            Node::Let(a, x, body) => {
                let cx = self.let_bound(cx, a, x)?;
                self.infer(cx, body)?
            }
            Node::Moved(inner, at) => {
                let cx = self.moved_here(cx, at);
                self.infer(cx, inner)?
            }
            Node::The(a, x) => {
                self.type_or_pretype(cx, a)?;
                let a = self.eval(cx.env, a);
                self.check(cx, x, a)?;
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
                    level = self.level_max(level, l);
                    let a = self.eval(cx.env, a);
                    cx = self.assume(cx, a).0;
                }
                universe(level)
            }
            _ => match self.constant(cx, t) {
                Some((lv, ty)) => self.closed(lv, ty),
                None => self.infer_cube(cx, t)?,
            },
        })
    }

    // Checking.

    fn check(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
        self.meter.probe();
        use Node::*;
        let found = match self.terms.node(t) {
            Var(ix) if self.type_of_index(cx, ix) == ty && !cfg!(antt_plain_way) => return Ok(()),
            Lam(..) | Let(..) | Con(..) | Rec(..) | ExtLam(_) | InS(_) | Sys(_) | VIn(_)
            | Box(..) => {
                assert!(ty != Val::NONE && ty != Val::STAR, "no mark of a mode");
                let rule = |m: &mut Self| m.check_form(cx, t, ty).map(|()| Val::STAR);
                return self.once(cx, t, ty, rule).map(drop);
            }
            Moved(inner, at) => {
                let cx = self.moved_here(cx, at);
                return self.check(cx, inner, ty);
            }
            _ => self.infer(cx, t)?,
        };
        want(self.conv_ty(cx.env.top, found, ty), MISMATCH)
    }

    fn check_form(&mut self, mut cx: Cx, mut t: Tm, ty: Val) -> Res {
        let mark = self.sp;
        match self.terms.node(t) {
            Node::Lam(Binder::Proof(written), body) => {
                let ty = self.force(ty);
                want(ty.tag() == Tag::Pi, "ExpectedFunction")?;
                let dom = self.pi_dom(ty);
                want(
                    self.kind_of(dom) == Some(Kind::ProofSort),
                    "ExpectedFunction",
                )?;
                let written = self.eval(cx.env, written);
                want(self.equivalent(written, self.part(dom, 0)), MISMATCH)?;
                self.under(cx, written, &[(body, true)], |m, cx, s| {
                    let ty = m.subst(ty, s);
                    let (cod, cx) = (m.pi_cod(ty, Val::STAR), m.assume(cx, Val::STAR).0);
                    m.check(cx, body, cod)
                })
            }
            Node::Lam(..) => {
                let (mut env, mut pi) = self.open_pi(ty)?;
                while let (Node::Lam(binder, body), Node::Pi(dom, cod)) =
                    (self.terms.node(t), self.terms.node(pi))
                {
                    if let Binder::Proof(_) = binder {
                        break;
                    }
                    want(binder == binder_for(self.terms, dom), "ExpectedFunction")?;
                    let dom = self.eval(env, dom);
                    let (inner, x) = self.assume(cx, dom);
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
                let (named, n) = (
                    named_later(self.terms, tele, 0),
                    tele.len().saturating_sub(1),
                );
                let env = self.tuple(cx, &fields[..n], env, &tele[..n], &named)?;
                let last = tele.last().map(|&a| self.eval(env, a));
                self.sp = mark;
                last.map_or(Ok(()), |a| self.check(cx, fields[n], a))
            }
            Node::Con(c, fields) => {
                let (ty, con) = (self.force(ty), self.g.con(c));
                want(
                    ty.tag() == Tag::Data && self.aux(ty) == con.data.0,
                    "ExpectedDataType",
                )?;
                let (data, parts) = (self.data_decl(con.data), self.parts(ty));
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
                want(
                    self.conv_tele(cx.env.top, env, tele, target, indices),
                    "IndexMismatch",
                )?;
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
        self.meter.words(tele.len());
        for ((&t, &a), &named) in terms.iter().zip(tele).zip(named) {
            let a = self.eval(env, a);
            self.check(cx, t, a)?;
            let value = if named {
                self.later(cx.env, t)
            } else {
                Val::NONE
            };
            env = self.bind(env, value);
        }
        Ok(env)
    }

    // The cube.

    fn covered(&mut self, cx: Cx, faces: &[[Tm; 2]]) -> Res {
        want(
            faces.iter().any(|f| self.eval(cx.env, f[0]) == Val::TOP),
            "CofibrationNotEntailed",
        )
    }

    /// Each component has the type under its face, and every two agree where both faces hold.
    fn partial_element(&mut self, cx: Cx, faces: &[[Tm; 2]], ty: Val) -> Res {
        for &[phi, u] in faces {
            self.under_text(cx, phi, &[(u, false)], |m, cx, s| {
                let ty = m.subst(ty, s);
                m.check(cx, u, ty)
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
        for row in rows {
            let reads = [(row[1], true), (r, false), (cap, false)];
            self.under_text(cx, row[0], &reads, |m, cx, s| {
                let (ty, inner) = (m.subst(ty, s), m.assume_dims(cx, 1));
                m.check(inner, row[1], ty)?;
                let (r, cap) = (m.eval(cx.env, r), m.eval(cx.env, cap));
                let at_r = m.eval_at(cx, row[1], r);
                want(m.conv(cx.env.top, ty, at_r, cap), BOUNDARY)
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
        self.under(cx, phi, &reads, premise)
    }

    /// V r A B e is a type: its level, and the type.
    fn v_formation(&mut self, cx: Cx, [r, a, b, e]: [Tm; 4]) -> Res<(Level, Val)> {
        let level = self.kan_type(cx, b)?;
        self.under_zero(cx, r, &[a, b, e], |m, cx, _| {
            m.check(cx, a, Val::imm(Imm::Type, level.0))?;
            let (a, b) = (m.eval(cx.env, a), m.eval(cx.env, b));
            let equiv = m.equiv_type(a, b);
            m.check(cx, e, equiv)
        })?;
        let (r, b) = (self.eval(cx.env, r), self.eval(cx.env, b));
        let (a, e) = (self.delay(cx.env, a), self.delay(cx.env, e));
        Ok((level, self.v_type(r, a, b, e)))
    }

    /// The composite of the lines in the second places of the rows, over the type A.
    fn composite<const N: usize>(
        &mut self,
        cx: Cx,
        [r, s, a]: [Tm; 3],
        rows: &[[Tm; N]],
    ) -> Res<Val> {
        let level = self.kan_type(cx, a)?;
        // (theory.md, section 5: the bound reaches this level, which no text writes)
        let writable = self.terms.level_constant(level) <= MAX_WRITTEN;
        want(writable, "LevelTooLarge")?;
        let universe = Val::imm(Imm::Type, level.0);
        self.tubes(cx, r, universe, rows, a)?;
        let mark = self.sp;
        let [r, s, a] = [r, s, a].map(|t| self.eval(cx.env, t));
        for row in rows {
            let (phi, line) = (self.eval(cx.env, row[0]), self.line(cx.env, row[1]));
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

    #[inline(never)]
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
                    let phi = self.eval(cx.env, face[0]);
                    want(self.clauses(phi).len() > 0, "ExtBoundaryScope")?;
                }
                let family = self.eval(cx.env, family);
                self.partial_element(cx, faces, family)?;
                Val::imm(Imm::Type, level.0)
            }
            Node::ExtApp(e, dims) => {
                let ty = self.infer(cx, e)?;
                let ty = self.force(ty);
                want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath")?;
                let dims = Vec::from_iter(dims.iter().map(|&r| self.eval(cx.env, r)));
                let (env, family, _) = self.open_ext(ty, &dims)?;
                let family = self.eval(env, family);
                self.sp = mark;
                family
            }
            Node::OutS(x) => {
                let ty = self.infer(cx, x)?;
                let ty = self.force(ty);
                want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH)?;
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
                    let (generic, start) = (self.force(generic), self.force(start));
                    want(
                        generic.tag() == Tag::Data && start.tag() == Tag::Data,
                        "ExpectedDataType",
                    )?;
                    let (params, all) = (
                        &self.data_decl(DataId(self.aux(generic))).params,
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
                    want(same, MISMATCH)?;
                    self.sp = mark;
                }
                self.check(cx, x, start)?;
                self.eval_at(cx, line, s)
            }
            Node::TCoe([r, s, line, x], indices) => {
                let (head, params) = crate::data::spine(terms, line);
                let Node::Data(d, sort, _) = terms.node(head) else {
                    unreachable!("the class of the line")
                };
                let data = self.data_decl(d);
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
                self.tuple(cx, indices, env, tele, &vec![true; tele.len()])?;
                let indices = self.pushed(from);
                let start = self.apps(start, indices.iter());
                self.check(cx, x, start)?;
                let line = self.line(cx.env, line);
                let ty = self.tcoe_type(r, s, line, indices);
                self.sp = mark;
                ty
            }
            Node::HCom([r, _, a, cap], tubes) => {
                self.kan_operand(cx, a)?;
                let a = self.eval(cx.env, a);
                self.check(cx, cap, a)?;
                self.tubes(cx, r, a, tubes, cap)?;
                a
            }
            Node::V(v) => Val::imm(Imm::Type, self.v_formation(cx, v)?.0.0),
            Node::VProj([r, a, b, e, x]) => {
                let (_, ty) = self.v_formation(cx, [r, a, b, e])?;
                self.check(cx, x, ty)?;
                self.eval(cx.env, b)
            }
            Node::Cap([r, s, a, x], tubes) => {
                let ty = self.composite(cx, [r, s, a], tubes)?;
                self.check(cx, x, ty)?;
                self.eval(cx.env, a)
            }
            Node::Zero | Node::One => return Err(No("ExpectedDimension")),
            Node::Eq(..) | Node::And(..) | Node::Or(..) | Node::Top | Node::Bot | Node::Sym(_) => {
                return Err(No("ExpectedCofibration"));
            }
            _ => return Err(No("CannotInfer")),
        })
    }

    #[inline(never)]
    fn check_cube(&mut self, cx: Cx, t: Tm, ty: Val) -> Res {
        let mark = self.sp;
        match self.terms.node(t) {
            Node::Sys(faces) => {
                self.covered(cx, faces)?;
                self.partial_element(cx, faces, ty)
            }
            Node::InS(x) => {
                let ty = self.force(ty);
                want(self.kind_of(ty) == Some(Kind::Sub), MISMATCH)?;
                let [base, phi, u] = [0, 1, 2].map(|k| self.part(ty, k));
                self.check(cx, x, base)?;
                self.under(cx, phi, &[(x, false)], |m, cx, s| {
                    let (base, u, x) = (m.subst(base, s), m.subst(u, s), m.eval(cx.env, x));
                    let u = m.app(u, Val::STAR);
                    want(m.conv(cx.env.top, base, x, u), BOUNDARY)
                })
            }
            Node::ExtLam(_) => {
                let ty = self.force(ty);
                want(self.kind_of(ty) == Some(Kind::Ext), "ExpectedPath")?;
                let Node::Ext(n, ..) = self.terms.node(Tm(self.aux(ty))) else {
                    unreachable!()
                };
                let (mut cx, mut body, mut dims) = (cx, t, Vec::new());
                self.meter.many(n as usize);
                for _ in 0..n {
                    let Node::ExtLam(inner) = self.terms.node(body) else {
                        return Err(No("ExpectedPath"));
                    };
                    let (next, i) = self.assume(cx, Val::INTERVAL);
                    (cx, body) = (next, inner);
                    dims.push(i);
                }
                let (env, family, faces) = self.open_ext(ty, &dims)?;
                let family = self.eval(env, family);
                let face = |&[phi, u]: &[Tm; 2]| (self.eval(env, phi), self.delay(env, u));
                let faces = Vec::from_iter(faces.iter().map(face));
                self.sp = mark;
                self.check(cx, body, family)?;
                faces.into_iter().try_for_each(|(phi, u)| {
                    self.under(cx, phi, &[(body, false)], |m, cx, s| {
                        let (family, u, ours) =
                            (m.subst(family, s), m.subst(u, s), m.eval(cx.env, body));
                        let u = m.app(u, Val::STAR);
                        want(m.conv(cx.env.top, family, ours, u), BOUNDARY)
                    })
                })
            }
            Node::VIn([r, a, b, e, u, v]) => {
                let (_, found) = self.v_formation(cx, [r, a, b, e])?;
                self.carries(cx, t, found, ty)?;
                let base = self.eval(cx.env, b);
                self.check(cx, v, base)?;
                self.under_zero(cx, r, &[t], |m, cx, _| {
                    let a = m.eval(cx.env, a);
                    m.check(cx, u, a)?;
                    let [b, e, u, v] = [b, e, u, v].map(|t| m.eval(cx.env, t));
                    let image = m.equiv_app(e, u);
                    want(m.conv(cx.env.top, b, image, v), BOUNDARY)
                })
            }
            Node::Box([r, s, a, cap], sides) => {
                let found = self.composite(cx, [r, s, a], sides)?;
                self.carries(cx, t, found, ty)?;
                let base = self.eval(cx.env, a);
                self.check(cx, cap, base)?;
                for &[phi, line, side] in sides {
                    let [r0, s0, a0, cap0, side0] = [r, s, a, cap, side].map(|t| (t, false));
                    let reads = [r0, s0, a0, cap0, side0, (line, true)];
                    self.under_text(cx, phi, &reads, |m, cx, _| {
                        let [r, s, a, cap] = [r, s, a, cap].map(|t| m.eval(cx.env, t));
                        let line = m.line(cx.env, line);
                        let at_s = m.app(line, s);
                        m.check(cx, side, at_s)?;
                        let side = m.eval(cx.env, side);
                        let back = m.coe(s, r, line, side);
                        want(m.conv(cx.env.top, a, back, cap), BOUNDARY)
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
    #[inline(never)]
    fn carries(&mut self, cx: Cx, t: Tm, found: Val, ty: Val) -> Res {
        if self.conv_ty(cx.env.top, found, ty) {
            return Ok(());
        }
        let ty = self.force(ty);
        let (ends, kind, computes, other) = match self.terms.node(t) {
            Node::VIn([r, ..]) => {
                let r = self.eval(cx.env, r);
                let computes = r.atom().is_none() && self.kind_of(ty) != Some(Kind::V);
                (vec![r], Kind::V, computes, "ExpectedVType")
            }
            Node::Box([r, s, ..], sides) => {
                let [r, s] = [r, s].map(|t| self.eval(cx.env, t));
                let face = sides.iter().any(|x| self.eval(cx.env, x[0]) == Val::TOP);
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

    // Data declarations: S1 to S5, S8 and S9.

    fn data(&mut self, cx: Cx, data: &'h Data) -> Res {
        let (universe, mark) = (Some(data.universe), self.sp);
        let cx = self.telescope(cx, &data.params, None)?;
        let params = Vec::from_iter((0..cx.env.top as u32).rev().map(|ix| self.get(cx.env, ix)));
        for sort in &data.sorts {
            self.telescope(cx, &sort.indices, universe)?;
        }
        let indices = |m: &mut Self, cx: Cx, terms: &[Tm], sort: u32| {
            if terms.is_empty() {
                return Ok(());
            }
            m.meter.tick(params.len() as u64);
            let (env, tele) = (
                m.frame(cx.env.lv, params.iter().copied()),
                &data.sorts[sort as usize].indices,
            );
            m.tuple(cx, terms, env, tele, &named_later(m.terms, tele, 0))?;
            m.sp = mark;
            Ok(())
        };
        for con in &data.cons {
            let mut cx = cx;
            for field in &con.fields {
                match field {
                    Field::Ext(a) => cx = self.telescope(cx, std::slice::from_ref(a), universe)?,
                    Field::Rec {
                        doms,
                        sort,
                        indices: at,
                    } => {
                        let inner = self.telescope(cx, doms, universe)?;
                        indices(self, inner, at, *sort)?;
                    }
                }
            }
            indices(self, cx, &con.indices, con.sort)?;
        }
        for (con, info) in data.cons.iter().zip(&data.info().cons) {
            let Some(path) = info.path.as_ref().filter(|_| !con.boundary.is_empty()) else {
                continue;
            };
            let mut cx = cx;
            for &a in &info.fields {
                let a = self.eval(cx.env, a);
                cx = self.assume(cx, a).0;
            }
            let cx = self.assume_dims(cx, con.dims);
            let target = self.eval(cx.env, path.target);
            self.partial_element(cx, &con.boundary, target)?;
        }
        Ok(())
    }

    /// The context of a derived text that has been moved here: its variables over again.
    #[inline(never)]
    fn moved_here(&mut self, cx: Cx, at: &[Tm]) -> Cx {
        self.meter.probe();
        let entry = |&t: &Tm| match self.terms.node(t) {
            Node::Var(ix) => (self.type_of_index(cx, ix), self.get(cx.env, ix)),
            Node::Zero | Node::One => (Val::INTERVAL, self.eval(cx.env, t)),
            _ => (Val::STAR, Val::NONE),
        };
        let all = Vec::from_iter(at.iter().map(entry));
        (all.into_iter()).fold(cx, |cx, (ty, value)| self.define(cx, ty, value))
    }

    /// S11: what is derived from the declaration is well typed, and each eliminator computes as its rules say, on
    /// the faces of a constructor too.
    pub(crate) fn derived(&mut self, d: DataId) -> Res {
        let (data, mut cx) = (self.data_decl(d), EMPTY);
        for (sort, info) in (0..).zip(&data.info().sorts) {
            let elim = self.elim_type(d, sort);
            self.type_or_pretype(cx, info.former_ty)?;
            self.type_or_pretype(cx, elim)?;
        }
        for path in data.info().cons.iter().flat_map(|con| &con.path) {
            self.type_or_pretype(cx, path.ty)?;
        }
        let mut rest = self.elim_type(d, 0);
        for _ in 0..data.params.len() + data.sorts.len() + data.cons.len() {
            let Node::Pi(a, b) = self.terms.node(rest) else {
                unreachable!()
            };
            let a = self.eval(cx.env, a);
            (cx, rest) = (self.assume(cx, a).0, b);
        }
        let (heads, rules) = self.rules_of(d);
        for head in heads {
            let (ty, value) = (self.infer(cx, head)?, self.eval(cx.env, head));
            cx = self.define(cx, ty, value);
        }
        rules.iter().try_for_each(|rule| {
            let ([left, right], mut cx) = (rule.sides, cx);
            for &a in &rule.fields {
                let a = self.eval(cx.env, a);
                cx = self.assume(cx, a).0;
            }
            let ty = self.infer(cx, right)?;
            self.check(cx, left, ty)?;
            self.agree(cx, ty, left, right)
        })
    }
}
