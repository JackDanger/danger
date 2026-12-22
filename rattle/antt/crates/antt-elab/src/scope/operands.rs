// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The compound operands: `elim`, the cubical forms, levels, tuples and records.

use super::*;
use crate::tactic::Former;

impl<'a, 't> Scoper<'a, 't> {
    /// `elim` from parts already scoped to raw references: the cases' patterns, already read back,
    /// are made again by the builder's pattern formers. Its one error is the deep-nesting refusal
    /// of a pattern. Never inlined, as the finishers below.
    #[inline(never)]
    pub(super) fn finish_elim(
        &mut self,
        scrut: Option<TmRef>,
        motives: Vec<TmRef>,
        cases: Vec<Case>,
        at: Span,
    ) -> SResult<TmRef> {
        let mut cs = Vec::with_capacity(cases.len());
        for c in cases {
            let mut pats = Vec::with_capacity(c.pats.len());
            for p in c.pats {
                pats.push(self.built_arg_pat(p, c.con_span)?);
            }
            cs.push(b::Case {
                con: Self::built_pat_head(c.con),
                at: c.con_span,
                pats,
                body: grp!(self).raw_node(c.body),
            });
        }
        let g = grp!(self);
        let scrut = scrut.map(|r| g.raw_node(r));
        let motives = motives.into_iter().map(|r| g.raw_node(r)).collect();
        let n = g.elim(scrut, motives, cs, at);
        Ok(self.placed(n, at))
    }

    fn built_pat_head(h: PatHead) -> b::PatHead<'t> {
        match h {
            PatHead::Con(cs) => b::PatHead::Con(cs),
            PatHead::Sibling(t) => b::PatHead::Sibling(crate::names::NameRef::of_name_tok(t)),
            PatHead::Def(g) | PatHead::As(g, _) => b::PatHead::Def(g),
            PatHead::Rest => b::PatHead::Rest,
        }
    }

    pub(super) fn built_arg_pat(&mut self, p: ArgPat, whole: Span) -> SResult<b::ArgPat<'t>> {
        Ok(match p {
            ArgPat::Explicit(p) => b::ArgPat::explicit(self.built_pat(p, whole)?),
            ArgPat::Named(field, p) => {
                self.bound.labels.insert(self.text(field.tok).to_string());
                let (name, p) = (
                    crate::names::NameRef::of_name_tok(field.tok),
                    self.built_pat(p, whole)?,
                );
                match field.instance {
                    true => b::ArgPat::instance(name, p),
                    false => b::ArgPat::named(name, p),
                }
            }
        })
    }

    /// The builder's pattern for one already read back. It probes the stack as the read-back does:
    /// a long operator pattern nests deep without its text nesting. `whole`: where a refusal is said.
    fn built_pat(&mut self, mut p: Pat, whole: Span) -> SResult<b::Pat<'t>> {
        self.probe(whole)?;
        Ok(match &mut p {
            Pat::Var(t) => b::Pat::var(self.var_of(*t)),
            Pat::Anon(t) => b::Pat::anon(Blank::of_underscore(self.var_of(*t))),
            Pat::Hyp(x, h) => b::Pat::hyp(self.var_of(*x), self.var_of(*h)),
            Pat::Tuple(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in std::mem::take(ps) {
                    out.push(self.built_pat(p, whole)?);
                }
                grp!(self).pat_tuple(out, whole)
            }
            Pat::Record(span, labels, ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for (label, p) in labels.iter().zip(std::mem::take(ps)) {
                    let label = crate::names::NameRef::of_name_tok(*label);
                    out.push((label, self.built_pat(p, whole)?));
                }
                let (fields, rest) = (out, labels.rest);
                grp!(self).pat_record(b::RecordPattern { fields, rest }, *span)
            }
            Pat::Con { con, span, pats } => {
                let mut out = Vec::with_capacity(pats.len());
                for p in std::mem::take(pats) {
                    out.push(self.built_arg_pat(p, whole)?);
                }
                let con = std::mem::replace(con, PatHead::Con(Vec::new()));
                grp!(self).pat_con(Self::built_pat_head(con), out, *span)
            }
        })
    }

    // ---- the cubical operands and levels, made by the builder's formers
    // Never inlined: their locals (the builder's cofibrations, faces and nodes are larger than raw
    // references) must not be in `seq_item`'s frame. The last three are handed parts already scoped.

    #[inline(never)]
    pub(super) fn item_cof(&mut self, cof: &'a cst::Cof, proof: bool, at: Span) -> SResult<TmRef> {
        let c = self.cof(cof, at)?;
        let g = grp!(self);
        let n = if proof { g.prf(c, at) } else { g.cof(c, at) };
        Ok(self.placed(n, at))
    }

    #[inline(never)]
    pub(super) fn item_sys(
        &mut self,
        sys: &'a cst::Sys,
        first: bool,
        at: Span,
    ) -> SResult<SeqItem> {
        let faces = self.faces(sys)?;
        if faces.is_empty() && self.frames.means(LIST_NIL).is_some() {
            self.note(at, NO_EMPTY_LIST.to_string(), false);
        }
        let g = grp!(self);
        Ok(if first {
            let n = g.sys(faces, at);
            SeqItem::Operand(self.placed(n, at))
        } else {
            // (the restriction is the operator resolver's to place: it takes raw faces)
            SeqItem::Restrict(g.raw_faces(faces, at), at)
        })
    }

    #[inline(never)]
    pub(super) fn item_levels(&mut self, levels: &'a [cst::Level], at: Span) -> SResult<SeqItem> {
        // (level arguments are the operator resolver's to place: it takes raw levels)
        let mut ls = Vec::new();
        for l in levels {
            let l = self.level(l, at)?;
            ls.push(grp!(self).raw_level(l, at));
        }
        Ok(SeqItem::Levels(ls, at))
    }

    #[inline(never)]
    pub(super) fn item_type(&mut self, level: &'a cst::Level, at: Span) -> SResult<TmRef> {
        let l = self.level(level, at)?;
        let n = grp!(self).universe(l, at);
        Ok(self.placed(n, at))
    }

    #[inline(never)]
    pub(super) fn finish_coe(
        &mut self,
        kind: Coercion,
        [r, s]: [TmRef; 2],
        (dim, line): (TokIx, TmRef),
        body: TmRef,
        at: Span,
    ) -> TmRef {
        let dim = self.var_of(dim);
        let g = grp!(self);
        let parts = b::Coe {
            from: g.raw_node(r),
            to: g.raw_node(s),
            dim,
            line: g.raw_node(line),
            body: g.raw_node(body),
        };
        let n = g.coercion(kind, parts, at);
        self.placed(n, at)
    }

    #[inline(never)]
    pub(super) fn finish_hcom(
        &mut self,
        [r, s, cap]: [TmRef; 3],
        tubes: Vec<b::Tube<'t>>,
        at: Span,
    ) -> TmRef {
        let g = grp!(self);
        let parts = b::Hcom {
            from: g.raw_node(r),
            to: g.raw_node(s),
            cap: g.raw_node(cap),
            tubes,
        };
        let n = g.hcom(parts, at);
        self.placed(n, at)
    }

    #[inline(never)]
    pub(super) fn finish_com(
        &mut self,
        [r, s]: [TmRef; 2],
        (dim, line): (TokIx, TmRef),
        cap: TmRef,
        tubes: Vec<b::Tube<'t>>,
        at: Span,
    ) -> TmRef {
        let dim = self.var_of(dim);
        let g = grp!(self);
        let parts = b::Com {
            from: g.raw_node(r),
            to: g.raw_node(s),
            dim,
            line: g.raw_node(line),
            cap: g.raw_node(cap),
            tubes,
        };
        let n = g.com(parts, at);
        self.placed(n, at)
    }

    // ---- the compound operands that bind nothing, made by the builder's formers
    // Each wraps its parts, already scoped to raw references, as nodes again and calls the former.
    // Never inlined, and called only after the parts are scoped: `seq_item`'s frame is paid per level.

    #[inline(never)]
    pub(super) fn finish_tuple(&mut self, parts: Vec<TmRef>, at: Span) -> TmRef {
        let g = grp!(self);
        let parts = parts.into_iter().map(|r| g.raw_node(r)).collect();
        let n = g.tuple(parts, at);
        self.placed(n, at)
    }

    #[inline(never)]
    pub(super) fn finish_record(
        &mut self,
        update_of: Option<TmRef>,
        fields: Vec<(TokIx, TmRef)>,
        at: Span,
    ) -> TmRef {
        let g = grp!(self);
        let fields = (fields.into_iter())
            .map(|(f, r)| (crate::names::NameRef::of_name_tok(f), g.raw_node(r)))
            .collect();
        let n = match update_of.map(|of| g.raw_node(of)) {
            Some(of) => g.record_update(of, fields, at),
            None => g.record_lit(fields, at),
        };
        self.placed(n, at)
    }

    /// The fields of `record { f : A; … }`, each type scoped under the binders before it. These are left in scope: the caller takes them out.
    #[inline(never)]
    pub(super) fn record_type_fields(
        &mut self,
        fields: &[cst::RecField],
    ) -> SResult<Vec<FieldRead<'t>>> {
        let (mut fs, outside) = (Vec::with_capacity(fields.len()), self.locals.len());
        for f in fields {
            let (label, at) = (self.text(f.name), self.span(f.name));
            if fields
                .iter()
                .take(fs.len())
                .any(|g| self.text(g.name) == label)
            {
                return self.finds_cold(at, |_| {
                    crate::matter::scope::Finding::FieldStandsTwiceInARecordType {
                        field: Self::label_spelling(label),
                    }
                });
            }
            let ty = self.expr_scoped(f.val)?;
            let x = match f.alias {
                Some((_, name)) => {
                    self.check_usable(f.name)?;
                    self.labels_before_as.push((f.name, name));
                    self.bind_tok(name, LocalKind::Term)?
                }
                None => self.bind_label(f.name)?,
            };
            fs.push((f.name, x, ty));
        }
        self.check_distinct(outside, &crate::matter::scope::BindsTogether::Record)?;
        Ok(fs)
    }

    #[inline(never)]
    pub(super) fn finish_record_type(&mut self, fields: Vec<FieldRead<'t>>, at: Span) -> TmRef {
        let g = grp!(self);
        let label = crate::names::NameRef::of_name_tok;
        let fields = (fields.into_iter())
            .map(|(f, x, r)| (label(f), x, g.raw_node(r)))
            .collect();
        let n = g.record_type_as(fields, at);
        self.placed(n, at)
    }

    // ---- cubical pieces

    pub(super) fn dim(&mut self, d: &cst::Dim) -> SResult<b::Dim<'t>> {
        match d {
            cst::Dim::End(t) => Ok(if self.toks.kind(*t) == TokKind::Numeral(0) {
                b::Dim::ZERO
            } else {
                b::Dim::ONE
            }),
            cst::Dim::Var(t) => {
                let text = self.text(*t);
                match self.lookup_local(text) {
                    // a λ- or pattern-bound name's sort is known only when checked; the elaborator
                    // rejects one that is not an interval variable
                    Some((_, l)) if l.kind != LocalKind::Cof => {
                        let (site, kind, var) = (self.site(l.site), l.kind, l.var);
                        self.record(self.span(*t), site, ResKind::Local(kind));
                        Ok(b::Dim::var(var))
                    }
                    Some(_) => self.finds_cold(self.span(*t), |s| {
                        crate::matter::scope::Finding::CofibrationWhereADimensionIsRead {
                            name: s.named_at(*t),
                        }
                    }),
                    None => self.finds_cold(self.span(*t), |s| {
                        crate::matter::scope::Finding::NoSuchDimension {
                            name: s.named_at(*t),
                        }
                    }),
                }
            }
        }
    }

    /// A cofibration formula. `whole` is the span of the formula this is part of, as the caller
    /// wrote it down: where the refusal of a formula nested deeper than the stack is located (the
    /// recursion probes once per connective; the span is not recomputed per node).
    pub(super) fn cof(&mut self, c: &cst::Cof, whole: Span) -> SResult<b::Cof<'t>> {
        self.probe(whole)?;
        Ok(match c {
            cst::Cof::Eq(l, _, r) => b::Cof::eq(self.dim(l)?, self.dim(r)?),
            cst::Cof::Joined(..) => return self.joined(c, whole),
            cst::Cof::Forall { kw, name, body, .. } => {
                self.connective(*kw, true)?;
                let name = *name;
                self.scoped(|s| {
                    let i = s.bind_tok(name, LocalKind::Dim)?;
                    let body = s.cof(body, whole)?;
                    Ok(grp!(s).cof_forall(i, body, whole))
                })?
            }
            cst::Cof::Paren { inner, .. } => self.cof(inner, whole)?,
            cst::Cof::Var(t) => {
                let text = self.text(*t);
                match self.lookup_local(text) {
                    Some((_, l)) if l.kind != LocalKind::Dim => {
                        let (site, kind, var) = (self.site(l.site), l.kind, l.var);
                        self.record(self.span(*t), site, ResKind::Local(kind));
                        b::Cof::var(var)
                    }
                    _ => {
                        return self.finds_cold(self.span(*t), |s| {
                            crate::matter::scope::Finding::NoSuchCofibration {
                                name: s.named_at(*t),
                            }
                        });
                    }
                }
            }
        })
    }

    /// [`Self::cof`] of a chain. (Never inlined: that frame is paid at each level of a nest.)
    #[inline(never)]
    fn joined(&mut self, mut rest: &cst::Cof, whole: Span) -> SResult<b::Cof<'t>> {
        let mut parts = Vec::new();
        while let cst::Cof::Joined(l, op, r) = rest {
            let l = self.cof(l, whole)?;
            parts.push((l, self.connective(*op, false)? == Former::And));
            rest = r;
        }
        let last = self.cof(rest, whole)?;
        Ok(self.grouped(parts, last, whole))
    }

    /// The connective that the name at `t` stands for. `binds`: it stands before a dimension and a dot.
    #[inline(never)]
    fn connective(&mut self, t: TokIx, binds: bool) -> SResult<Former> {
        let (text, at) = (self.text(t), self.span(t));
        let a_part = self.ops_at(self.locals.len()).is_part(text);
        let named = match self.toks.kind(t) {
            TokKind::QName => Some(self.item_qname(t, at)?),
            _ if a_part => None,
            _ => self.named_spelled(text, at, at, usize::MAX)?,
        };
        let former = match named {
            Some(Named::Tactic(it)) => Former::of(it.shapes),
            // (no prelude lends it here, and nothing hides it)
            None if !a_part && let Some(it) = Former::ALL.iter().find(|it| it.0 == text) => {
                Some(it.1)
            }
            // (`fun x. e`)
            None if binds && text != "∀" && crate::habits::way(text).is_some() => {
                return self.err(at, self.not_in_scope_at(text, self.locals.len(), at));
            }
            _ => None,
        };
        match former {
            Some(it @ (Former::And | Former::Or)) if !binds => Ok(it),
            Some(it @ Former::Forall) if binds => Ok(it),
            _ => self.finds_cold(at, |s| crate::matter::scope::Finding::NoConnective {
                name: s.named_at(t),
                hidden: matches!((text, binds), ("∧" | "∨", false) | ("∀", true)),
            }),
        }
    }

    /// `parts`, each with whether `∧` follows it, and then `last`: `∧` binds tighter than `∨`, and both group to the right.
    #[inline(never)]
    fn grouped(
        &mut self,
        parts: Vec<(b::Cof<'t>, bool)>,
        last: b::Cof<'t>,
        at: Span,
    ) -> b::Cof<'t> {
        let (g, mut meet, mut later) = (grp!(self), last, None);
        let or = |g: &mut b::Group<'t>, l, later| match later {
            Some(r) => g.cof_or(l, r, at),
            None => l,
        };
        for (part, and) in parts.into_iter().rev() {
            match and {
                true => meet = g.cof_and(part, meet, at),
                false => later = Some(or(g, std::mem::replace(&mut meet, part), later.take())),
            }
        }
        or(g, meet, later)
    }

    /// A sequence with a connective among its items: cofibrations in parentheses and variables, joined.
    #[inline(never)]
    pub(super) fn joined_in_a_term(&mut self, items: &[SeqItem], at: Span) -> SResult<TmRef> {
        let g = grp!(self);
        let mut part = |it: &SeqItem| match it {
            SeqItem::Operand(t) => g.raw_cof(*t),
            _ => None,
        };
        let parts = items.as_chunks().0.iter().map(|[it, then]| match then {
            SeqItem::Joins(and, _) => Some((part(it)?, *and)),
            _ => None,
        });
        let parts = parts.collect::<Option<Vec<_>>>();
        let last = (items.last()).filter(|_| items.len() % 2 == 1);
        if let Some((parts, last)) = parts.zip(last.and_then(part)) {
            let c = self.grouped(parts, last, at);
            let n = grp!(self).cof(c, at);
            return Ok(self.placed(n, at));
        }
        let first = items.iter().find_map(|it| match it {
            SeqItem::Joins(and, at) => Some((if *and { "∧" } else { "∨" }, *at)),
            _ => None,
        });
        let (sign, at) = first.expect("there is one");
        self.no_face_here(sign, at)
    }

    /// The connective `sign` stands at `at`, in what is no cofibration.
    #[cold]
    pub(super) fn no_face_here<T>(&self, sign: &str, at: Span) -> SResult<T> {
        self.err(
            at,
            crate::habits::way(sign).expect("in the table").to_string(),
        )
    }

    fn faces(&mut self, sys: &cst::Sys) -> SResult<Vec<b::Face<'t>>> {
        let mut out = Vec::new();
        for f in &sys.faces {
            let at = f.cof.span(self.toks);
            let cof = self.cof(&f.cof, at)?;
            let body = self.scoped(|s| s.term(f.body))?;
            out.push(b::Face { cof, at, body });
        }
        Ok(out)
    }

    pub(super) fn tubes(&mut self, t: &cst::Tubes) -> SResult<Vec<b::Tube<'t>>> {
        let mut out = Vec::new();
        for tb in &t.tubes {
            let at = tb.cof.span(self.toks);
            let cof = self.cof(&tb.cof, at)?;
            let name = tb.name;
            let (dim, body) = self.scoped(|s| {
                let j = s.bind_tok(name, LocalKind::Dim)?;
                Ok((j, s.term(tb.body)?))
            })?;
            out.push(b::Tube { cof, at, dim, body });
        }
        Ok(out)
    }

    /// `(i. A)`
    pub(super) fn line(&mut self, l: &cst::Line) -> SResult<(TokIx, TmRef)> {
        let name = l.name;
        let body = self.scoped(|s| {
            s.bind_tok(name, LocalKind::Dim)?;
            s.expr(l.body)
        })?;
        Ok((name, body))
    }

    /// A level expression. `whole`: the span of the item it stands in, as for [`Scoper::cof`].
    pub(super) fn level(&mut self, l: &cst::Level, whole: Span) -> SResult<b::Level> {
        self.probe(whole)?;
        Ok(match l {
            cst::Level::Num(t) => match self.toks.kind(*t) {
                TokKind::Numeral(n) => b::Level::num(n),
                _ => unreachable!("the parser admits only numerals here"),
            },
            cst::Level::Var(t) if !self.is_name_tok(*t) => b::Level::blank(),
            cst::Level::Var(t) => {
                let text = self.text(*t);
                match self.level_index(text) {
                    Some(k) => {
                        let s = self.site(self.span(self.levels[k as usize]));
                        self.record(self.span(*t), s, ResKind::LevelParam);
                        b::Level::param(k)
                    }
                    None if let Some(lent) =
                        (self.lent_levels.iter()).rfind(|it| it.0.canonical() == text) =>
                    {
                        b::Level::param(lent.1)
                    }
                    None if self.lookup_local(text).is_some()
                        || self.lookup_frames(text).is_some() =>
                    {
                        return self.finds_cold(self.span(*t), |s| {
                            crate::matter::scope::Finding::NotALevel {
                                name: s.named_at(*t),
                            }
                        });
                    }
                    None => {
                        use crate::habits::{Slip::ColonSetTight, of_a_slip};
                        return self.err(
                            self.span(*t),
                            format!(
                                "`{text}` is not a level parameter in scope{way}",
                                text = crate::names::shown(&text),
                                // a spelling from another language
                                way = (crate::habits::way(text))
                                    .or_else(|| text
                                        .contains(':')
                                        .then(|| of_a_slip(ColonSetTight)))
                                    .map_or(String::new(), |way| format!("; {way}")),
                            ),
                        );
                    }
                }
            }
            cst::Level::Plus(..) => {
                // `ℓ + m + n …` is the grammar's one left recursion, read by a loop, so the chain
                // can be longer than any stack is deep: sum it here (in u64: exact — at most 2³²
                // tokens of at most 2³² each) into ONE node; the elaborator shifts by the total,
                // which the kernel's additive, monotone `Level::plus` turns into the same level —
                // or the same refusal — as the summands one by one
                let (mut total, mut base) = (0u64, l);
                while let cst::Level::Plus(a, _, n) = base {
                    let TokKind::Numeral(k) = self.toks.kind(*n) else {
                        unreachable!("the parser admits only numerals after +")
                    };
                    total += u64::from(k);
                    base = a;
                }
                let base = self.level(base, whole)?;
                grp!(self).level_plus(base, total, whole)
            }
            cst::Level::Max(l, _, r) => {
                let (l, r) = (self.level(l, whole)?, self.level(r, whole)?);
                grp!(self).level_max(l, r, whole)
            }
            cst::Level::Paren { inner, .. } => self.level(inner, whole)?,
        })
    }

    /// Bring a declaration's level parameters into scope (distinct among themselves and from
    /// the enclosing modules'), recording their binding occurrences.
    pub(super) fn push_levels(&mut self, l: Option<&cst::LevelParams>) -> SResult<()> {
        if let Some(l) = l {
            for &t in &l.names {
                self.check_usable(t)?;
                if let Some(why) = crate::names::no_level_name(self.text(t)) {
                    return self.err(self.span(t), why);
                }
                if self.level_index(self.text(t)).is_some() {
                    return self.finds_cold(self.span(t), |s| {
                        crate::matter::scope::Finding::LevelParameterAlreadyInScope {
                            name: s.named_at(t),
                        }
                    });
                }
                if let Some(bound) = l.bounds.iter().find(|it| it.name == t) {
                    let (at, k) = (self.span(t), self.levels.len() as u32);
                    let least = self.level(&bound.least, at)?;
                    if !least.can_be_a_bound(k) {
                        return self.finds_cold(at, |s| {
                            crate::matter::scope::Finding::BoundOfALevelParameter {
                                name: s.named_at(t),
                            }
                        });
                    }
                    grp!(self).level_at_least(k, least, at);
                }
                (self.level_places).insert(self.text(t), self.levels.len() as u32);
                self.levels.push(t);
                self.record_binding(t, ResKind::LevelParam);
            }
        }
        Ok(())
    }
}
