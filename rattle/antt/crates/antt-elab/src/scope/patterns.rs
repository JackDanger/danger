// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns, and the left sides of clauses.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    pub(super) fn tuple_pat(&mut self, elems: &[ExprId]) -> SResult<Vec<TuplePattern<'t>>> {
        let mut out = Vec::new();
        for &e in elems {
            out.push(self.tuple_pat_elem(e)?);
        }
        Ok(out)
    }

    /// The fields of a record's pattern, `record { x = p; y = q }`: each label, which binds nothing, and its part. One label twice is refused here.
    fn fields_of_a_pattern<P>(
        &mut self,
        fields: &[cst::RecField],
        part: fn(&mut Self, ExprId) -> SResult<P>,
    ) -> SResult<Vec<(TokIx, P)>> {
        let mut out = Vec::with_capacity(fields.len());
        for (k, f) in fields.iter().enumerate() {
            let label = self.text(f.name);
            if fields[..k].iter().any(|g| self.text(g.name) == label) {
                return self.finds_cold(self.span(f.name), |s| {
                    crate::matter::scope::Finding::FieldStandsTwiceInAPattern {
                        field: s.named_at(f.name),
                    }
                });
            }
            out.push((f.name, part(self, f.val)?));
        }
        Ok(out)
    }

    /// A record's pattern in a clause or a case. Never inlined: the frame of its caller is paid once per level of a nested term.
    #[inline(never)]
    pub(super) fn record_pat_to_match(
        &mut self,
        (fields, close): (&[cst::RecField], TokIx),
        span: Span,
    ) -> SResult<SeqItem> {
        let fields = self.fields_of_a_pattern(fields, Self::tuple_pat_component)?;
        let (written, parts) = fields.into_iter().unzip();
        let rest = self.toks.rest_before(close).is_some();
        let whole = Pat::Record(span, crate::ast::Labels { written, rest }, parts);
        Ok(SeqItem::Operand(self.nested_pat(span, whole)))
    }

    /// The transient node that holds `p` until the sequence around it is resolved.
    pub(super) fn nested_pat(&mut self, span: Span, p: Pat) -> TmRef {
        self.node(span, Tm::PatNest(p))
    }

    /// A record's pattern after a `λ`, before a `←` or in a `let`. `close`: its closing brace.
    pub(super) fn record_pat(
        &mut self,
        fields: &[cst::RecField],
        close: TokIx,
    ) -> SResult<b::RecordPattern<'t>> {
        let fields = self.fields_of_a_pattern(fields, Self::tuple_pat_elem)?;
        let named = |(label, p)| (crate::names::NameRef::of_name_tok(label), p);
        Ok(b::RecordPattern {
            fields: fields.into_iter().map(named).collect(),
            rest: self.toks.rest_before(close).is_some(),
        })
    }

    fn tuple_pat_elem(&mut self, e: ExprId) -> SResult<TuplePattern<'t>> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, e);
        // a tuple pattern nests tuple_pat → tuple_pat_elem → tuple_pat without `term`
        self.probe(span)?;
        match cst.expr(e) {
            cst::Expr::Seq(items) if items.len() == 1 => match &items[0] {
                Item::Name(t) => {
                    self.binds_no_constructor(
                        *t,
                        &crate::matter::scope::OnlyBindsNames::PatternOfALambdaOrALet,
                    )?;
                    Ok(TuplePattern::name(self.bind_in_a_pattern(*t)?))
                }
                Item::Underscore(t) => {
                    let x = self.push_local(None, *t, self.span(*t), LocalKind::Term, false);
                    Ok(TuplePattern::anon(Blank::of_underscore(x)))
                }
                Item::Tuple { elems, .. } => {
                    let ps = self.tuple_pat(elems)?;
                    Ok(grp!(self).tuple_tuple(ps, span))
                }
                Item::RecordLit { fields, close, .. } => {
                    let ps = self.record_pat(fields, *close)?;
                    Ok(grp!(self).tuple_record(ps, span))
                }
                _ => self.err(span, Plain::PatternOfALambdaOrALetOfAnotherForm),
            },
            _ => self.err(span, Plain::PatternOfALambdaOrALetOfAnotherForm),
        }
    }

    /// Refuses one of antt's marks that is pasted into a pattern, `‹out of reach a.b.c› ↦ …`. Its first word would bind a variable, and what follows would be
    /// refused in words that do not say what a mark is. So the first word is refused, in the words that it gets in a term
    /// ([`Self::not_in_scope_at`]). Not where the word means something here: a constructor, the function whose clause this is, a part of an operator.
    /// And only where a `›` follows: one can bind a variable of that spelling. Never inlined: [`Self::pat_seq`]'s frame is paid once per level
    /// of a nested pattern.
    #[inline(never)]
    fn no_mark_is_pasted(&self, items: &[Item]) -> SResult<()> {
        let word = |it: &Item| match it {
            Item::Name(t) | Item::QName(t) => Some(*t),
            _ => None,
        };
        let first = (items.iter().enumerate()).find_map(|(k, it)| match it {
            Item::Name(t)
                if matches!(self.text(*t), "‹private" | "‹out" | "‹where-bound")
                    && !self.is_pattern_head(self.text(*t))
                    && !self.ops_at(self.locals.len()).is_part(self.text(*t)) =>
            {
                Some((k, *t))
            }
            _ => None,
        });
        match first {
            Some((k, t))
                if (items[k + 1..].iter().filter_map(word)).any(|t| self.text(t).contains('›')) =>
            {
                let at = self.span(t);
                self.err(
                    at,
                    self.not_in_scope_at(self.text(t), self.locals.len(), at),
                )
            }
            _ => Ok(()),
        }
    }

    /// What to say of the dotted name at `span`: `refusal`, or, if that name ends antt's mark on a private field (`r.‹private a.R.f›`), the words for a pasted mark.
    #[cold]
    #[inline(never)]
    pub(super) fn or_a_pasted_mark(&self, span: Span, refusal: ScopeError) -> ScopeError {
        const MARK: &str = "‹private";
        let before = self.src.get(..span.start as usize).map(str::trim_end);
        match before.filter(|it| it.ends_with(MARK) && span.text(self.src).contains('›')) {
            Some(before) => {
                let at = Span::new(before.len() - MARK.len(), before.len());
                let said = self.err::<()>(at, self.not_in_scope_at(MARK, self.locals.len(), at));
                said.err().unwrap_or(refusal)
            }
            None => refusal,
        }
    }

    /// A pattern sequence (a case's left side, a clause's left side, a parenthesized
    /// sub-pattern): resolved like an expression with unbound names becoming pattern variables,
    /// then read back as a pattern tree. Leaves the pattern's variables in scope.
    pub(super) fn pat_seq(&mut self, items: &'a [Item], span: Span) -> SResult<TmRef> {
        // a parenthesized pattern nests pat_seq → seq_item → pat_paren → pat_seq without `term`
        self.probe(span)?;
        self.no_mark_is_pasted(items)?;
        let was = std::mem::replace(&mut self.pattern_mode, true);
        let start = self.locals.len();
        let generation = self.ops.generation();
        self.check_ops(items.len());
        let r = self.a_sequence(|s| {
            let mut out = ReadSoFar::with_room(items.len());
            let mut rest = items.iter();
            let read = s.reader_of_items();
            while let Some(it) = rest.next() {
                let item = read(s, it, &mut rest, Some(&out), start)?;
                out.items.push(item);
            }
            assert_eq!(
                generation,
                s.ops.generation(),
                "only binders can enter scope inside a pattern"
            );
            match s.resolve_seq(start, out, span) {
                Err(refusal) if s.passes_a_grouping(&refusal) => {
                    s.went_on = true;
                    Ok(s.anonymous_pattern(NO_NAME, span))
                }
                resolved => resolved,
            }
        });
        self.pattern_mode = was;
        r
    }

    /// A parenthesized item inside a pattern: `(x → h)`, or a nested pattern.
    pub(super) fn pat_paren(&mut self, inner: ExprId, span: Span) -> SResult<SeqItem> {
        let cst = self.cst;
        match cst.expr(inner) {
            cst::Expr::Arrow { dom, cod, .. } => {
                let name_of = |e: ExprId| match cst.expr(e) {
                    cst::Expr::Seq(items) if items.len() == 1 => match &items[0] {
                        Item::Name(t) | Item::Underscore(t) => Some(*t),
                        _ => None,
                    },
                    _ => None,
                };
                match (name_of(*dom), name_of(*cod)) {
                    (Some(x), Some(h)) => {
                        for t in [x, h] {
                            self.binds_no_constructor(
                                t,
                                &crate::matter::scope::OnlyBindsNames::HypothesisPattern,
                            )?;
                        }
                        self.bind_tok(x, LocalKind::Term)?;
                        self.bind_tok(h, LocalKind::Term)?;
                        Ok(SeqItem::Operand(self.node(span, Tm::PatHyp(x, h))))
                    }
                    _ => self.err(span, Plain::HypothesisPatternOfAnotherForm),
                }
            }
            cst::Expr::Seq(items) => {
                let inner_span = cst.expr_span(self.toks, inner);
                let t = self.pat_seq(items, inner_span)?;
                Ok(SeqItem::Operand(t))
            }
            _ => self.err(span, Plain::PatternExpected),
        }
    }

    /// One component of a tuple's or a record's pattern in a clause or case: any pattern (matches §4.1) — except
    /// `(x → h)`, which names the induction hypothesis of a recursive constructor field, and a
    /// record's component is not one.
    pub(super) fn tuple_pat_component(&mut self, e: ExprId) -> SResult<Pat> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, e);
        // a tuple pattern nests seq_item → tuple_pat_component → pat_seq without `term`
        self.probe(span)?;
        match cst.expr(e) {
            cst::Expr::Seq(items) => {
                let t = self.pat_seq(items, span)?;
                match ast!(self).get(t) {
                    Tm::PatHyp(..) => self.err(span, Plain::HypothesisPatternInATuple),
                    _ => self.tm_to_pat(t),
                }
            }
            cst::Expr::Arrow { .. } => self.err(span, Plain::HypothesisPatternInATuple),
            _ => self.err(span, Plain::ComponentOfATuplePatternIsNoPattern),
        }
    }

    /// `{x = p}`'s `p`.
    pub(super) fn pat_of_expr(&mut self, e: ExprId) -> SResult<Pat> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, e);
        match cst.expr(e) {
            cst::Expr::Seq(items) => {
                let t = self.pat_seq(items, span)?;
                self.tm_to_pat(t)
            }
            _ => self.err(span, Plain::PatternExpected),
        }
    }

    /// Read a resolved pattern term back as a pattern. A tuple's or a record's pattern, already read back when
    /// its transient node was made, is MOVED out of that node: read twice, it would be empty.
    fn tm_to_pat(&mut self, t: TmRef) -> SResult<Pat> {
        let span = ast!(self).span(t);
        self.probe(span)?;
        let ast = grp!(self).raw_ast();
        if let Some(p) = (ast.take_tuple_pattern(t)).or_else(|| ast.take_nested_pattern(t)) {
            return Ok(p);
        }
        match ast!(self).get(t) {
            Tm::PatVar(x) => Ok(Pat::Var(*x)),
            Tm::PatAnon(x) => Ok(Pat::Anon(*x)),
            Tm::PatHyp(x, h) => Ok(Pat::Hyp(*x, *h)),
            Tm::Head(Head::Global(g, _)) if self.globals.looks().is_a_pattern(*g) => {
                let (con, pats) = (PatHead::Def(*g), Vec::new());
                Ok(Pat::Con { con, span, pats })
            }
            Tm::Head(Head::Con(_) | Head::Sibling(_)) | Tm::App(..) | Tm::OpApp { .. } => {
                let (head, head_span, args) = match self.spine(t) {
                    Ok(spine) => spine,
                    Err(_) if self.applies_a_placeholder(t) => return Ok(Pat::Anon(NO_NAME)),
                    Err(refusal) => {
                        return self.no_pattern(self.unless_a_sign_was_bound(refusal, span));
                    }
                };
                let con = match head {
                    Head::Con(cs) => PatHead::Con(cs),
                    Head::Global(g, _) if self.globals.looks().is_a_pattern(g) => PatHead::Def(g),
                    Head::Sibling(tok)
                        if self
                            .pending
                            .named(self.text(tok))
                            .any(|p| p.tok == tok && p.kind == ResKind::Con) =>
                    {
                        PatHead::Sibling(tok)
                    }
                    Head::Sibling(_) if args.is_empty() => {
                        return self.is_no_pattern(head_span, Plain::NameBeingDeclaredInAPattern);
                    }
                    _ => return self.is_no_pattern(head_span, Plain::ConstructorExpectedAtTheHead),
                };
                let mut pats = Vec::new();
                for a in args {
                    pats.push(self.arg_to_pat(a)?);
                }
                if let (PatHead::Con(cons), true) = (&con, pats.is_empty())
                    && !ast!(self).stands_in_no_text(t)
                {
                    self.note_a_constructor_pattern(head_span, cons);
                }
                Ok(Pat::Con {
                    con,
                    span: head_span,
                    pats,
                })
            }
            Tm::Head(Head::Local(_)) => self.is_no_pattern(span, Plain::BoundVariableInAPattern),
            Tm::Head(Head::Global(..) | Head::FromOutside(_)) => {
                self.is_no_pattern(span, Plain::ItemInAPattern)
            }
            _ => self.is_no_pattern(span, Plain::NotAPattern),
        }
    }

    /// [`Self::no_pattern`] of the refusal that finds `why` at `at`.
    #[inline(never)]
    pub(super) fn is_no_pattern(
        &mut self,
        at: Span,
        why: impl Into<crate::message::Message>,
    ) -> SResult<Pat> {
        self.err(at, why)
            .or_else(|refusal| self.no_pattern(refusal))
    }

    /// `refusal`, of something that is no pattern. In a reading that goes on ([`Self::reading_on`]) an anonymous pattern stands for it, so that a
    /// constructor whose module is still to be fetched does not hide the right side: the variables of its arguments are bound already.
    #[inline(never)]
    fn no_pattern(&mut self, refusal: ScopeError) -> SResult<Pat> {
        match self.goes_on_past(&refusal) {
            true => Ok(Pat::Anon(NO_NAME)),
            false => Err(refusal),
        }
    }

    /// Whether the head of `t` stands for a pattern that this reading has gone on past.
    fn applies_a_placeholder(&self, mut t: TmRef) -> bool {
        while let Tm::App(f, _) = ast!(self).get(t) {
            t = *f;
        }
        matches!(ast!(self).get(t), Tm::PatAnon(it) if *it == NO_NAME)
    }

    /// One argument read back. A `{x = p}`'s `p` is moved out of its transient node as a tuple's is.
    fn arg_to_pat(&mut self, a: (Option<ArgLabel>, Option<TmRef>, Span)) -> SResult<ArgPat> {
        let (named, tm, span) = a;
        let Some(tm) = tm else {
            return self.finds_cold(span, |_| crate::matter::scope::Finding::SectionAsAPattern);
        };
        let p = match grp!(self).raw_ast().take_nested_pattern(tm) {
            Some(p) => p,
            None => self.tm_to_pat(tm)?,
        };
        Ok(match named {
            Some(x) => ArgPat::Named(x, p),
            None => ArgPat::Explicit(p),
        })
    }

    /// Decompose an application (spine or operator node) into head, head span, and arguments
    /// in order: (label if `{x = …}`, term, span).
    /// A loop down the spine, not a recursion: a flat `c x₁ … xₙ` is n `App` nodes deep.
    #[allow(clippy::type_complexity)]
    fn spine(
        &self,
        t: TmRef,
    ) -> SResult<(Head, Span, Vec<(Option<ArgLabel>, Option<TmRef>, Span)>)> {
        // the application nodes outermost first, then the head, then the arguments innermost first
        let mut apps = Vec::new();
        let mut cur = t;
        while let Tm::App(f, arg) = ast!(self).get(cur) {
            apps.push((cur, arg));
            cur = *f;
        }
        let (head, hs, mut args) = match ast!(self).get(cur) {
            Tm::Head(h) => (h.clone(), ast!(self).span(cur), Vec::new()),
            Tm::OpApp { op, parts, args } => {
                let hs = parts.first().copied().unwrap_or(ast!(self).span(cur));
                (
                    op.clone(),
                    hs,
                    args.iter()
                        .map(|a| (None, *a, a.map_or(hs, |a| ast!(self).span(a))))
                        .collect(),
                )
            }
            // a name that is no constructor was read as a pattern variable, which takes no arguments
            Tm::PatVar(x) => return Err(self.a_variable_is_applied(*x, cur, &apps)),
            _ => {
                return self.finds_cold(ast!(self).span(cur), |_| {
                    crate::matter::scope::Finding::ConstructorApplicationExpected
                });
            }
        };
        for (node, arg) in apps.into_iter().rev() {
            match arg {
                Arg::Explicit(a) => args.push((None, Some(*a), ast!(self).span(*a))),
                Arg::Named(x, a) => args.push((Some(*x), Some(*a), ast!(self).span(*a))),
                Arg::Levels(_) => {
                    return self.finds_cold(ast!(self).span(node), |_| {
                        crate::matter::scope::Finding::LevelArgumentsInAPattern
                    });
                }
            }
        }
        Ok((head, hs, args))
    }

    /// The refusal of a pattern whose head `at` is the variable `x`, applied to `apps`, outermost first.
    #[cold]
    #[inline(never)]
    fn a_variable_is_applied(&self, x: TokIx, at: TmRef, apps: &[(TmRef, &Arg)]) -> ScopeError {
        use crate::matter::scope::{Finding, NoConstructor, NotBrought};
        // a constructor of a module that a `use` line names, which no line brings in: its
        // spelling, and the module as written (the first in the alphabet)
        let unlisted = |spelled: &dyn Fn(&str) -> bool| {
            let mut found: Vec<(&str, &str)> = (self.named_on_lines())
                .map(|(q, e)| (q, self.asked.all_of(e).some_names().at_hand()))
                .flat_map(|(q, rows)| rows.into_iter().map(move |i| (q, i)))
                .filter(|(_, i)| {
                    spelled(&i.spelling)
                        && self.is_a_constructor(i.global)
                        && self.lookup_frames(&i.spelling).is_none()
                        && !self.the_host_refuses(&i.spelling)
                })
                .map(|(q, i)| (q, i.spelling.as_str()))
                .collect();
            found.sort_unstable();
            found.first().copied()
        };
        let not_brought = |q: &str, name: &str| NotBrought {
            add: self.line_bringing(q, name),
            module: Self::name_spelling(&self.mounts.written(q)),
        };
        // an operator that is not in scope leaves its parts to be read as variables too
        // (`x ∷ xs` as `x` applied to `∷` and `xs`): said where it is known to be so
        for (_, arg) in apps.iter().rev() {
            if let Arg::Explicit(a) = arg
                && let Tm::PatVar(y) = ast!(self).get(*a)
                && let part = self.text(*y)
                && let Some((q, op)) =
                    unlisted(&|s| atoms::has_a_hole(s) && atoms::atoms(s).any(|p| p == part))
            {
                let finding = Finding::NamePartOfAConstructorReadAsAVariable {
                    name_part: found::name_part(part),
                    constructor: Self::name_spelling(op),
                    not_brought: Box::new(not_brought(q, op)),
                };
                return ScopeError::of(ast!(self).span(*a), finding);
            }
        }
        let name = self.text(x);
        let why = match (self.lookup_frames(name), unlisted(&|s| s == name)) {
            (Some(Visible::Global(g)), _) if self.globals.get(g).kind == GlobalKind::Def => {
                NoConstructor::ADefinitionHasTheName
            }
            (Some(_), _) => NoConstructor::SomethingElseHasTheName,
            (None, Some((q, _))) => NoConstructor::AModuleHasOne {
                not_brought: not_brought(q, name),
            },
            (None, None) => match self.a_block_that_has(name, true) {
                Some(in_it) => NoConstructor::ABlockHasOne { in_it },
                None => NoConstructor::NoneInScope,
            },
        };
        let finding = Finding::VariableAppliedInAPattern {
            name: Self::name_spelling(name),
            why: Box::new(why),
        };
        ScopeError::of(ast!(self).span(at), finding)
    }

    /// `c p̄ ↦ body`; or, unless it is the `first` case, `x ↦ body`
    pub(super) fn case(&mut self, c: &'a cst::Case, first: bool) -> SResult<Case> {
        let cst = self.cst;
        let lhs_span = cst.expr_span(self.toks, c.lhs);
        let cst::Expr::Seq(items) = cst.expr(c.lhs) else {
            return self.finds_cold(lhs_span, |_| {
                crate::matter::scope::Finding::LeftSideOfACaseIsNoConstructor { name: None }
            });
        };
        self.scoped(|s| {
            let base = s.locals.len();
            let t = s.pat_seq(items, lhs_span)?;
            s.check_distinct(base, &crate::matter::scope::BindsTogether::Pattern)?;
            let mut p = s.tm_to_pat(t)?;
            let (con, span, pats) = if let Pat::Con { con, span, pats } = &mut p {
                let con = std::mem::replace(con, PatHead::Con(Vec::new()));
                (con, *span, std::mem::take(pats))
            } else if !first && matches!(p, Pat::Var(_) | Pat::Anon(_)) {
                (PatHead::Rest, lhs_span, vec![ArgPat::Explicit(p)])
            } else {
                // a bare name that is not a constructor in scope binds a variable, which a case
                // cannot split on (`tt`, Prim.Unit's element, is such a name: Unit is a record
                // with no fields, so there is nothing to match — the body alone will do)
                let refused = s.finds_cold(lhs_span, |s| {
                    crate::matter::scope::Finding::LeftSideOfACaseIsNoConstructor {
                        name: match &p {
                            Pat::Var(x) => Some(s.named_at(*x)),
                            _ => None,
                        },
                    }
                });
                match refused {
                    // (the body is read all the same, under the variables that the side has bound)
                    Err(refusal)
                        if matches!(p, Pat::Anon(it) if it == NO_NAME)
                            || s.goes_on_past(&refusal) =>
                    {
                        (PatHead::Con(Vec::new()), lhs_span, Vec::new())
                    }
                    refused => refused?,
                }
            };
            // (no variable can stand at the head of the first case, so nobody meant one)
            if first {
                s.patterns_read.retain(|p| !(p.there_only && p.at == span));
            }
            let body = s.expr(c.body)?;
            Ok(Case {
                con,
                con_span: span,
                pats,
                body,
            })
        })
    }

    /// A clause's left-hand side: the function (pending, as `Head::Sibling(fname)`) applied to
    /// patterns, in prefix or operator form. Leaves the pattern variables in scope.
    pub(super) fn clause_lhs(&mut self, fname: TokIx, lhs: ExprId) -> SResult<ClauseLhs> {
        let cst = self.cst;
        let span = cst.expr_span(self.toks, lhs);
        let cst::Expr::Seq(items) = cst.expr(lhs) else {
            return self.finds_cold(span, |_| {
                crate::matter::scope::Finding::LeftSideOfAClauseOfAnotherForm
            });
        };
        if let [Item::Name(t)] = items.as_slice()
            && self.text(*t) == self.text(fname)
        {
            let s = self.site(self.span(fname));
            self.record(self.span(*t), s, ResKind::Def);
            return Ok(ClauseLhs::Alias);
        }
        let base = self.locals.len();
        let t = self.pat_seq(items, span)?;
        self.check_distinct(base, &crate::matter::scope::BindsTogether::LeftHandSide)?;
        let args = match self.spine(t) {
            Ok((h, _, args)) if h == Head::Sibling(fname) => args,
            spine => {
                // The function's own name stands first, and the side still reads as another operator's application. It may be that
                // operator's clause. Or one of its name parts was meant as a variable (R1).
                // Not where the part that was read is the function's own name: then no variable is in question. And only for a global
                // or a sibling of its block: a constructor on a left side is most often a pattern that lacks its parentheses.
                let parts_written = match (ast!(self).get(t), items.first()) {
                    (
                        Tm::OpApp {
                            op: Head::Global(..) | Head::Sibling(_),
                            parts,
                            ..
                        },
                        Some(Item::Name(w)),
                    ) if self.text(*w) == self.text(fname)
                        && (parts.first()).is_some_and(|first| *first != self.span(*w)) =>
                    {
                        // (each spelling once: `◌⁇◌⁇◌` has one)
                        let mut written: Vec<String> = Vec::new();
                        for part in parts {
                            let part = format!("`{}`", crate::names::shown(part.text(self.src)));
                            if !written.contains(&part) {
                                written.push(part);
                            }
                        }
                        Some(written.join(" or "))
                    }
                    _ => None,
                };
                // a clause of ANOTHER function this file declares, standing under this one's
                // signature (typically its own is further up, with declarations in between): say
                // whose — in operator form the resolved head, in prefix form the first item
                let other = match (&spine, items.first()) {
                    (Ok((Head::Global(g, _), _, _)), _)
                        if self.globals.get(*g).kind == GlobalKind::Def
                            && self.globals.file_of(*g) == self.file =>
                    {
                        Some(
                            self.globals
                                .get(*g)
                                .name
                                .rsplit('.')
                                .next()
                                .unwrap_or_default()
                                .to_string(),
                        )
                    }
                    (_, Some(Item::Name(w)))
                        if !matches!(ast!(self).get(t), Tm::OpApp { .. })
                            && self.text(*w) != self.text(fname)
                            && matches!(
                                self.lookup_blocks(self.text(*w)),
                                Some(Visible::Global(g)) if self.globals.get(g).kind == GlobalKind::Def
                            ) =>
                    {
                        Some(self.text(*w).to_string())
                    }
                    _ => None,
                };
                let mut msg = match &other {
                    Some(w) => format!(
                        "this is a clause of `{w}`, standing among `{0}`'s: a definition's clauses go directly below its own signature, so move it up to `{w}`'s (or move what stands between `{w}`'s signature and this clause out of the way)",
                        crate::names::shown(&self.text(fname)),
                        w = crate::names::shown(&w)
                    ),
                    None => format!(
                        "this clause follows the signature of `{0}` but does not define it (a clause is `{0}` applied to patterns, in prefix or operator form){1}",
                        crate::names::shown(&self.text(fname)),
                        crate::names::with_holes(self.text(fname)).map_or(String::new(), |meant| {
                            format!("; an operator's argument places are written `◌`: `{meant}`")
                        })
                    ),
                };
                if let Some(parts) = parts_written {
                    let whose = match &other {
                        Some(w) => format!("`{}`", crate::names::shown(w)),
                        None => {
                            msg.push_str(": the left side reads as an operator's application");
                            "an operator in scope".to_string()
                        }
                    };
                    msg.push_str(&format!(
                        ". If {parts} was meant as a variable, rename it: a name part of {whose} cannot be bound here"
                    ));
                }
                return self.err(self.span(cst.expr_toks(lhs).0), msg);
            }
        };
        let head_parts = match ast!(self).get(t) {
            Tm::OpApp { parts, .. } => parts.clone(),
            _ => self.op_head_parts(t),
        };
        let mut pats = Vec::new();
        for a in args {
            let span = a.2;
            let p = self.arg_to_pat(a)?;
            if matches!(
                p,
                ArgPat::Explicit(Pat::Hyp(..)) | ArgPat::Named(_, Pat::Hyp(..))
            ) {
                return self.finds_cold(span, |_| {
                    crate::matter::scope::Finding::HypothesisPatternAsAnArgument
                });
            }
            pats.push(p);
        }
        Ok(ClauseLhs::Patterns { pats, head_parts })
    }

    /// The span of the head name of an application spine (a loop down it, as [`Scoper::spine`]).
    fn op_head_parts(&self, t: TmRef) -> Vec<Span> {
        let mut cur = t;
        while let Tm::App(f, _) = ast!(self).get(cur) {
            cur = *f;
        }
        match ast!(self).get(cur) {
            Tm::OpApp { parts, .. } => parts.clone(),
            _ => vec![ast!(self).span(cur)],
        }
    }
}
