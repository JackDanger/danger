// Modified by Anthropic, 2026-12-15

//! A block of declarations, group by group: marks, `unfolding` lines, and how checking continues after a refused group.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// Scope-check a block's declarations in order, handing each group to `admit` as it completes
    /// so that later declarations see its names. The file is one such block ([`Scoper::file`], which
    /// also has what the session kept admitted at the end). A group
    /// that fails scope checking is recorded and skipped (`recovering`), a `module _` block whose
    /// header is refused is skipped whole and a refused `mutual` block likewise (each of their
    /// declarations reported); a refused `use` or `mod` line, an anonymous module's
    /// fixities clashing at its exit, or the stack probe still stops it.
    pub(super) fn block(
        &mut self,
        decls: &'a [DeclId],
        admit: &mut dyn Admit,
    ) -> SResult<Vec<Scoped>> {
        self.block_decls(decls, admit, true)
    }

    /// For a signature `name` with no clause beneath it: whether a clause further down `decls`
    /// (from `from`, the first declaration after the signature) looks like one of its clauses by
    /// its tokens, is not as well explained as a clause of the signature it stands under, and
    /// comes before any second signature of `name`. If so, what stands between, worded for the
    /// message: the name of the first declaration in between (or "an `import`", "another
    /// declaration") and how many more. A guess for the wording only: nothing is re-grouped.
    fn clauses_apart(&self, decls: &[DeclId], from: usize, name: TokIx) -> Option<String> {
        let cst = self.cst;
        let want = self.text(name);
        // (the signature each later clause stands under, as the grouping will read it)
        let mut under: Option<TokIx> = None;
        let mut m = from;
        while m < decls.len() {
            match cst.decl(self.unwrap_private(decls[m]).1) {
                cst::Decl::Sig { name: n, .. } if self.text(*n) == want => return None,
                cst::Decl::Sig { name: n, .. } => under = Some(*n),
                cst::Decl::Def { .. } => {
                    if self.clause_names(decls[m], name)
                        && !under.is_some_and(|u| self.clause_names(decls[m], u))
                    {
                        break;
                    }
                }
                cst::Decl::Fixity(_) => {}
                _ => under = None,
            }
            m += 1;
        }
        if m == decls.len() || m == from {
            return None;
        }
        let first = match self.group_names(decls[from]) {
            Some(ns) if !ns.is_empty() => format!(
                "`{}`'s declaration",
                crate::names::shown(&self.text(ns[0].0))
            ),
            _ => match cst.decl(self.unwrap_private(decls[from]).1) {
                cst::Decl::Open(..) => "an `open`".to_string(),
                _ => "another declaration".to_string(),
            },
        };
        // (count what stands between by declaration, a signature's own clauses with it)
        let between = (from..m)
            .filter(|&i| {
                !matches!(
                    cst.decl(self.unwrap_private(decls[i]).1),
                    cst::Decl::Def { .. } | cst::Decl::Fixity(_)
                )
            })
            .count();
        Some(match between {
            0 | 1 => first,
            k => format!("{first} and {} more", k - 1),
        })
    }

    /// Whether `d` (under any marks) looks like a clause of `name` by its tokens: in prefix
    /// form its first item, in operator form its name parts in order among the items.
    fn clause_names(&self, d: DeclId, name: TokIx) -> bool {
        let cst = self.cst;
        let mut d = d;
        while let cst::Decl::Marked { inner, .. } = cst.decl(d) {
            d = *inner;
        }
        let cst::Decl::Def { lhs, .. } = cst.decl(d) else {
            return false;
        };
        let cst::Expr::Seq(items) = cst.expr(*lhs) else {
            return false;
        };
        let want = self.text(name);
        if !atoms::has_a_hole(want) {
            return matches!(items.first(), Some(Item::Name(t)) if self.text(*t) == want);
        }
        let names: Vec<&str> = items
            .iter()
            .filter_map(|i| match i {
                Item::Name(t) => Some(self.text(*t)),
                _ => None,
            })
            .collect();
        names.first().is_some_and(|n| *n == want) || {
            let mut it = names.iter();
            atoms::atoms(want).all(|p| it.any(|n| *n == p))
        }
    }

    /// [`Self::block`]; `collect` false when the block's fixity declarations are in its frame
    /// already (a `module _` body: its header collected them before reading the telescope).
    pub(super) fn block_decls(
        &mut self,
        decls: &'a [DeclId],
        admit: &mut dyn Admit,
        collect: bool,
    ) -> SResult<Vec<Scoped>> {
        let cst = self.cst;
        // fixities may precede what they name, and those written among constructors or fields
        // belong to the enclosing block: collect the block's first
        for &d in if collect { decls } else { &[] } {
            if let Err(e) = self.collect_fixities(d) {
                if self.in_mutual {
                    return Err(e);
                }
                self.errors.push(e);
            }
        }
        // (each member of a `mutual` block sees the constructors of all)
        for &d in if self.in_mutual { decls } else { &[] } {
            if let cst::Decl::Data(dd) = cst.decl(self.unwrap_private(d).1) {
                self.join_those_of_their_names(dd);
            }
        }
        let mut out = Vec::new();
        let mut k = 0;
        let base_private = self.in_private;
        while k < decls.len() {
            // (a group begins. What a refused group, block or `module _` header before it bound is not its own. A `mutual` block
            // is one group.)
            if !self.in_mutual {
                self.rebound.clear();
                self.bound = Default::default();
                self.patterns_read.clear();
                self.if_unused.clear();
            }
            let (marks, inner) = self.marks(decls[k]);
            let private = marks.private;
            self.in_private = base_private || private;
            self.in_unfoldable = marks.unfoldable.is_some();
            if let Some(e) = self.misplaced_mark(&marks, inner) {
                if self.in_mutual {
                    return Err(e);
                }
                // (the declaration is still scoped, without a mark it cannot take and with a repeated mark counted once,
                // so that later declarations can use its names)
                self.errors.push(e);
            }
            // (the header stands above every declaration: the first that is no line of it ends it)
            let header_has_ended = !cst.decl(inner).is_of_the_header();
            if header_has_ended {
                self.read_the_globs(decls)?;
            }
            if !self.header_told && header_has_ended {
                self.shares_names = true;
                self.share_constructors_with_the_header();
                self.tell_of_the_header(decls, true, admit)?;
                self.enter_refused_leaves(decls, admit);
                self.read_the_empty_groups();
            }
            if !self.in_the_body && header_has_ended && !cst.decl(inner).is_the_module_line() {
                self.in_the_body = true;
                out.extend(self.read_the_lines_that_waited(admit)?);
            }
            match cst.decl(inner) {
                cst::Decl::Fixity(_) => k += 1,
                // (one that stands where it belongs is taken with its signature, below)
                cst::Decl::Unfolding { kw, .. } => {
                    let e = ScopeError {
                        span: self.span(*kw),
                        message: match self.in_mutual {
                            true => Plain::UnfoldingLineOfAMember.into(),
                            false => Plain::UnfoldingLineOutOfPlace.into(),
                        },
                        kind: ScopeErrorKind::Scope,
                    };
                    if self.in_mutual {
                        return Err(e);
                    }
                    self.errors.push(e);
                    k += 1;
                }
                cst::Decl::Sig {
                    name, levels, ty, ..
                } => {
                    // the function group: this signature and the clauses after it (a fixity
                    // line in between does not end it)
                    let mut j = k + 1;
                    // (the `unfolding` line stands directly under the signature)
                    let mut on_the_line: Vec<TokIx> = Vec::new();
                    while let Some(cst::Decl::Unfolding { kw, names }) =
                        decls.get(j).map(|d| cst.decl(*d))
                    {
                        // (in a `mutual` block the line is the block's)
                        if self.in_mutual {
                            return self.err(self.span(*kw), Plain::UnfoldingLineOfAMember);
                        }
                        if marks.axiom.is_some() {
                            return self.finds_cold(self.span(*kw), |s| {
                                crate::matter::scope::Finding::UnfoldingLineUnderAnAxiom {
                                    axiom: s.named_at(*name),
                                }
                            });
                        }
                        // (the names of a second line still count, so that the clauses are checked as they were meant)
                        if j > k + 1 {
                            self.errors.push(ScopeError {
                                span: self.span(*kw),
                                message: Plain::SecondUnfoldingLine.into(),
                                kind: ScopeErrorKind::Scope,
                            });
                        }
                        on_the_line.extend(names);
                        j += 1;
                    }
                    // (an axiom stands by itself, so that it has a report of its own, and the run's list names it)
                    if let (true, Some(word)) = (self.in_mutual, marks.axiom) {
                        return self.finds_cold(self.span(word), |_| {
                            crate::matter::scope::Finding::AxiomInAMutualBlock
                        });
                    }
                    // (so is what is said of the bodies)
                    if let (true, Some(word)) =
                        (self.in_mutual, marks.unfoldable.or(marks.abbreviation))
                    {
                        return self.finds_cold(self.span(word), |_| {
                            crate::matter::scope::Finding::MarkOnAMemberOfAMutualBlock {
                                mark: match marks.unfoldable {
                                    Some(_) => crate::matter::scope::MarkOfABody::Unfoldable,
                                    None => crate::matter::scope::MarkOfABody::Abbrev,
                                },
                            }
                        });
                    }
                    let mut clauses = Vec::new();
                    while j < decls.len() {
                        // (a clause under any number of marks is still a clause: below)
                        let mut d = decls[j];
                        let mut marked = Vec::new();
                        while let cst::Decl::Marked { kw, inner, .. } = cst.decl(d) {
                            marked.push(*kw);
                            d = *inner;
                        }
                        match cst.decl(d) {
                            cst::Decl::Def { .. } => {
                                // a mark goes on a signature; on a clause it would mean nothing, so it is
                                // an error there (the clause still counts, or its function would be
                                // missing a case)
                                for kw in marked {
                                    let f = crate::names::shown(&self.text(*name)).into_owned();
                                    let w = self.text(kw);
                                    let message = format!(
                                        "`{w}` goes on a signature (`{w} {f} : …`, once, above the clauses), not on a clause: remove it here"
                                    );
                                    let e = ScopeError {
                                        span: self.span(kw),
                                        message: message.into(),
                                        kind: ScopeErrorKind::Scope,
                                    };
                                    if self.in_mutual {
                                        return Err(e);
                                    }
                                    self.errors.push(e);
                                }
                                clauses.push(d);
                            }
                            cst::Decl::Fixity(_) => {
                                let (marks, inner) = self.marks(decls[j]);
                                if let Some(e) = self.misplaced_mark(&marks, inner) {
                                    if self.in_mutual {
                                        return Err(e);
                                    }
                                    self.errors.push(e);
                                }
                            }
                            _ => break,
                        }
                        j += 1;
                    }
                    let sig_span = self.span(*name).join(cst.expr_span(self.toks, *ty));
                    let names = [(*name, GlobalKind::Def, Some(sig_span))];
                    // no clause under the signature: if this function's clauses appear to stand
                    // further down the block, behind other declarations, say that here (the group
                    // that takes them in says the rest, at the clause)
                    let apart = if clauses.is_empty() && marks.axiom.is_none() {
                        self.clauses_apart(decls, j, *name)
                    } else {
                        None
                    };
                    let may_stand = admit.refused_bodies_stand() && !self.in_mutual;
                    let scoped = self.recovering(admit, &decls[k..j], &names, |s, admit| {
                        s.check_fresh_definition(*name)?;
                        if let (Some(_), Some(cst::Decl::Def { lhs, .. })) =
                            (marks.axiom, clauses.first().map(|c| cst.decl(*c)))
                        {
                            let at = cst.expr_span(s.toks, *lhs);
                            return s.finds_cold(at, |s| {
                                crate::matter::scope::Finding::AxiomWithClauses {
                                    axiom: s.named_at(*name),
                                }
                            });
                        }
                        if let Some(between) = &apart {
                            return s.err(s.span(*name), format!("`{0}`'s clauses stand apart from this signature, after {between}: a definition's clauses go directly below its signature — move those declarations above it{1}", crate::names::shown(&s.text(*name)), if s.in_mutual { ", or these clauses up: in this block a function may call those below it" } else { "; functions that call one another go into a `mutual` block, each with its clauses under its signature" }));
                        }
                        // (before the function's own name is in scope: nothing unfolds itself)
                        let after = crate::matter::scope::UnfoldWord::Unfolding;
                        let unfolding = s.unfolded(after, &on_the_line, &[*name])?;
                        let unfolding = s.with_the_blocks_lines(&marks, *name, unfolding);
                        let (axiom, sealing) = (marks.axiom.is_some(), marks.sealing(unfolding));
                        if !s.in_mutual {
                            s.in_hand = (s.in_private, sealing.clone());
                        }
                        let (header, marked) = ((*name, levels.as_ref(), *ty), (axiom, may_stand));
                        let mut g = s.function(header, &clauses, marked, admit)?;
                        // (an abbreviation with no line unfolds everywhere already)
                        if let (Some(word), Some(_), true) =
                            (marks.unfoldable, marks.abbreviation, on_the_line.is_empty())
                        {
                            return s.finds_cold(s.span(word), |s| {
                                crate::matter::scope::Finding::UnfoldableOnAnAbbreviationWithNoLine {
                                    name: s.named_at(*name),
                                }
                            });
                        }
                        // (a member of a `mutual` block says nothing of its own: the block does. An axiom's group says all that there is
                        // to say, and shows no body: [`crate::build::Group::axiom`])
                        if !s.in_mutual && !axiom {
                            g.sealing = sealing;
                            s.shows_no_private_definition(&mut g, s.in_private)?;
                        }
                        g.sealing.instance = marks.instance.is_some();
                        // (other modules see an axiom's signature as they see a definition's)
                        if !s.in_mutual {
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                        }
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        // (blocks read meanwhile have set it for their own declarations)
                        self.in_unfoldable = marks.unfoldable.is_some() || g.sealing.everywhere();
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k = j;
                }
                cst::Decl::Def { lhs, .. } => {
                    // a clause with no signature before it: say so and go on — naming, when it
                    // looks like a clause of a function declared further up this block, whose it is
                    let t = cst.expr_toks(*lhs).0;
                    let above = (0..k).rev().find_map(|i| {
                        match cst.decl(self.unwrap_private(decls[i]).1) {
                            cst::Decl::Sig { name: n, .. } if self.clause_names(decls[k], *n) => {
                                Some(*n)
                            }
                            _ => None,
                        }
                    });
                    let message = match above {
                        Some(n) => format!("this is a clause of `{0}`, whose signature stands further up with other declarations in between: a definition's clauses go directly below its signature — move those declarations above `{0}`'s signature", crate::names::shown(&self.text(n))),
                        None => "a definition needs its signature first (`f : A` on the line before its clauses)".to_string(),
                    };
                    let e = ScopeError {
                        span: self.span(t),
                        message: message.into(),
                        kind: ScopeErrorKind::Scope,
                    };
                    if self.in_mutual {
                        return Err(e);
                    }
                    self.errors.push(e);
                    k += 1;
                }
                cst::Decl::Data(dd) => {
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, _| {
                        let g = s.data(dd)?;
                        if !s.in_mutual {
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                        }
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Record(rd) => {
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, admit| {
                        let g = s.record_decl(rd, admit)?;
                        if !s.in_mutual {
                            s.signature_shows_nothing_private(&g, s.in_private)?;
                        }
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Ruleset { kw, name, list, .. } => {
                    let names = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &names, |s, _| {
                        s.ruleset(*name, *list, private)
                    })?;
                    if let Some(mut g) = scoped {
                        (g.private, g.sealing.instance) = (private, self.text(*kw) == "instances");
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Bundle { name, names, .. } => {
                    let declared = self.group_names(decls[k]).unwrap_or_default();
                    let scoped = self.recovering(admit, &decls[k..=k], &declared, |s, _| {
                        s.check_fresh_definition(*name)?;
                        let after = crate::matter::scope::UnfoldWord::Unfolding;
                        let listed = s.unfolded(after, names, &[*name])?;
                        let listed = s.with_the_blocks_lines(&marks, *name, listed);
                        s.record_binding(*name, ResKind::Ruleset);
                        let mut g = s.new_group(None, true);
                        (listed.into_iter()).for_each(|(at, it)| g.unfold(it, at));
                        let mut g = (g
                            .bundle(crate::names::NameRef::of_name_tok(*name), s.span(*name)))
                        .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m))
                        .into_scoped();
                        s.shows_no_private_definition(&mut g, private)?;
                        Ok(g)
                    })?;
                    if let Some(mut g) = scoped {
                        g.private = private;
                        self.in_unfoldable = true;
                        out.extend(self.admit_and_declare(admit, g)?);
                    }
                    k += 1;
                }
                cst::Decl::Mutual(b) => {
                    // a refused `mutual` block (outside another): the member the error is in —
                    // the item starting last at or before it, if that is a named member — carries
                    // it, the other members are reported not checked (naming that member), every
                    // member's names and fixities are entered, the stacks go back, the block goes on
                    let at = (
                        self.frames.len(),
                        self.locals.len(),
                        self.pending.len(),
                        self.levels.len(),
                    );
                    let modes = (
                        self.pattern_mode,
                        self.skip_fresh,
                        self.in_mutual,
                        self.in_private,
                    );
                    let recorded = self.written_so_far();
                    let mut scoped = self.sealed_mutual(&marks, &b.items, admit);
                    if let Ok(g) = &mut scoped
                        && let Err(e) = self
                            .shows_no_private_definition(g, false)
                            .and_then(|()| self.signature_shows_nothing_private(g, false))
                    {
                        scoped = Err(e);
                    }
                    // (as `recovering` does for a group: the block is given up as a refused one is, its first member carrying
                    // the note in place of an error)
                    if scoped.is_ok()
                        && !modes.2
                        && let Some(first) = self.names_one_declared_twice(recorded)
                    {
                        scoped = Err(ScopeError {
                            span: self.span(b.kw),
                            message: self
                                .not_checked_for(
                                    "its `mutual` block",
                                    first,
                                    "the block around it declares twice",
                                )
                                .into(),
                            kind: ScopeErrorKind::NotChecked,
                        });
                    }
                    match scoped {
                        Ok(mut g) => {
                            g.private = private;
                            // (the members have set it for themselves)
                            self.in_unfoldable =
                                marks.unfoldable.is_some() || g.sealing.everywhere();
                            out.extend(self.admit_and_declare(admit, g)?);
                        }
                        Err(e) if modes.2 => return Err(e),
                        Err(e) => {
                            self.frames.truncate(at.0, &mut self.ops);
                            self.truncate_locals(at.1);
                            self.truncate_pending(at.2);
                            self.levels.truncate(at.3);
                            (
                                self.pattern_mode,
                                self.skip_fresh,
                                self.in_mutual,
                                self.in_private,
                            ) = modes;
                            let items = self.mutual_items_flat(&b.items);
                            // the member the error is in: the item starting last at or before
                            // it — a clause counting for the signature above it — if that names
                            // a member (an `import`, a stray clause, a nested block name none)
                            let at_or_before =
                                |m: &DeclId| self.span(self.cst_decl_tok(*m)).start <= e.span.start;
                            let unnamed_item =
                                b.items.iter().rposition(&at_or_before).is_some_and(|j| {
                                    matches!(
                                        cst.decl(self.unwrap_private(b.items[j]).1),
                                        cst::Decl::Mutual(_)
                                            | cst::Decl::Module { .. }
                                            | cst::Decl::Use(_)
                                            | cst::Decl::Mod { .. }
                                            | cst::Decl::Open(_)
                                    )
                                });
                            let mut i = items
                                .iter()
                                .rposition(at_or_before)
                                .filter(|_| !unnamed_item);
                            while let Some(j) = i
                                && j > 0
                                && matches!(
                                    cst.decl(self.unwrap_private(items[j]).1),
                                    cst::Decl::Def { .. }
                                        | cst::Decl::Fixity(_)
                                        | cst::Decl::Unfolding { .. }
                                )
                            {
                                i = Some(j - 1);
                            }
                            let owner = i
                                .map(|j| items[j])
                                .and_then(|m| self.group_names(m).map(|ns| (m, ns)));
                            // (an error at the block's own marks or at its `unfolding` line, which stand before every member, is
                            // the first member's)
                            let first = (items.iter())
                                .find_map(|m| self.group_names(*m).map(|ns| (*m, ns)));
                            let body_begins = (b.items.iter())
                                .find(|d| !matches!(cst.decl(**d), cst::Decl::Unfolding { .. }))
                                .map(|d| self.span(self.cst_decl_tok(*d)).start);
                            let owner = match body_begins {
                                Some(at) if e.span.start < at => first,
                                _ => owner,
                            };
                            let because = match &owner {
                                Some((_, ns)) => format!(
                                    "refused with its `mutual` block: see `{}`",
                                    crate::names::shown(&self.text(ns[0].0))
                                ),
                                None => format!(
                                    "refused with its `mutual` block: {}",
                                    e.message.finding()
                                ),
                            };
                            if e.kind != ScopeErrorKind::NotChecked {
                                self.errors.push(e.clone());
                            }
                            if let Some((o, ns)) = &owner {
                                self.note_a_definition_declared_twice(ns);
                                let its = items.iter().skip_while(|it| *it != o).enumerate();
                                let its = its.take_while(|(k, it)| {
                                    *k == 0 || self.group_names(**it).is_none()
                                });
                                let its = Vec::from_iter(its.map(|it| *it.1));
                                self.may_miss_more(Some(ns[0].0), &its, &e);
                                self.in_private = modes.3 || self.unwrap_private(*o).0;
                                self.enter_failed_group(admit, *o, ns, &e);
                            }
                            for &m in &items {
                                if owner.as_ref().is_some_and(|(o, _)| *o == m) {
                                    continue;
                                }
                                self.in_private = modes.3 || self.unwrap_private(m).0;
                                match cst.decl(self.unwrap_private(m).1) {
                                    // (refused in the name pass, but its names are wanted all the same)
                                    cst::Decl::Module { params, body, .. } => {
                                        self.skip_module_body(
                                            admit,
                                            &mut vec![&params[..]],
                                            (None, &body.items),
                                            None,
                                            &because,
                                        )?;
                                    }
                                    _ => {
                                        let _ = self.skip_group(admit, m, None, &because);
                                    }
                                }
                            }
                            self.in_private = modes.3;
                            // the members' fixity lines join the block as they would have, unless
                            // they already did (an error past the block's name pass): a later use
                            // of a member operator is then "depends on", not "no fixity in scope"
                            self.skipped_fixities(&[], &items, false);
                        }
                    }
                    k += 1;
                }
                it @ cst::Decl::Module {
                    kw,
                    name: Some(name),
                    again,
                    body,
                    ..
                } if !again.is_empty() || self.is_a_later_part(*name) => {
                    self.probe(self.span(*kw))?;
                    let named = (*name, marks.public.is_some());
                    out.extend(self.block_goes_on(named, (it, &body.items), admit)?);
                    k += 1;
                }
                cst::Decl::Module {
                    kw,
                    own,
                    name,
                    levels,
                    params,
                    body,
                    ..
                } => {
                    self.errors
                        .extend(own.and_then(|it| self.not_the_files_name(it)));
                    // `module _` blocks nest, block → module → block: probed per level, located
                    // at the `module` keyword (a refused header skips the block — see `module`;
                    // a refused probe here stops the file)
                    self.probe(self.span(*kw))?;
                    // (a block's parameters are elaborated with a declaration that takes them, never on their own, and a `ruleset` or a bundle takes none)
                    let the_files = cst.decl(inner).is_the_module_line().then(|| self.span(*kw));
                    if !params.is_empty()
                        && the_files.is_none()
                        && name.is_none()
                        && !(body.items.iter()).any(|&d| self.takes_the_parameters(d))
                    {
                        self.errors.push(ScopeError {
                            span: self.span(*kw),
                            message: Plain::ModuleBlockDeclaresNothing.into(),
                            kind: ScopeErrorKind::Scope,
                        });
                    }
                    let head = (levels.as_ref(), &params[..], the_files);
                    out.extend(self.module(head, (*name, &body.items), admit)?);
                    k += 1;
                }
                cst::Decl::Use(u) if header_has_ended => {
                    let marks = (marks.public.is_some(), marks.unfoldable.is_some());
                    out.extend(self.late_line(u, marks, admit)?);
                    k += 1;
                }
                // (a line of the header: one that is refused stops the file, but see `refused_leaves`)
                cst::Decl::Use(u) => {
                    self.use_decl(u, &marks)?;
                    k += 1;
                }
                cst::Decl::Mod { name, .. } => {
                    self.mod_decl(*name, marks.public.is_some())?;
                    k += 1;
                }
                cst::Decl::Open(o) => {
                    // a refused `open` (it was checked whole before binding) is reported as a rejected
                    // group under its first item's name; the block goes on, and the users of its
                    // names are skipped (`enter_failed_open`; where it is the session that refuses, `opened_came_to_nothing`)
                    match self.open_line(o, false) {
                        Ok(OpenLine::OfABlock(g, value)) => {
                            out.extend(self.admit_an_open(admit, o, *g, value)?);
                        }
                        Ok(OpenLine::OfAClause(..)) => unreachable!("not asked for"),
                        Err(e) => {
                            self.enter_failed_open(admit, o, &e);
                            if e.kind != ScopeErrorKind::NotChecked {
                                self.errors.push(e);
                            }
                        }
                    }
                    k += 1;
                }
                cst::Decl::Marked { .. } => unreachable!("`marks` goes through every mark"),
            }
        }
        // (a file that is its header alone)
        self.read_the_globs(decls)?;
        self.read_the_empty_groups();
        if !self.waiting_lines.is_empty() {
            if !self.header_told {
                self.tell_of_the_header(decls, true, admit)?;
            }
            self.in_the_body = true;
            out.extend(self.read_the_lines_that_waited(admit)?);
        }
        self.in_private = base_private;
        Ok(out)
    }

    /// The refusal of `name` on the file's own line, `mod M … where`, if it is not the last name of the module's path, as its own text writes that.
    #[cold]
    fn not_the_files_name(&self, name: TokIx) -> Option<ScopeError> {
        let module = self.as_a_warning_says(self.module_name.as_deref()?);
        let written = Unmarked::of(self.text(name));
        let own = (module.rsplit('.').next()).filter(|it| *it != written.characters())?;
        let (module, own) = (crate::names::written(&module), crate::names::shown(own));
        let why = format!(
            "with nothing indented below it this line is the file's own, and the file is the module `{module}`: write `mod {own} … where`. To begin a named block, indent its declarations below this line"
        );
        self.err::<()>(self.span(name), why).err()
    }

    /// The file: its block of declarations, then the check that every fixity named something. Last, the `use` lines that antt advised on the way are spelled for the text: the
    /// scope checker's own, and through `admit` the session's. It is where the spelling is settled. Whoever advises a line names the module from a
    /// library's name on, and need not know what the file covers. (A text that a front end hands over has its lines as data, which meet no scope.)
    pub fn file(&mut self, decls: &'a [DeclId], admit: &mut dyn Admit) -> SResult<Vec<Scoped>> {
        let mut out = self.file_as_it_is_read(decls, admit);
        if self.mentioned.is_some() {
            admit.refused_too(std::mem::take(&mut self.missed));
            let mut loose = std::mem::take(&mut self.errors);
            let made = std::cell::OnceCell::new();
            let scope = || made.get_or_init(|| self.own_scope());
            for e in loose.iter_mut().chain(out.as_mut().err()) {
                e.message.spell_the_imports(&scope);
            }
            admit.the_advised_lines_go_by(&scope);
            self.errors = loose;
        }
        out
    }

    /// [`Self::file`], but for the last step.
    fn file_as_it_is_read(
        &mut self,
        decls: &'a [DeclId],
        admit: &mut dyn Admit,
    ) -> SResult<Vec<Scoped>> {
        self.scan(decls);
        self.frames.cover(FILE, self.opened_by(decls));
        let out = self.block(decls, admit);
        self.check_all_ops("at the end of the file");
        // (also of a file that stopped: the groups before the stop are admitted all the same)
        admit.admit_kept(self.toks_view(), self.globals.for_the_session())?;
        self.tell_what_it_rebinds(admit);
        admit.ends(self.toks_view(), self.globals.for_the_session());
        let behind = |it: OpenedHere| match it.head {
            OpenedFrom::UsedBehind(all) if self.block_named(&it.name).is_some() => {
                all.paths.clone()
            }
            _ => Vec::new(),
        };
        let passed = self.used_in_force().into_iter().flat_map(behind);
        let own = passed.filter(|it| it.2.is_empty() && self.globals.file_of(it.0) == self.file);
        admit.blocks_pass_on(own.map(|it| (it.0, it.1)).collect());
        let out = out?;
        self.errors.append(&mut self.empty_groups_refused);
        self.refuse_unlike_marks();
        if let Err(e) = self.check_fixities_bound() {
            self.errors.push(e);
        }
        Ok(out)
    }

    /// A group that could not be scoped (`e`): enter its names — those not already visible —
    /// through [`Admit::unscoped`], which also reports the group under its head name, and declare
    /// them in the current block so that later declarations referring to them still resolve (but not a constructor whose name a `use` line brings and does not share). `d`: its declaration.
    ///
    /// A record's fields are entered with it ([`Self::fields_written`]), as a data type's constructors are. So whoever names a field of a record that was refused (`R.f`,
    /// `open r use {f}`) is skipped for the record's sake, and draws no error of its own.
    fn enter_failed_group(
        &mut self,
        admit: &mut dyn Admit,
        d: DeclId,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        e: &ScopeError,
    ) {
        // only names not already visible are entered: when the error was a duplicate name, the
        // earlier binding stands (also across an anonymous module's frames, whose names join the
        // enclosing block)
        // (only the file's own blocks count: a session import of that spelling — a prelude name
        // — is shadowable and must not keep this group's names out)
        let visible = |s: &Self, tok, kind: &_| match s.frames.joining(s.text(tok)).next() {
            // an enclosing module's parameter counts as visible too
            None => s.lookup_local(s.text(tok)).is_some(),
            Some(Visible::Cons(_)) => !matches!(kind, GlobalKind::Con { .. }),
            Some(_) => true,
        };
        // … and when the group's own first name is the duplicate (a second `data ℕ`), none of its
        // names is entered: its constructors must not join the first one's
        let mut fresh: Vec<(TokIx, GlobalKind, Option<Span>)> = match names.first() {
            Some((tok, kind, _)) if visible(self, *tok, kind) => Vec::new(),
            _ => names
                .iter()
                .filter(|(tok, kind, _)| !visible(self, *tok, kind))
                .copied()
                .collect(),
        };
        // (a field takes no name in the block, so no name of the block stands in its way)
        if matches!(fresh.first(), Some((_, GlobalKind::Record, _))) {
            fresh.extend(self.fields_written(d));
        }
        let group = names.first().map(|(t, _, _)| *t);
        let (marks, inner) = self.marks(d);
        let a_bundle = matches!(names, [(_, GlobalKind::Bundle, _)]);
        let set = matches!(self.cst.decl(inner), cst::Decl::Ruleset { kw, .. } if self.text(*kw) == "instances");
        let marked = (marks.pattern.is_some(), marks.instance.is_some() || set);
        self.globals.for_the_session().mark_ahead(&fresh, marked);
        let entered = admit.unscoped(
            self.toks_view(),
            self.globals.for_the_session(),
            self.file,
            group,
            &fresh,
            e,
        );
        for (tok, gid) in entered {
            if self.in_private {
                self.private_globals.insert(gid);
            }
            // (the mark is the text's, admitted or not: a line that passes the right on is not told that the mark is wanting)
            if self.in_unfoldable || a_bundle || marks.unfoldable.or(marks.abbreviation).is_some() {
                self.unfoldable_globals.insert(gid);
            }
            // (a constructor's name that a `use` line brings stays the line's: the clash may be what refused the group)
            let name = self.text(tok);
            let asked = |at| self.header().imports.is_asked_for(name, at > HEADER);
            let brought = (self.frames.means(name)).is_some_and(|it| !it.own && asked(it.at))
                && !self.in_a_named_block();
            let a_constructor = matches!(self.globals.get(gid).kind, GlobalKind::Con { .. });
            if !(brought && a_constructor) {
                if a_constructor {
                    self.joins_those_of_its_name(tok);
                }
                let _ = self.declare(tok, gid);
            }
        }
    }

    /// An `open` that was refused (`e`) is reported under its first item's name, as a group is by [`Self::enter_failed_group`]. The
    /// names that it would have brought, those that mean nothing here yet, are bound as the fields of a value that was not
    /// admitted, so that their users are skipped. Bound so, they leave with the block, as what an `open` brings does. The value's
    /// row has the first of those names, which is the name that a skipped user's error cites. The value is bound under no name.
    pub(super) fn enter_failed_open(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        e: &ScopeError,
    ) {
        self.enter_failed_names(admit, &o.using.items, e);
    }

    pub(super) fn enter_failed_names(
        &mut self,
        admit: &mut dyn Admit,
        items: &[cst::UsingItem],
        e: &ScopeError,
    ) {
        self.refused_a_line = true;
        let mut fresh: Vec<&cst::UsingItem> = Vec::new();
        for it in items {
            let name = self.text(it.local());
            if self.frames.joining(name).next().is_none()
                && (self.in_a_named_block() || self.lookup_blocks(name).is_none())
                && self.lookup_local(name).is_none()
                && !fresh.iter().any(|f| self.text(f.local()) == name)
            {
                fresh.push(it);
            }
        }
        let group = items.first().map(cst::UsingItem::local);
        let value: Vec<_> = (fresh.first().map(|it| (it.local(), GlobalKind::Def, None)))
            .into_iter()
            .collect();
        let entered = admit.unscoped(
            self.toks_view(),
            self.globals.for_the_session(),
            self.file,
            group,
            &value,
            e,
        );
        let Some(&(_, value)) = entered.first() else {
            return;
        };
        let bound: Vec<&str> = fresh.iter().map(|it| self.text(it.local())).collect();
        admit.a_refused_open_binds(&bound);
        self.in_force = Default::default();
        self.private_globals.insert(value);
        // (unless the block declares a fixity for it, a use in operator form is not checked: `fixity::Declarable::RefusedOpen`)
        for it in fresh {
            self.opened.push(Opened {
                field: Some(value),
                name: it.name,
                head: OpenedHead::Global(value),
                projs: Vec::new(),
                labels: Vec::new(),
                written: None,
                untyped: true,
                of_a_clause: false,
            });
            let (name, k) = (
                self.text(it.local()).to_string(),
                self.opened.len() as u32 - 1,
            );
            let bound = (self.frames).bind_top(name.clone(), Visible::Opened(k), &mut self.ops);
            if bound.is_ok() {
                let fixity = self.frames.fixity(self.frames.len() - 1, &name);
                self.opened[k as usize].written = Some((name, fixity));
            }
        }
    }

    /// The session refused the value of the `open` `o`, and has reported it: the value is of no record type, say. The names
    /// are bound already: they are `self.opened[first..]`. They are made the fields of a value that was not admitted, as
    /// [`Self::enter_failed_open`] binds them, so that their users are skipped and draw no error of their own.
    pub(super) fn opened_came_to_nothing(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        first: usize,
    ) {
        // (the parser refuses an empty list)
        let Some(item) = o.using.items.first().map(cst::UsingItem::local) else {
            return;
        };
        // (no group is named, so nothing is reported, and the error is never read)
        let unread = ScopeError {
            span: self.span(item),
            message: "".into(),
            kind: ScopeErrorKind::NotChecked,
        };
        let value = [(item, GlobalKind::Def, None)];
        let entered = admit.unscoped(
            self.toks_view(),
            self.globals.for_the_session(),
            self.file,
            None,
            &value,
            &unread,
        );
        let Some(&(_, value)) = entered.first() else {
            return;
        };
        self.private_globals.insert(value);
        for opened in &mut self.opened[first..] {
            opened.head = OpenedHead::Global(value);
            opened.projs.clear();
        }
    }

    /// The fields that `d` writes, if it is a record's declaration, as [`Self::enter_failed_group`] enters them behind the record's name: each with its place among the fields, whether
    /// it is marked `pub`, and the fixity that the record's own fixity lines give it. (A line that is itself refused gives what it says all the same.) They are no names of the block, so
    /// [`Self::group_names`] leaves them out, and only a record that was refused is asked for them.
    pub(super) fn fields_written(&self, d: DeclId) -> Vec<(TokIx, GlobalKind, Option<Span>)> {
        let cst::Decl::Record(rd) = self.cst.decl(self.unwrap_private(d).1) else {
            return Vec::new();
        };
        let mut fixities: crate::hash::Map<&str, Fixity> = crate::hash::Map::default();
        for f in &rd.fields.items {
            if let cst::FieldDecl::Fixity(f) = f
                && let TokKind::Numeral(level) = self.toks.kind(f.level)
            {
                let fixity = Fixity {
                    assoc: f.assoc,
                    level,
                };
                for &name in &f.names {
                    fixities.entry(self.text(name)).or_insert(fixity);
                }
            }
        }
        let fields = rd.fields.items.iter().filter_map(|f| match f {
            cst::FieldDecl::Field {
                opened,
                public,
                name,
                ..
            } => Some((
                *name,
                public.is_some(),
                opened.as_ref().map(|o| o.public.is_some()),
            )),
            cst::FieldDecl::Fixity(_) => None,
        });
        (fields.enumerate())
            .map(|(index, (name, public, opened))| {
                let kind = GlobalKind::Field {
                    record: GlobalId(0),
                    index: index as u32,
                    fixity: fixities.get(self.text(name)).copied(),
                    public,
                    opened,
                };
                (name, kind, None)
            })
            .collect()
    }

    /// The names one declaration group of a block would introduce, as [`Self::recovering`] and
    /// [`Self::enter_failed_group`] take them (head first, with the span of its written
    /// signature); `None` for a declaration that introduces none itself (a clause, a fixity line,
    /// an import, a `module _`, a `mutual` — callers giving a block up walk into the last two).
    pub(super) fn group_names(&self, d: DeclId) -> Option<Vec<(TokIx, GlobalKind, Option<Span>)>> {
        let cst = self.cst;
        let (_, inner) = self.unwrap_private(d);
        Some(match cst.decl(inner) {
            cst::Decl::Sig { name, ty, .. } => {
                vec![(
                    *name,
                    GlobalKind::Def,
                    Some(self.span(*name).join(cst.expr_span(self.toks, *ty))),
                )]
            }
            cst::Decl::Data(dd) => {
                let head = self.span(dd.name).join(cst.expr_span(self.toks, dd.ty));
                std::iter::once((dd.name, GlobalKind::Sort, Some(head)))
                    .chain(dd.cons.items.iter().flat_map(|c| {
                        match c {
                            cst::ConDecl::Con { names, .. } => names
                                .iter()
                                .map(|n| (*n, GlobalKind::Con { sort: GlobalId(0) }, None))
                                .collect::<Vec<_>>(),
                            cst::ConDecl::Fixity(_) => Vec::new(),
                        }
                    }))
                    .collect()
            }
            cst::Decl::Record(rd) => vec![(
                rd.name,
                GlobalKind::Record,
                Some(self.span(rd.name).join(cst.expr_span(self.toks, rd.ty))),
            )],
            cst::Decl::Ruleset { name, .. } => vec![(*name, GlobalKind::Set, None)],
            cst::Decl::Bundle { name, .. } => vec![(*name, GlobalKind::Bundle, None)],
            cst::Decl::Def { .. }
            | cst::Decl::Mutual(_)
            | cst::Decl::Fixity(_)
            | cst::Decl::Unfolding { .. }
            | cst::Decl::Use(_)
            | cst::Decl::Mod { .. }
            | cst::Decl::Open(_)
            | cst::Decl::Module { .. }
            | cst::Decl::Marked { .. } => return None,
        })
    }

    /// A `module _` block whose header was refused: none of its body can be scoped without the
    /// telescope, so the header's error `e` is reported on the block's first named group and
    /// every other group — through `private`, nested blocks and `mutual` — as not checked
    /// (`because`, a note at its own head), all their names entered unadmitted, and the enclosing
    /// block goes on (dependents then say so). Nested blocks are probed per level, as `block` is.
    /// `params` holds the telescopes of the refused block and of every nested `module _` between
    /// it and `body` (pushed on the way down, popped on the way up), for [`Self::skipped_fixities`].
    /// `e` comes back if no group took it (nothing in the body names anything); the caller has
    /// recorded it already, unless it is a note, so it is then reported loose, on its own.
    pub(super) fn skip_module_body(
        &mut self,
        admit: &mut dyn Admit,
        params: &mut Vec<&'a [cst::Binder]>,
        (named, body): (Option<TokIx>, &'a [DeclId]),
        mut e: Option<ScopeError>,
        because: &str,
    ) -> SResult<Option<ScopeError>> {
        self.refused_a_line = true;
        if let Some(it) = named {
            self.probe(self.span(it))?;
            self.first_line_is_refused(it);
            if !self.has_a_place(it) {
                return Ok(e);
            }
            let frame = self.frame_of_a_named_block(it);
            self.frames.push(frame, &mut self.ops);
            self.named_block_begins();
            let left = self.skip_module_body(admit, params, (None, body), e, because);
            self.named_block_ends(false);
            return left;
        }
        let cst = self.cst;
        let base_private = self.in_private;
        for &d in body {
            let (private, inner) = self.unwrap_private(d);
            self.in_private = base_private || private;
            match cst.decl(inner) {
                cst::Decl::Module {
                    kw,
                    name,
                    params: own,
                    body,
                    ..
                } => {
                    self.probe(self.span(*kw))?;
                    // (a fixity line below may name a parameter of ANY block given up on the way
                    // down: the telescopes travel in one list, the nested block's on it for the
                    // duration of the call)
                    params.push(&own[..]);
                    let r = self.skip_module_body(admit, params, (*name, &body.items), e, because);
                    params.pop();
                    e = r?;
                }
                cst::Decl::Mutual(b) => {
                    // (each member of a `mutual` block on its own, so that each is reported; a
                    // `module _` or `mutual` wrongly among them walked all the same, for its names)
                    let items = self.mutual_items_flat(&b.items);
                    for &m in &items {
                        self.in_private = base_private || private || self.unwrap_private(m).0;
                        e = match cst.decl(self.unwrap_private(m).1) {
                            cst::Decl::Module {
                                kw,
                                params: own,
                                body,
                                ..
                            } => {
                                self.probe(self.span(*kw))?;
                                params.push(&own[..]);
                                let body = (None, &body.items[..]);
                                let r = self.skip_module_body(admit, params, body, e, because);
                                params.pop();
                                r?
                            }
                            _ => self.skip_group(admit, m, e, because),
                        };
                    }
                    self.in_private = base_private || private;
                    self.skipped_fixities(params, &items, true);
                }
                _ => e = self.skip_group(admit, d, e, because),
            }
            self.in_private = base_private;
        }
        self.skipped_fixities(params, body, true);
        Ok(e)
    }

    /// The items of a `mutual` block with any `mutual` wrongly nested in it opened up in place (a
    /// worklist, not a recursion: the nesting may be deeper than the stack) — for giving a refused
    /// block up, where every member's names are wanted however it was written (a nested
    /// `mutual`'s own `private` is not carried to its members).
    fn mutual_items_flat(&self, items: &[DeclId]) -> Vec<DeclId> {
        let cst = self.cst;
        let mut out = Vec::with_capacity(items.len());
        let mut work: Vec<DeclId> = items.iter().rev().copied().collect();
        while let Some(d) = work.pop() {
            match cst.decl(self.unwrap_private(d).1) {
                cst::Decl::Mutual(b) => work.extend(b.items.iter().rev()),
                _ => out.push(d),
            }
        }
        out
    }

    /// The head name of the first group under `d` that names anything (through `private`,
    /// `module _` and `mutual`), for a note pointing at where a block's error was reported.
    pub(super) fn first_named(&self, d: DeclId) -> Option<TokIx> {
        self.first_named_of(d, |_| true)
    }

    /// Whether something under `d` takes the parameters of the blocks around.
    pub(super) fn takes_the_parameters(&self, d: DeclId) -> bool {
        let takes = |d: &_| !matches!(d, cst::Decl::Ruleset { .. } | cst::Decl::Bundle { .. });
        self.first_named_of(d, takes).is_some()
    }

    /// [`Self::first_named`] among the declarations that `counts` says yes to.
    fn first_named_of(&self, d: DeclId, counts: impl Fn(&cst::Decl) -> bool) -> Option<TokIx> {
        let cst = self.cst;
        // (a loop, not a recursion: the nesting may be deeper than the stack)
        let mut work = vec![d];
        while let Some(d) = work.pop() {
            match cst.decl(self.unwrap_private(d).1) {
                cst::Decl::Module { body, .. } => work.extend(body.items.iter().rev()),
                cst::Decl::Mutual(b) => work.extend(b.items.iter().rev()),
                it => {
                    if let Some(ns) = self.group_names(d).filter(|_| counts(it)) {
                        return Some(ns[0].0);
                    }
                }
            }
        }
        None
    }

    /// One group of a block being given up on: it carries `e` if that is still to be placed,
    /// else is reported not checked (`because`, a note at its own head); its names are entered
    /// unadmitted either way ([`Self::enter_failed_group`]). A declaration that names nothing (a
    /// clause, a fixity line, an import) is passed over and `e` handed back.
    fn skip_group(
        &mut self,
        admit: &mut dyn Admit,
        d: DeclId,
        e: Option<ScopeError>,
        because: &str,
    ) -> Option<ScopeError> {
        let Some(names) = self.group_names(d) else {
            return e;
        };
        let err = e.unwrap_or_else(|| ScopeError {
            span: self.span(names[0].0),
            message: because.to_string().into(),
            kind: ScopeErrorKind::NotChecked,
        });
        self.enter_failed_group(admit, d, &names, &err);
        None
    }

    /// The fixity lines of a block being given up on join the current block for the names just
    /// entered, so that a later use of one of its operators parses and is reported as depending on
    /// an unadmitted name, not as lacking a fixity. Left out, a line at a time: a line refused
    /// when first read (its error is recorded already); one naming a name with a fixity here
    /// already, or a parameter of a given-up block (`params`: the telescopes of the refused block
    /// and of every nested `module _` between it and these lines — a parameter's fixity dies with
    /// its block), or — when the block given up is a `module _` (`module_given_up`) — a parameter
    /// of any enclosing block. Errors are recorded.
    fn skipped_fixities(
        &mut self,
        params: &[&[cst::Binder]],
        decls: &[DeclId],
        module_given_up: bool,
    ) {
        let cst = self.cst;
        let lines: Vec<&cst::Fixity> = decls
            .iter()
            .flat_map(|&d| match cst.decl(self.unwrap_private(d).1) {
                cst::Decl::Fixity(f) => vec![f],
                cst::Decl::Data(dd) => dd
                    .cons
                    .items
                    .iter()
                    .filter_map(|c| match c {
                        cst::ConDecl::Fixity(f) => Some(f),
                        cst::ConDecl::Con { .. } => None,
                    })
                    .collect(),
                _ => Vec::new(),
            })
            .collect();
        for f in lines {
            // (a line refused already — when the header pass or the `mutual` block's own pass read
            // it — has its error recorded; reading it again would record it twice)
            if f.names.iter().any(|&n| {
                let sp = self.span(n);
                self.errors.iter().any(|e| e.span == sp)
            }) {
                continue;
            }
            let wanted = f.names.iter().all(|&n| {
                let name = self.text(n);
                let has_fixity = self
                    .frames
                    .last()
                    .expect("a frame")
                    .fixities
                    .contains_key(name);
                // (giving a `module _` up, every block parameter still bound is an ENCLOSING
                // block's, whose fixity the refused block could not have declared)
                let enclosing_param = module_given_up
                    && self
                        .locals
                        .iter()
                        .any(|l| l.module_param && l.name.as_deref() == Some(name));
                let given_up_param = params.iter().flat_map(|ps| ps.iter()).any(|b| match b {
                    cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) => {
                        tb.names.iter().any(|&t| self.text(t) == name)
                    }
                    cst::Binder::Cof { .. } => false,
                });
                !(has_fixity || enclosing_param || given_up_param)
            });
            if wanted && let Err(e) = self.add_fixity(f) {
                self.errors.push(e);
            }
        }
    }

    /// Whether `d` is private ([`Marks::private`]), and the declaration under its marks.
    pub(super) fn unwrap_private(&self, d: DeclId) -> (bool, DeclId) {
        let (marks, inner) = self.marks(d);
        (marks.private, inner)
    }

    /// The marks in front of `d`, and the declaration under them.
    pub(super) fn marks(&self, mut d: DeclId) -> (Marks, DeclId) {
        let mut marks = Marks::default();
        while let cst::Decl::Marked { kw, mark, inner } = self.cst.decl(d) {
            let again = match mark {
                cst::Mark::Pub => marks.public.replace(*kw).is_some(),
                cst::Mark::Unfoldable => marks.unfoldable.replace(*kw).is_some(),
                cst::Mark::Abbreviation => marks.abbreviation.replace(*kw).is_some(),
                cst::Mark::Pattern => marks.pattern.replace(*kw).is_some(),
                cst::Mark::Instance => marks.instance.replace(*kw).is_some(),
                cst::Mark::Axiom => marks.axiom.replace(*kw).is_some(),
            };
            if again {
                marks.again = Some(*kw);
            }
            d = *inner;
        }
        marks.private = marks.public.is_none()
            && matches!(
                self.cst.decl(d),
                cst::Decl::Sig { .. }
                    | cst::Decl::Data(_)
                    | cst::Decl::Record(_)
                    | cst::Decl::Ruleset { .. }
                    | cst::Decl::Bundle { .. }
            );
        (marks, d)
    }

    /// What is wrong with where `marks` stand, if anything is: one written twice. (Which declaration each may stand in
    /// front of is the parser's: `Parser::marked`.)
    fn misplaced_mark(&self, marks: &Marks, _inner: DeclId) -> Option<ScopeError> {
        let kw = marks.again?;
        Some(ScopeError {
            span: self.span(kw),
            message: format!(
                "`{}` is written twice in front of this declaration: once is enough",
                self.text(kw)
            )
            .into(),
            kind: ScopeErrorKind::Scope,
        })
    }

    /// [`Self::mutual`] of a block with `marks` in front of it, with what the block says of unfolding (spec §4.14). A block of functions
    /// unfolds as a whole: `unfoldable` and `abbrev` stand on the block, and its one `unfolding` line comes first inside it.
    /// A block of `data` declarations has no body to unfold, and takes neither.
    fn sealed_mutual(
        &mut self,
        marks: &Marks,
        items: &'a [DeclId],
        admit: &mut dyn Admit,
    ) -> SResult<Scoped> {
        let cst = self.cst;
        let (line, items) = match items.split_first().map(|(d, rest)| (cst.decl(*d), rest)) {
            Some((cst::Decl::Unfolding { kw, names }, rest)) => (Some((*kw, &names[..])), rest),
            _ => (None, items),
        };
        let functions: Vec<TokIx> = (items.iter())
            .filter_map(|d| match cst.decl(self.marks(*d).1) {
                cst::Decl::Sig { name, .. } => Some(*name),
                _ => None,
            })
            .collect();
        if functions.is_empty() {
            let word = (marks.unfoldable.or(marks.abbreviation)).or(line.map(|(kw, _)| kw));
            if let Some(word) = word {
                return self.finds_cold(self.span(word), |_| {
                    crate::matter::scope::Finding::MarkOnAMutualBlockOfDataTypes {
                        word: match (marks.unfoldable, marks.abbreviation) {
                            (Some(_), _) => crate::matter::scope::WordOfABody::Unfoldable,
                            (None, Some(_)) => crate::matter::scope::WordOfABody::Abbrev,
                            (None, None) => crate::matter::scope::WordOfABody::Unfolding,
                        },
                    }
                });
            }
            return self.mutual(items, admit);
        }
        // (before the functions' own names are in scope: nothing unfolds itself)
        let on_the_line = line.map_or(&[][..], |(_, names)| names);
        let after = crate::matter::scope::UnfoldWord::Unfolding;
        let unfolding = self.unfolded(after, on_the_line, &functions)?;
        if let (Some(word), Some(_), true) =
            (marks.unfoldable, marks.abbreviation, on_the_line.is_empty())
        {
            return self.finds_cold(self.span(word), |_| {
                crate::matter::scope::Finding::UnfoldableOnAnAbbreviatedBlock
            });
        }
        let private = items.iter().all(|d| self.marks(*d).0.public.is_none());
        let unfolding = self.with_the_blocks_lines(marks, functions[0], unfolding);
        let sealing = marks.sealing(unfolding);
        self.in_hand = (private, sealing.clone());
        let mut g = self.mutual(items, admit)?;
        g.sealing = sealing;
        Ok(g)
    }

    /// Reads the `unfolding` line that stands first in `body`, a `module _` block's, if one does. Gives back the declarations below it.
    #[inline(never)]
    pub(super) fn line_of_a_block(&mut self, body: &'a [DeclId]) -> SResult<&'a [DeclId]> {
        let cst = self.cst;
        let Some((cst::Decl::Unfolding { names, .. }, below)) =
            (body.split_first()).map(|(d, below)| (cst.decl(*d), below))
        else {
            return Ok(body);
        };
        let line = self.unfolded(crate::matter::scope::UnfoldWord::Unfolding, names, &[]);
        self.blocks_unfold.0.extend(line?);
        Ok(below)
    }

    /// `own`, the line of the definition or `mutual` block whose first name is `name`, and what the lines of the `module _` blocks around it add (spec §4.14). An `abbrev` has its own line alone.
    /// The first definition under a block's line takes each name at its place on the line. The later ones take it at an empty place before `name`: with the place on the line,
    /// all that stands between would be in their keys.
    #[inline(never)]
    fn with_the_blocks_lines(
        &mut self,
        marks: &Marks,
        name: TokIx,
        mut own: Vec<(Span, GlobalId)>,
    ) -> Vec<(Span, GlobalId)> {
        if self.in_mutual || marks.abbreviation.is_some() || marks.axiom.is_some() {
            return own;
        }
        let here = Span::at(self.span(name).start as usize);
        let (lines, taken) = &mut self.blocks_unfold;
        let mut has: crate::hash::Set<_> = own.iter().map(|(_, g)| *g).collect();
        for (k, &(at, g)) in lines.iter().enumerate() {
            if has.insert(g) {
                own.push((if k < *taken { here } else { at }, g));
            }
        }
        *taken = lines.len();
        own
    }

    /// Whether this text's module is the one that declares `g`, or stands below it.
    fn stands_at_or_below_the_home_of(&self, g: GlobalId) -> bool {
        let home = self.homes.get(&self.globals.file_of(g));
        (home.zip(self.module_name.as_deref()))
            .is_some_and(|(home, here)| ModuleExports::seen_whole_from(home, here))
    }

    /// Resolves the names on the `unfolding` line of the definition `below` (for a `mutual` block: of all its functions), or those
    /// of an `unfold … in` (then `below` is empty). `word`: which of the two, for what is found.
    /// A name is a definition of this file, or one that a `use` line brought, bare or through a qualifier;
    /// of the latter the row must say that whoever holds it may unfold it. What else a name on
    /// the line must be is checked by the elaborator (spec §4.14), so that every front end gets the
    /// same check.
    pub(super) fn unfolded(
        &mut self,
        word: crate::matter::scope::UnfoldWord,
        names: &[TokIx],
        below: &[TokIx],
    ) -> SResult<Vec<(Span, GlobalId)>> {
        let (mut out, mut had) = (Vec::with_capacity(names.len()), crate::hash::Set::new());
        // (each with its place)
        let mut shut: Vec<(Span, crate::matter::NamedItem)> = Vec::new();
        for &t in names {
            let (shown, span) = (self.dotted(t), self.span(t));
            let text = shown.names;
            let is_def = |s: &Self, g: GlobalId| s.globals.get(g).kind.may_be_unfolded();
            // (the global, and whether its row lets this file unfold it)
            let after = || word.clone();
            let itself = |s: &Self| {
                s.finds_cold(span, |_| crate::matter::scope::Finding::UnfoldingOfItself {
                    name: Self::dotted_name(shown),
                    one_of_several: below.len() != 1,
                })
            };
            let is_below = |s: &Self, name: &str| below.iter().any(|b| name == s.text(*b));
            let no_definition = |s: &Self, a_variable: bool| {
                s.finds_cold(span, |_| {
                    crate::matter::scope::Finding::NamedToUnfoldIsNoDefinition {
                        name: Self::dotted_name(shown),
                        after: after(),
                        a_variable,
                    }
                })
            };
            let found = (|| -> SResult<(GlobalId, bool)> {
                let begins = (self.toks.kind(t) == TokKind::QName).then(|| self.path_begins(shown));
                if begins.is_some() {
                    self.refuse_for_the_host(shown, span)?;
                    self.refuse_behind_a_name_that_is_being_declared(shown, span, Some(below))?;
                }
                // (a definition of the file's own, by its module's whole path)
                if let Some(Begins::Own(rest)) = begins {
                    self.asked.was_the_reading_of(shown, span);
                    if let Some(why) = self.member_is_not_unfolded(shown, after()) {
                        return self.err(span, why);
                    }
                    // (in a named block this path means the file's definition, not the one being declared)
                    if self.frames.join_the_file() && is_below(self, rest) {
                        return itself(self);
                    }
                    return match self.own_item(rest, span, shown)? {
                        (_, Visible::Global(g)) if is_def(self, g) => Ok((g, true)),
                        _ => no_definition(self, false),
                    };
                }
                Ok(match self.toks.kind(t) {
                    TokKind::QName => match self.module_path_read(shown, span) {
                        Some((exports, rest)) => match self
                            .asked
                            .named(&exports, rest)
                            .iter()
                            .find(|i| is_def(self, i.global))
                        {
                            Some(row) => {
                                let own = self.globals.file_of(row.global) == self.file
                                    || self.holds_the_block(&exports)
                                        && self.may_unfold.contains(&row.global);
                                (row.global, row.unfold || own)
                            }
                            None if self.declares_in(&exports) && is_below(self, rest) => {
                                return itself(self);
                            }
                            None => {
                                return match (
                                    self.member_is_not_unfolded(shown, after()),
                                    self.asked.hides(&exports, rest),
                                ) {
                                    (Some(why), _) => self.err(span, why),
                                    (None, true) => self.finds_cold(span, |_| {
                                        crate::matter::scope::Finding::NamedToUnfoldIsPrivate {
                                            name: Self::dotted_name(shown),
                                            after: after(),
                                            private_to: Box::new(self.module_had(&exports)),
                                            a_block: exports.block_in > 0,
                                        }
                                    }),
                                    (None, false) => self.err(
                                        span,
                                        self.or_what_is_in_the_way(
                                            shown,
                                            Self::is_no_definition_of_its_module(shown, after()),
                                        ),
                                    ),
                                };
                            }
                        },
                        None => {
                            return match self.under_a_nearer_name(shown) {
                                Some(why) => self.err(span, why),
                                None => self.err(span, {
                                    let mut why = match self.member_is_not_unfolded(shown, after())
                                    {
                                        Some(why) => why,
                                        None => self.or_what_is_in_the_way(
                                            shown,
                                            self.is_not_in_scope(text),
                                        ),
                                    };
                                    // (what the line can take: a definition that this file may unfold)
                                    let fits = |s: &Self, row: &Import| {
                                        is_def(s, row.global)
                                            && (row.unfold
                                                || s.stands_at_or_below_the_home_of(row.global))
                                    };
                                    if let Some(Begins::Type(item, m, f)) = &begins
                                        && !f.contains('.')
                                        && let Some(way) = self
                                            .the_way_to_a_module_of_that_name_which_has(
                                                *item, m, f, &fits,
                                            )
                                    {
                                        why.advise(way);
                                    }
                                    why
                                }),
                            };
                        }
                    },
                    _ if is_below(self, text) => {
                        let own = (self.module_name.as_deref()).filter(|it| {
                            self.is_the_own_module(it) && !self.frames.join_the_file()
                        });
                        let hidden = match (own, self.frames.of_the_module(text)) {
                            (Some(own), Some((_, Visible::Global(g)))) if is_def(self, *g) => {
                                crate::names::written_behind_package(&format!("{own}.{text}"))
                            }
                            _ => return itself(self),
                        };
                        return itself(self).map_err(|mut e| {
                            let name = crate::names::shown(text);
                            let way = format!("to unfold the file's `{name}`, write `{hidden}`");
                            e.message.advise(way);
                            e
                        });
                    }
                    // (The name is read as in a term, except that a variable, which can never be unfolded, hides no definition here. Else a definition `A` of
                    // this file could not be named on the line under `module _ (A : …)`.)
                    _ => match self.declared_above(text, span)? {
                        Some(Visible::Global(g)) if is_def(self, g) => (
                            g,
                            self.globals.file_of(g) == self.file || self.may_unfold.contains(&g),
                        ),
                        _ if self.lookup_local(text).is_some() => return no_definition(self, true),
                        Some(_) => return no_definition(self, false),
                        None => {
                            return self.finds_cold(span, |s| {
                                crate::matter::scope::Finding::NotInScope {
                                    what: Box::new(s.unbound_if_told(text)),
                                }
                            });
                        }
                    },
                })
            })();
            let (g, may) = match found {
                // (the other names of the line are read all the same)
                Err(refusal) if self.goes_on_past(&refusal) => continue,
                found => found?,
            };
            // (in its own module and below it any line may name it, by whatever road the name came)
            if !may && !self.stands_at_or_below_the_home_of(g) {
                // (all such names of the line are told at once: each refusal costs its reader a check)
                let name = shown.to_string();
                if !shut.iter().any(|(_, told)| told.spelled() == name) {
                    shut.push((span, self.item(g, name)));
                }
                continue;
            }
            let site = self.globals.for_the_editor(g);
            if !had.insert(g) {
                match self.finds_cold(span, |s| {
                    crate::matter::scope::Finding::NamedTwiceToUnfold {
                        name: s.item(g, shown.to_string()),
                        after: after(),
                    }
                }) {
                    Err(refusal) if self.goes_on_past(&refusal) => continue,
                    refused => return refused,
                }
            }
            self.record(span, site, self.global_res_kind(g));
            self.names_the_item(g, span);
            out.push((span, g));
        }
        if let Some((first, _)) = shut.first() {
            let refused = self.finds_cold(*first, |_| {
                crate::matter::scope::Finding::CannotBeUnfoldedHere {
                    definitions: shut.iter().map(|(_, item)| item.clone()).collect(),
                    after: word,
                }
            });
            match refused {
                Err(refusal) if self.goes_on_past(&refusal) => {}
                refused => return refused,
            }
        }
        Ok(out)
    }

    /// Scope-check one declaration group with `run`; if it fails, record the error (unless it is a note:
    /// [`ScopeErrorKind::NotChecked`]), drop whatever the failed group left on the scope checker's stacks, enter the group's names (by
    /// [`Admit::unscoped`]) so that later declarations still resolve them, and return `None` —
    /// the block goes on with the next group (one unbound name no longer stops the file). `group`: the group's declarations.
    ///
    /// Inside a `mutual` block there is no recovery (its members are admitted together through a
    /// deferring admitter): a member's error is the block's and propagates to the `mutual` arm of
    /// [`Self::block_decls`], which refuses the block whole and goes on.
    pub(super) fn recovering(
        &mut self,
        admit: &mut dyn Admit,
        group: &[DeclId],
        names: &[(TokIx, GlobalKind, Option<Span>)],
        run: impl FnOnce(&mut Self, &mut dyn Admit) -> SResult<Scoped>,
    ) -> SResult<Option<Scoped>> {
        if self.in_mutual {
            return run(self, admit).map(Some);
        }
        let d = group[0];
        let (nf, nl, np, nv) = (
            self.frames.len(),
            self.locals.len(),
            self.pending.len(),
            self.levels.len(),
        );
        let (pattern_mode, skip_fresh) = (self.pattern_mode, self.skip_fresh);
        self.declared_again.set(None);
        let recorded = self.written_so_far();
        match run(self, admit) {
            Ok(g) => {
                let Some(first) = self.names_one_declared_twice(recorded) else {
                    return Ok(Some(g));
                };
                // (the name is resolved, to the first declaration, but its author may mean the second: checked against the first,
                // the group would draw errors that follow from the refusal alone, or be admitted against an item that was not meant)
                let e = ScopeError {
                    span: self.span(names[0].0),
                    message: self
                        .not_checked_for("it", first, "this block declares twice")
                        .into(),
                    kind: ScopeErrorKind::NotChecked,
                };
                self.enter_failed_group(admit, d, names, &e);
                Ok(None)
            }
            Err(e) => {
                // back to the state at entry (the group's own functions bracket theirs; this is
                // for an error thrown midway)
                self.frames.truncate(nf, &mut self.ops);
                self.truncate_locals(nl);
                self.truncate_pending(np);
                self.levels.truncate(nv);
                self.pattern_mode = pattern_mode;
                self.skip_fresh = skip_fresh;
                let mut e = self.or_for_a_refused_leaf(e);
                if self.patterns_read.iter().any(|p| p.said == NO_EMPTY_LIST) {
                    e.message.advise_perhaps(NO_EMPTY_LIST);
                }
                self.note_a_definition_declared_twice(names);
                self.may_miss_more(names.first().map(|it| it.0), group, &e);
                self.enter_failed_group(admit, d, names, &e);
                // (a note, and no error: the group writes an operator that a refused `open` would have brought)
                if e.kind != ScopeErrorKind::NotChecked {
                    self.errors.push(e);
                }
                Ok(None)
            }
        }
    }

    /// How many rows the table of occurrences has, and how many definitions the open blocks have declared twice: taken before a
    /// text is scoped, for [`Self::names_one_declared_twice`].
    pub(super) fn written_so_far(&self) -> (usize, usize) {
        (self.resolutions.len(), self.frames.declared_twice().count())
    }

    /// The first declaration of a definition that an open block declares twice, if the text that was scoped since the table of
    /// occurrences had `recorded` rows names one. The table has a row for each name that a text writes, operators' parts and the
    /// names on an `unfolding` line or after an `unfold` too. It has none for what antt copies into a group: the headers of the
    /// blocks around it, and the value of an `open` at a use of a name that it brought.
    /// Only what was declared twice by then counts.
    pub(super) fn names_one_declared_twice(
        &self,
        (recorded, noted): (usize, usize),
    ) -> Option<GlobalId> {
        let written = &self.resolutions[recorded..];
        (self.frames.declared_twice().take(noted)).find(|first| {
            written
                .iter()
                .any(|r| r.site == self.globals.site_for_words_and_the_editor(*first))
        })
    }

    /// The note of a declaration that is not checked because `what` (it, or the header of a block around it) names `first`, which
    /// `is_declared_twice` (the words say where).
    pub(super) fn not_checked_for(
        &self,
        what: &str,
        first: GlobalId,
        is_declared_twice: &str,
    ) -> String {
        format!(
            "not checked: {what} names `{}`, which {is_declared_twice}, so antt cannot tell which declaration is meant. The second was refused: give it another name, and this is checked again",
            crate::names::shown(&self.globals.get(first).name)
        )
    }

    /// The group of `names` has just been refused. If that was because its own first name, a definition's, means a definition of the
    /// block already, that is noted to the end of the block ([`Frames::note_declared_twice`]). Not over or by a constructor, whose
    /// binding also decides how patterns are read. Nor over or by a data type or a record: such a group declares more names than
    /// the one, and the rule is kept to the case that was met.
    fn note_a_definition_declared_twice(&mut self, names: &[(TokIx, GlobalKind, Option<Span>)]) {
        let Some((tok, ..)) = names.first().filter(|it| it.1.may_be_unfolded()) else {
            return;
        };
        if self.declared_again.get() != Some(*tok) {
            return;
        }
        let first = match self.frames.joining(self.text(*tok)).next() {
            Some(Visible::Global(g)) if self.globals.get(*g).kind.may_be_unfolded() => *g,
            _ => return,
        };
        self.frames.note_declared_twice(first);
    }

    /// [`Admit::rebinds`], of the group that is about to be offered. (A `mutual` block's members are offered to an admitter that
    /// only gathers them. What they bind is told with the block.)
    pub(super) fn tell_what_it_rebinds(&mut self, admit: &mut dyn Admit) {
        if self.in_mutual {
            return;
        }
        let mut rebound = std::mem::take(&mut self.rebound);
        // (the locals that are bound still are the parameters of the `module _` blocks around it)
        let around: Vec<String> = (self.locals.iter().filter_map(|l| l.name.clone())).collect();
        admit.blocks_bind(around.clone());
        // (every variable that the group's text binds, at any depth, and those parameters)
        let mut bound = std::mem::take(&mut self.bound);
        bound.names.extend(around.iter().cloned());
        bound.within = self.path_of_the_block();
        bound.covered = (self.toks.in_blocks.get()).map(|_| self.covered_here().to_vec());
        admit.binds(bound);
        rebound.extend(around.iter().filter(|n| self.is_brought(n)).cloned());
        admit.rebinds(rebound);
        // (such an `open` line has no report if it is admitted: what the telescope noted waits for the next group)
        let mut said = match self.offering_an_open {
            true => Vec::new(),
            false => std::mem::take(&mut self.noted_by_a_telescope),
        };
        for own in self.take_patterns_read() {
            if !said.iter().any(|p| p.said == own.said) {
                said.push(own);
            }
        }
        admit.patterns_read(said);
    }

    /// Hand a scoped group to the session and bind the names it declares. The group comes back
    /// unless the session has taken it ([`Announced::Taken`]).
    pub(super) fn admit_and_declare(
        &mut self,
        admit: &mut dyn Admit,
        g: Scoped,
    ) -> SResult<Option<Scoped>> {
        // a `mutual` block is admitted as one group, but `private` goes on its members one by
        // one: the names a private member declares (a data declaration's constructors with it)
        // are private too
        let private_members: Set<TokIx> = match &g.kind {
            ScopedKind::Mutual(members) => members
                .iter()
                .filter(|m| m.private)
                .flat_map(Scoped::declared_names)
                .collect(),
            _ => Set::new(),
        };
        let private = g.private || self.in_private;
        // (what the group says of unfolding, if it declares definitions)
        let sealing = match &g.kind {
            ScopedKind::Function { .. } => Some((g.sealing.clone(), false)),
            ScopedKind::Mutual(_) => Some((g.sealing.clone(), true)),
            _ => None,
        };
        // (a line below may bring an instance back before its group is admitted)
        let instances = Vec::from_iter(
            (std::iter::once(&g).chain(g.below()))
                .filter(|it| it.sealing.instance && self.toks.in_blocks.get().is_some())
                .flat_map(Scoped::declared_names),
        );
        let (bodies, mut stated) = (
            shown::bodies_of(&g, private),
            shown::signatures_of(&g, private),
        );
        self.tell_what_it_rebinds(admit);
        let (admitted, back) =
            match admit.announce(self.toks_view(), self.globals.for_the_session(), g) {
                Announced::Taken(declared) => (declared, None),
                Announced::Now(g) => {
                    // (it may read what the groups before it left: those are admitted first)
                    admit.admit_kept(self.toks_view(), self.globals.for_the_session())?;
                    let admitted =
                        admit.admit(self.toks_view(), self.globals.for_the_session(), &g)?;
                    (admitted, Some(g))
                }
            };
        if let Some((sealing, block)) = &sealing {
            let declared: Vec<(TokIx, GlobalId)> = (admitted.iter().copied())
                .filter(|(_, g)| self.globals.get(*g).kind.may_be_unfolded())
                .collect();
            for (_, it) in declared.iter().filter(|_| sealing.pattern) {
                self.globals.for_the_session().mark_pattern(*it);
            }
            self.note_definitions(&declared, sealing, *block, bodies);
        }
        for (tok, gid) in admitted {
            if private || private_members.contains(&tok) {
                self.private_globals.insert(gid);
                let its = stated.extract_if(.., |it| it.0 == tok);
                self.stated.extend(its.map(|it| (gid, it.1)));
            }
            if self.in_unfoldable {
                self.unfoldable_globals.insert(gid);
            }
            if instances.contains(&tok) {
                self.globals.for_the_session().mark_instance(gid);
            }
            self.declare(tok, gid)?;
        }
        Ok(back)
    }
}
